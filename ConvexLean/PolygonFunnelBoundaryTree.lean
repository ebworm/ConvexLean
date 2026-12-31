import ConvexLean.PolygonFunnelFramePlan

/-! The measured boundary-rooted parent tree from a certified triangle
plan, including raw face preparation and indexed distance writes. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Cost (Counted)
open FunnelSequence

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def runFramesFromTriangles (P : Input n) (triangles : RawTriangles n faces) (entry : Option (Entry faces))
    (frame : FunnelFrame n) (state : State n) : Counted (Option (State n)) :=
  let directory := buildDirectory triangles
  let program := compilePlan directory.out faces entry
  match program.out with
  | none => ⟨none,directory.steps+program.steps+16⟩
  | some plan =>
    let result := runFramePlan P plan frame state
    ⟨result.out,directory.steps+program.steps+result.steps+16⟩

theorem runFramesFromTriangles_verified {F : RootPaths P R root} {triangles : RawTriangles n faces}
    {entry : Option (Entry faces)} {plan : Plan n} {visited : List (Fin faces)}
    (hVisit : DirectoryVisits (buildDirectory triangles).out entry plan visited) (hDistinctFaces : visited.Nodup)
    {frame : FunnelFrame n} (hTrack : frame.Paths F)
    (hGeo : FrameGeometry P R root frame.leftTip frame.rightTip plan)
    {state : State n} {known : List (Fin n)} (hDistances : DistancesCorrect F state known)
    (hRows : RowsCorrect F state) (hUsed : ∀ x, frame.Uses x → x ∈ known)
    (hFresh : ∀ x ∈ plan.labels, x ∉ known) (hDistinct : plan.labels.Nodup) :
    ∃ final, (runFramesFromTriangles P triangles entry frame state).out = some final ∧
      (runFramesFromTriangles P triangles entry frame state).steps ≤
        110*((3*faces).log2+2)*max 1 (3*faces)+(3776*n.log2+3931)*faces+88 ∧
      DistancesCorrect F final (plan.labels ++ known) ∧ RowsCorrect F final ∧
      final.writes.map Prod.fst = plan.labels.reverse ++ state.writes.map Prod.fst := by
  obtain ⟨hCompile,hCompileCost,hPlanSize⟩ := compilePlan_distinct_verified hVisit hDistinctFaces
  obtain ⟨final,hRun,hRunCost,hFinalDist,hFinalRows,hFinalOrder⟩ :=
    runFramePlan_verified hGeo hTrack rfl rfl hDistances hRows hUsed hFresh hDistinct
  have hMake := buildDirectory_steps triangles
  have hCost := hRunCost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (3776*n.log2+3624) hPlanSize) 8)
  refine ⟨final,?_,?_,hFinalDist,hFinalRows,hFinalOrder⟩
  · simp only [runFramesFromTriangles,hCompile,hRun]
  · simp only [runFramesFromTriangles,hCompile]
    simp only [Nat.add_mul] at hCost ⊢
    omega

def boundarySeedFrame (P : Input n) (root q : Fin n) : FunnelFrame n :=
  ⟨root,root,q,.leaf root,twoVertexArm P root q⟩

def boundarySeedState (P : Input n) (root q : Fin n) : State n :=
  (⟨Vector.replicate n 0,[]⟩ : State n).recordParent P q root

theorem boundarySeed_verified (F : RootPaths P R root) {q : Fin n}
    (hGP : Projection.GeneralPosition P) (hNe : root ≠ q) (hVisible : Sees R (P.pt root) (P.pt q)) :
    Nonempty ((boundarySeedFrame P root q).Paths F) ∧ DistancesCorrect F (boundarySeedState P root q) [q,root] ∧
      RowsCorrect F (boundarySeedState P root q) ∧ ∀ x, (boundarySeedFrame P root q).Uses x → x ∈ [q,root] := by
  have hHop := (visible_iff_shortest_hop hNe hGP (F.feasible q) (F.nodup q) (F.shortest q)).mp hVisible
  have hDirect : F.paths q = F.paths root ++ [q] := by rw [F.root_path_nil]; exact hHop
  let initial : State n := ⟨Vector.replicate n 0,[]⟩
  have hDist : DistancesCorrect F initial [root] := by
    intro x hx
    rw [List.mem_singleton.mp hx,F.root_path_nil]
    change (Vector.replicate n (0 : ℝ))[root.val]'root.isLt = 0
    simp
  have hRows : RowsCorrect F initial := by
    intro row hRow
    exact (List.not_mem_nil hRow).elim
  refine ⟨⟨⟨[],[q],.leaf root,twoVertexArm_balanced P root q,rfl,rfl,by simp [boundarySeedFrame],hDirect,?_⟩⟩,
    recordParent_distances hDist List.mem_cons_self hDirect,recordParent_rows hRows hDirect,?_⟩
  · simp
  · intro x hx
    have hCases : x ∈ [root] ∨ x ∈ [root,q] := hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hCases ⊢
    tauto

/-- Include linear distance-vector initialization and the initial
boundary neighbor write. -/
def buildBoundaryParentTree (P : Input n) (triangles : RawTriangles n faces) (entry : Option (Entry faces))
    (root q : Fin n) : Counted (Option (State n)) :=
  let run := runFramesFromTriangles P triangles entry (boundarySeedFrame P root q) (boundarySeedState P root q)
  ⟨run.out,run.steps+4*n+40⟩

theorem buildBoundaryParentTree_verified (F : RootPaths P R root) {q : Fin n}
    (hGP : Projection.GeneralPosition P) (hNe : root ≠ q) (hEdge : Sees R (P.pt root) (P.pt q))
    {triangles : RawTriangles n faces} {entry : Option (Entry faces)} {plan : Plan n} {visited : List (Fin faces)}
    (hVisit : DirectoryVisits (buildDirectory triangles).out entry plan visited) (hDistinctFaces : visited.Nodup)
    (hGeo : FrameGeometry P R root root q plan)
    (hFresh : ∀ x ∈ plan.labels, x ∉ [q,root]) (hDistinct : plan.labels.Nodup)
    (hCovers : ∀ x : Fin n, x ≠ root → x ≠ q → x ∈ plan.labels) :
    let result := buildBoundaryParentTree P triangles entry root q
    ∃ final, result.out = some final ∧ result.steps ≤
      110*((3*faces).log2+2)*max 1 (3*faces)+(3776*n.log2+3931)*faces+4*n+128 ∧
      (∀ x, final.distance.get x = walkDistance P root (F.paths x)) ∧
      RowsCorrect F final ∧ final.writes.map Prod.fst = plan.labels.reverse ++ [q] ∧
      (final.writes.map Prod.fst).Nodup ∧
      (∀ x ≠ root, ∃ parent, (x,parent) ∈ final.writes ∧ chosenVertexParent F x = some parent) := by
  obtain ⟨⟨hTrack⟩,hDist,hRows,hUsed⟩ := boundarySeed_verified F hGP hNe hEdge
  obtain ⟨final,hOut,hCost,hFinalDist,hFinalRows,hOrder⟩ :=
    runFramesFromTriangles_verified hVisit hDistinctFaces hTrack hGeo hDist hRows hUsed hFresh hDistinct
  have hOrder' : final.writes.map Prod.fst = plan.labels.reverse ++ [q] := hOrder
  refine ⟨final,hOut,?_,?_,hFinalRows,hOrder',?_,?_⟩
  · change (runFramesFromTriangles P triangles entry (boundarySeedFrame P root q)
      (boundarySeedState P root q)).steps+4*n+40 ≤ _
    omega
  · intro x
    apply hFinalDist x
    by_cases hRoot : x = root
    · exact List.mem_append_right _ (by simp [hRoot])
    by_cases hQ : x = q
    · exact List.mem_append_right _ (by simp [hQ])
    exact List.mem_append_left _ (hCovers x hRoot hQ)
  · rw [hOrder']
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hDistinct,by simp,?_⟩
    intro x hx y hy he
    have hEq : x = q := he.trans (List.mem_singleton.mp hy)
    exact hFresh x (List.mem_reverse.mp hx) (by simp [hEq])
  · intro x hx
    have hIn : x ∈ final.writes.map Prod.fst := by
      rw [hOrder']
      by_cases hQ : x = q
      · exact List.mem_append_right _ (by simp [hQ])
      · exact List.mem_append_left _ (List.mem_reverse.mpr (hCovers x hx hQ))
    obtain ⟨⟨a,b⟩,hRow,rfl⟩ := List.mem_map.mp hIn
    exact ⟨b,hRow,hFinalRows (a,b) hRow⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
