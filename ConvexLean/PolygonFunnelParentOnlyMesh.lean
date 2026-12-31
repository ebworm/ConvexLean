import ConvexLean.PolygonFunnelParentOnlyPlan

/-! Compile the same mesh directory into a parent-only traversal and use the
actual boundary entry to initiate it. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelSequence FunnelTraversal
noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private def parentSeed (n : ℕ) {root q : Fin n} : Vector (Option (Fin n)) n :=
  (Vector.replicate n none).set q.val (some root) q.isLt

private def runParentFramesFromTriangles (P : Input n) (pick : FrameParentPicker n) (triangles : RawTriangles n faces)
    (entry : Option (Entry faces)) (frame : FunnelFrame n) (parents : Vector (Option (Fin n)) n) :
    Counted (Option (Vector (Option (Fin n)) n)) :=
  let directory := buildDirectory triangles
  let program := compilePlan directory.out faces entry
  match program.out with
  | none => ⟨none,directory.steps+program.steps+16⟩
  | some plan =>
    let result := runParentFramePlan P pick plan frame parents
    ⟨result.out,directory.steps+program.steps+result.steps+16⟩

private theorem runParentFramesFromTriangles_verified {F : RootPaths P R root} {pick : FrameParentPicker n}
    (hPick : FrameParentPicker.Verified pick F (704*n.log2+1100)) {triangles : RawTriangles n faces}
    {entry : Option (Entry faces)} {plan : FunnelTraversal.Plan n} {visited : List (Fin faces)}
    (hVisit : DirectoryVisits (buildDirectory triangles).out entry plan visited) (hDistinctFaces : visited.Nodup)
    {frame : FunnelFrame n} (hTrack : frame.Paths F) (hGeo : FrameGeometry P R root frame.leftTip frame.rightTip plan)
    {parents : Vector (Option (Fin n)) n} {known : List (Fin n)}
    (hExact : ∀ x ∈ known, parents.get x = chosenVertexParent F x) (hUsed : ∀ x, frame.Uses x → x ∈ known) :
    ∃ final, (runParentFramesFromTriangles P pick triangles entry frame parents).out = some final ∧
      (runParentFramesFromTriangles P pick triangles entry frame parents).steps ≤
        110*((3*faces).log2+2)*max 1 (3*faces)+(3776*n.log2+4131)*faces+88 ∧
      ∀ x ∈ plan.labels ++ known, final.get x = chosenVertexParent F x := by
  obtain ⟨hCompile,hCompileCost,hPlanSize⟩ := compilePlan_distinct_verified hVisit hDistinctFaces
  obtain ⟨final,hRun,hRunCost,hFinal⟩ := runParentFramePlan_verified hPick hGeo hTrack rfl rfl hExact hUsed
  have hMake := buildDirectory_steps triangles
  have hCost : (runParentFramePlan P pick plan frame parents).steps ≤ (3776*n.log2+3824)*faces+8 := calc
    _ ≤ (704*n.log2+1100+3072*n.log2+2724)*plan.size+8 := hRunCost
    _ ≤ (704*n.log2+1100+3072*n.log2+2724)*faces+8 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hPlanSize) _
    _ = _ := by ring
  refine ⟨final,by simp only [runParentFramesFromTriangles,hCompile,hRun],?_,hFinal⟩
  simp only [runParentFramesFromTriangles,hCompile]
  simp only [Nat.add_mul] at hCost ⊢
  omega

def buildPolygonMeshParentRow [NeZero n] (pick : FrameParentPicker n) (T : RawTriangles n faces) (root : Fin n) :
    Counted (Option (Vector (Option (Fin n)) n)) :=
  let starts := prepareBoundaryTreeEntries T (orderedPrevious n)
  let start := starts.out.get root
  let run := runParentFramesFromTriangles P pick T start.face
    (boundarySeedFrame P root start.neighbor) (parentSeed n (root := root) (q := start.neighbor))
  ⟨run.out,starts.steps+run.steps+16*n+48⟩

theorem buildPolygonMeshParentRow_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (root : Fin n) (pick : FrameParentPicker n)
    (hPick : FrameParentPicker.Verified pick (meshRootPaths model hn hGP root) (704*n.log2+1100)) :
    let result := buildPolygonMeshParentRow (P := P) pick T root
    ∃ parents, result.out = some parents ∧ parents.get = rootParents (meshRootPaths model hn hGP) root ∧
      result.steps ≤ indexedTreeSteps n faces + 24*n + 308*faces + 28 := by
  let starts := prepareBoundaryTreeEntries T (orderedPrevious n)
  let start := starts.out.get root
  let q := start.neighbor
  let F := meshRootPaths model hn hGP root
  let seed := parentSeed n (root := root) (q := q)
  let hExists := mesh_boundary_entries model hn T hGP hCW hCover
  let hGeo := mesh_boundary_entry_certified model hn T hGP hX hCW hMesh hCover
  have hStart := prepareBoundaryTreeEntries_certified T (orderedPrevious n) hExists hGeo root
  obtain ⟨plan,visited,hVisit,hNo,hFrame,_,_,hCovers⟩ := hStart.traversal
  obtain ⟨⟨hTrack⟩,_,_,hUses⟩ := boundarySeed_verified F hGP hStart.distinct hStart.visible
  have hHop := (visible_iff_shortest_hop hStart.distinct hGP (F.feasible q) (F.nodup q) (F.shortest q)).mp hStart.visible
  have hDirect : F.paths q = F.paths root ++ [q] := by rw [F.root_path_nil]; exact hHop
  have hExact (x : Fin n) (hx : x ∈ [q,root]) : seed.get x = chosenVertexParent F x := by
    rcases List.mem_cons.mp hx with rfl | hx
    · change ((Vector.replicate n (none : Option (Fin n))).set q.val (some root) q.isLt)[q.val] = _
      rw [Vector.getElem_set_self,chosenVertexParent_of_append hDirect]
    · have hx' := List.mem_singleton.mp hx
      subst x
      change ((Vector.replicate n (none : Option (Fin n))).set q.val (some root) q.isLt)[root.val] = _
      rw [Vector.getElem_set_ne q.isLt root.isLt (fun he => hStart.distinct (Fin.ext he.symm))]
      simp [chosenVertexParent,F.root_path_nil]
  obtain ⟨final,hFinal,hCost,hKnown⟩ :=
    runParentFramesFromTriangles_verified hPick hVisit hNo hTrack hFrame hExact hUses
  have hSetup := (prepareBoundaryTreeEntries_verified T (orderedPrevious n) hExists).2
  refine ⟨final,hFinal,?_,?_⟩
  · funext x
    rw [rootParents_reversed]
    apply hKnown x
    by_cases hRoot : x = root
    · exact List.mem_append_right _ (by simp [hRoot])
    by_cases hQ : x = q
    · exact List.mem_append_right _ (by simp [hQ])
    exact List.mem_append_left _ (hCovers x hRoot hQ)
  · change starts.steps + (runParentFramesFromTriangles P pick T start.face (boundarySeedFrame P root q) seed).steps +
      16*n+48 ≤ _
    change (runParentFramesFromTriangles P pick T start.face (boundarySeedFrame P root q) seed).steps ≤ _ at hCost
    change starts.steps ≤ _ at hSetup
    unfold indexedTreeSteps
    simp only [Nat.add_mul] at hCost ⊢
    omega

end
end ConvexLean.PolygonVisibility.ParentJournal
