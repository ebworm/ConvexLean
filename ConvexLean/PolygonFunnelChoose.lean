import ConvexLean.PolygonFunnelCandidate
import ConvexLean.PolygonFunnelVisibility

/-! A reference implementation that evaluates the actual funnel-arm candidates. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private def better (score : Fin n → ℝ) (x : Fin n) : Option (Fin n) → Option (Fin n)
  | none => some x
  | some y => if score x ≤ score y then some x else some y

/-- Scan all eligible candidates and return one with the least score. -/
def chooseFunnelCandidate (test : Fin n → Counted Bool) (score : Fin n → ℝ) : List (Fin n) → Counted (Option (Fin n))
  | [] => ⟨none,8⟩
  | x :: xs =>
    let tested := test x
    let rest := chooseFunnelCandidate test score xs
    ⟨if tested.out then better score x rest.out else rest.out,tested.steps + rest.steps + 24⟩

def CandidateMinimum (test : Fin n → Counted Bool) (score : Fin n → ℝ) (xs : List (Fin n)) :
    Option (Fin n) → Prop
  | none => ∀ x ∈ xs, (test x).out ≠ true
  | some x => x ∈ xs ∧ (test x).out = true ∧ ∀ y ∈ xs, (test y).out = true → score x ≤ score y

theorem chooseFunnelCandidate_verified (test : Fin n → Counted Bool) (score : Fin n → ℝ)
    (xs : List (Fin n)) (budget : ℕ) (hBudget : ∀ x ∈ xs, (test x).steps ≤ budget) :
    let result := chooseFunnelCandidate test score xs
    CandidateMinimum test score xs result.out ∧ result.steps ≤ (budget+24) * xs.length + 8 := by
  induction xs with
  | nil => simp [chooseFunnelCandidate,CandidateMinimum]
  | cons x xs ih =>
    let rest := chooseFunnelCandidate test score xs
    obtain ⟨hRest,hRestSteps⟩ := ih (fun y hy => hBudget y (List.mem_cons_of_mem _ hy))
    change CandidateMinimum test score xs rest.out at hRest
    have hXSteps := hBudget x List.mem_cons_self
    have hSteps : (chooseFunnelCandidate test score (x :: xs)).steps ≤ (budget+24) * (x :: xs).length + 8 := by
      simp only [chooseFunnelCandidate,List.length_cons,Nat.mul_succ]
      omega
    refine ⟨?_,hSteps⟩
    change CandidateMinimum test score (x :: xs) (if (test x).out then better score x rest.out else rest.out)
    by_cases hX : (test x).out = true
    · rw [ite_eq_left hX]
      cases he : rest.out with
      | none =>
        simp only [better]
        simp only [he] at hRest
        refine ⟨List.mem_cons_self,hX,?_⟩
        intro y hy hY
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact (hRest y hy hY).elim
      | some y =>
        simp only [better]
        simp only [he] at hRest
        obtain ⟨hy,hyTrue,hyMin⟩ := hRest
        by_cases hBest : score x ≤ score y
        · rw [ite_eq_left hBest]
          refine ⟨List.mem_cons_self,hX,?_⟩
          intro z hz hZ
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_rfl
          · exact hBest.trans (hyMin z hz hZ)
        · rw [ite_eq_right hBest]
          refine ⟨List.mem_cons_of_mem _ hy,hyTrue,?_⟩
          intro z hz hZ
          rcases List.mem_cons.mp hz with rfl | hz
          · exact le_of_not_ge hBest
          · exact hyMin z hz hZ
    · rw [ite_eq_right hX]
      cases he : rest.out with
      | none =>
        simp only [he] at hRest
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hX
        · exact hRest y hy
      | some y =>
        simp only [he] at hRest
        obtain ⟨hy,hyTrue,hyMin⟩ := hRest
        refine ⟨List.mem_cons_of_mem _ hy,hyTrue,?_⟩
        intro z hz hZ
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (hX hZ).elim
        · exact hyMin z hz hZ

private theorem vertex_walk_terminal {s t : Fin n} {path : List (Fin n)}
    (h : VertexWalk P R s t path) : (s :: path).getLast? = some t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem final_predecessor_visible (F : RootPaths P R root) {v t : Fin n}
    (hFinal : F.paths t = F.paths v ++ [t]) : Sees R (P.pt v) (P.pt t) := by
  have hPath := F.feasible t
  rw [hFinal] at hPath
  obtain ⟨mid,hPre,hAfter⟩ := Walk.append_iff.mp hPath
  have hMid := Option.some.inj ((vertex_walk_terminal hPre).symm.trans (vertex_walk_terminal (F.feasible v)))
  subst mid
  cases hAfter with | cons hFirst hEmpty => exact hFirst

private theorem vertex_points_on_support {a v : Fin n} {path : List (Fin n)} (hv : v ∈ a :: path) :
    P.pt v ∈ vertexWalkSupport P a path := by
  induction path generalizing a with
  | nil => exact show P.pt v = P.pt a from congrArg P.pt (List.mem_singleton.mp hv)
  | cons b rest ih =>
    rcases List.mem_cons.mp hv with rfl | hTail
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (ih hTail)

private theorem cycle_vertex_in_trace {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) {u : Fin n} (hu : u ∈ B.cycleVertices) : P.pt u ∈ B.trace.support P := by
  obtain ⟨rank,hRank,hAt⟩ := List.mem_iff_getElem.mp hu
  let i : Fin B.cycleVertices.length := ⟨rank,hRank⟩
  let edge := (B.cycleVertices[i.val],B.cycleVertices[(finRotate _ i).val])
  have he : edge ∈ B.trace.edges :=
    (Trace.mem_ofCycle_edges B.cycleVertices_nodup ((by decide : 2 ≤ 3).trans B.cycleVertices_length)).mpr ⟨i,rfl⟩
  have hEq : edge.1 = u := hAt
  exact ⟨edge,he,by rw [← hEq]; exact left_mem_segment ℝ _ _⟩

private theorem trace_vertex_mem_cycle {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) {u : Fin n} (hu : ∃ e ∈ B.trace.edges, u = e.1 ∨ u = e.2) :
    u ∈ B.cycleVertices := by
  obtain ⟨e,he,hEnd⟩ := hu
  obtain ⟨i,rfl⟩ := (Trace.mem_ofCycle_edges B.cycleVertices_nodup
    ((by decide : 2 ≤ 3).trans B.cycleVertices_length)).mp he
  rcases hEnd with rfl | rfl <;> exact List.getElem_mem _

/-- The exact boundary comparison can be used as a reference implementation
of one funnel extension. Root distances are read from the initialized entries. -/
def referenceFunnelParent {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q)
    (model : FanModel P R) (rows : List (Fin n × Fin n)) (rootDistance : Fin n → ℝ) (target : Fin n) :
    Counted (Option (Fin n)) :=
  chooseFunnelCandidate (fun v => testVertexSight model rows v target)
    (fun v => rootDistance v + euclideanDistance (P.pt v) (P.pt target)) B.cycleVertices

theorem FunnelBoundary.referenceFunnelParent_correct {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (model : FanModel P R) (rows : List (Fin n × Fin n)) (hRows : ∀ e, e ∈ rows ↔ e ∈ S.sides)
    (rootDistance : Fin n → ℝ) (hDistance : ∀ v ∈ B.cycleVertices, rootDistance v = walkDistance P root (F.paths v))
    (hX : Function.Injective fun v => (P.pt v).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt p) (P.pt q), z ∈ frontier R)
    {v t : Fin n} (hNe : v ≠ t) (hFinal : F.paths t = F.paths v ++ [t])
    (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hOrient : orient (P.pt p) (P.pt q) (P.pt t) ≠ 0) :
    let result := referenceFunnelParent B model rows rootDistance t
    result.out = some v ∧ result.steps ≤ (16 * rows.length + 52) * B.cycleVertices.length + 8 := by
  let test := fun u => testVertexSight model rows u t
  let score := fun u => rootDistance u + euclideanDistance (P.pt u) (P.pt t)
  have hv := trace_vertex_mem_cycle B (B.chosen_predecessor_on_trace S hGP hX hLeft hCompact
    hExterior hFar split hRoot hConnected hAnchor hNe hFinal hCell hOrient)
  have hTest (u : Fin n) := testVertexSight_verified S model rows hRows hX u t
  obtain ⟨hBest,hBudget⟩ := chooseFunnelCandidate_verified test score B.cycleVertices
    (16 * rows.length + 28) (fun u _ => (hTest u).2)
  refine ⟨?_,hBudget⟩
  change (chooseFunnelCandidate test score B.cycleVertices).out = some v
  change CandidateMinimum test score B.cycleVertices (chooseFunnelCandidate test score B.cycleVertices).out at hBest
  have hvTest : (test v).out = true := (hTest v).1.mpr (final_predecessor_visible F hFinal)
  cases he : (chooseFunnelCandidate test score B.cycleVertices).out with
  | none =>
    have hNo : CandidateMinimum test score B.cycleVertices none := by simpa only [he] using hBest
    exact (hNo v hv hvTest).elim
  | some u =>
    obtain ⟨hu,huTest,huBest⟩ : CandidateMinimum test score B.cycleVertices (some u) := he ▸ hBest
    have hSee := (hTest u).1.mp huTest
    have hWalk : VertexWalk P R root t (F.paths u ++ [t]) := (F.feasible u).append (.cons hSee (.nil _))
    have hTargetFar : P.pt t ∈ split.far := hCell (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
    have hTargetOff : P.pt t ∉ split.near := by
      intro hNear
      exact hOrient (segment_collinear (show P.pt t ∈ segment ℝ (P.pt p) (P.pt q) from
        split.shared ▸ (show P.pt t ∈ split.near ∩ split.far from ⟨hNear,hTargetFar⟩)))
    have hSupport := B.trace_stays_near S hLeft hCompact split hRoot
    have huNear := hSupport (cycle_vertex_in_trace B hu)
    have hRouteNear := F.support_stays_near S hLeft hCompact split hRoot huNear
    have hNoRepeat : t ∉ root :: F.paths u := fun h => hTargetOff (hRouteNear (vertex_points_on_support h))
    have hSimple : (root :: (F.paths u ++ [t])).Nodup := by
      rw [← List.cons_append]
      exact List.nodup_append.mpr ⟨F.nodup u,by simp,
        fun x hx y hy heq => hNoRepeat ((heq.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
    have hUpper := huBest v hv hvTest
    change rootDistance u + euclideanDistance (P.pt u) (P.pt t) ≤
      rootDistance v + euclideanDistance (P.pt v) (P.pt t) at hUpper
    rw [hDistance u hu,hDistance v hv] at hUpper
    have hLe : walkDistance P root (F.paths u ++ [t]) ≤ walkDistance P root (F.paths t) := by
      rw [hFinal,walkDistance_append (F.feasible u),walkDistance_append (F.feasible v)]
      simpa [walkDistance] using hUpper
    have hSame := F.unique t _ hWalk hSimple (fun ys hy => hLe.trans (F.shortest t ys hy))
    rw [hFinal] at hSame
    have hSamePath := List.append_cancel_right hSame
    have hU : u = v := by
      have hLast := vertex_walk_terminal (F.feasible u)
      rw [hSamePath,vertex_walk_terminal (F.feasible v)] at hLast
      exact (Option.some.inj hLast).symm
    exact congrArg some hU

end

end ConvexLean.PolygonVisibility.ParentJournal
