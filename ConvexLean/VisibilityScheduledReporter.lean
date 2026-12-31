import ConvexLean.VisibilityDeltaReplay
import ConvexLean.VisibilityTreeParents

/-! The scheduled visibility reporter takes the initial tree and sparse boundary changes. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem schedule_certified_of_rootPaths
    (hGP : Projection.GeneralPosition P) (trees : ∀ r : Fin n, RootPaths P R r)
    (order : Fin n ≃ Fin n) (first : List (Change n)) (es : List (Event n)) (initial : ParentMap n)
    (diffs : ScheduleDiffs order first es initial (rootParents trees)) :
    (schedule order first es).out.Certified P R := by
  apply schedule_certified order first es initial _ diffs
  intro s v hX
  exact rootParents_oneHop trees hGP (fun he => hX.ne (by rw [he]))

theorem scheduled_report_of_noncrossing (hx : Function.Injective (fun v => (P.pt v).1))
    (hGP : Projection.GeneralPosition P) (trees : ∀ r : Fin n, RootPaths P R r)
    (C : BoundaryOrder n) (noncrossing : BoundaryNoncrossing C trees)
    (order : Fin n ≃ Fin n) (previous : Fin n → Fin n) (first : List (Change n))
    (es : List (Event n)) (initial : ParentMap n)
    (diffs : ScheduleDiffs order first es initial (rootParents trees))
    (hFirst : first.length ≤ n)
    (hNo : (es.map fun e => (previous (order e.1),e.2.child)).Nodup)
    (hChange : ∀ e ∈ es, rootParents trees (previous (order e.1)) e.2.child ≠
      rootParents trees (C.next (previous (order e.1))) e.2.child) :
    let h := schedule_certified_of_rootPaths hGP trees order first es initial diffs
    (reportScheduled order first es h).out.Complete ∧
      (reportScheduled order first es h).out.edges.length = (visibleEdges P R).card ∧
      (reportScheduled order first es h).steps ≤ 252 * (n + (visibleEdges P R).card + 1) := by
  let h := schedule_certified_of_rootPaths hGP trees order first es initial diffs
  have hSize := schedule_edits_from_intervals hx C (rootParents trees)
    (rootParents_none_iff trees) (rootParents_intervals C trees noncrossing)
    (rootParents_visible trees) order previous first es hFirst hNo hChange
  rw [schedule_totalEdits] at hSize
  refine ⟨reportScheduled_complete order first es h, reports_exact_edge_count _ h,?_⟩
  have hSteps := reportScheduled_steps order first es h
  change (reportScheduled order first es h).steps ≤ _
  omega

end ConvexLean.PolygonVisibility.ParentJournal
