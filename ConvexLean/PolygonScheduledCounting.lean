import ConvexLean.PolygonBoundaryCosts
import ConvexLean.VisibilityScheduledReporter
import ConvexLean.PolygonFanAreaCorrect

/-! Count visible cliques by replaying a certified schedule of boundary-root changes. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FanPrepare

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

/-- Geometric shortest-path data and the sparse schedule that realizes its parent maps. -/
structure BoundarySchedule (P : Input n) (R : Set Point) where
  trees : ∀ r : Fin n, RootPaths P R r
  boundary : BoundaryOrder n
  noncrossing : BoundaryNoncrossing boundary trees
  order : Fin n ≃ Fin n
  previous : Fin n → Fin n
  first : List (Change n)
  events : List (Event n)
  initial : ParentMap n
  diffs : ScheduleDiffs order first events initial (rootParents trees)
  first_le : first.length ≤ n
  changes_nodup : (events.map fun e => (previous (order e.1), e.2.child)).Nodup
  changes_parent : ∀ e ∈ events, rootParents trees (previous (order e.1)) e.2.child ≠
    rootParents trees (boundary.next (previous (order e.1))) e.2.child

def BoundarySchedule.report (A : BoundarySchedule P R) (hGP : Projection.GeneralPosition P) :
    Counted (Reports P R) :=
  reportScheduled A.order A.first A.events
    (schedule_certified_of_rootPaths hGP A.trees A.order A.first A.events A.initial A.diffs)

theorem BoundarySchedule.report_verified (A : BoundarySchedule P R) (F : FanModel P R)
    (hGP : Projection.GeneralPosition P) : (A.report hGP).out.Complete ∧
      (A.report hGP).out.edges.length = (visibleEdges P R).card ∧
      (A.report hGP).steps ≤ 252 * (n + (visibleEdges P R).card + 1) :=
  scheduled_report_of_noncrossing F.horizontal hGP A.trees A.boundary A.noncrossing A.order
    A.previous A.first A.events A.initial A.diffs A.first_le A.changes_nodup A.changes_parent

def BoundarySchedule.count (A : BoundarySchedule P R) (F : FanModel P R)
    (hGP : Projection.GeneralPosition P) : Counted ℕ :=
  let report := A.report hGP
  let result := countReported F report.out (A.report_verified F hGP).1
  ⟨result.out, report.steps + result.steps + 2⟩

theorem BoundarySchedule.count_verified (A : BoundarySchedule P R) (B : S.CyclicBoundary)
    (F : FanModel P R) (hGP : Projection.GeneralPosition P) (hn : 0 < n) :
    (∃ cliques : Finset (Finset (Fin n)), (∀ s, s ∈ cliques ↔ VisibleClique R P s) ∧
      (A.count F hGP).out = cliques.card) ∧
    (A.count F hGP).steps ≤ 48600001000 * ((visibleEdges P R).card * (n.log2 + 2)) := by
  let r := A.report hGP
  obtain ⟨hComplete, hCard, hReport⟩ := A.report_verified F hGP
  have hCycle := B.report_edges F r.out hComplete
  have hPositive := hn.trans_le hCycle
  have hCount := countReported_steps F r.out hComplete hCycle hPositive
  change r.out.edges.length = (visibleEdges P R).card at hCard
  change r.steps ≤ 252 * (n + (visibleEdges P R).card + 1) at hReport
  have hN : n ≤ (visibleEdges P R).card := by rwa [← hCard]
  have hM : 0 < (visibleEdges P R).card := hn.trans_le hN
  refine ⟨countReported_cliques F r.out hComplete, ?_⟩
  change r.steps + (countReported F r.out hComplete).steps + 2 ≤ _
  rw [show r.out.edges.length = (visibleEdges P R).card from hCard] at hCount
  have hCharge : (visibleEdges P R).card ≤ (visibleEdges P R).card * (n.log2 + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hExtra : r.steps + 2 ≤ 1000 * ((visibleEdges P R).card * (n.log2 + 2)) := by omega
  rw [show (48600001000 : ℕ) = 48600000000 + 1000 by decide, Nat.add_mul]
  omega

def BoundarySchedule.maximizeArea (A : BoundarySchedule P R) (B : AreaBuckets.SupportBatch)
    (F : FanModel P R) (hGP : Projection.GeneralPosition P) (size : Option ℕ) :
    Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let report := A.report hGP
  let result := runReportedArea B F report.out (A.report_verified F hGP).1 size
  ⟨result.out, report.steps + result.steps + 2⟩

theorem BoundarySchedule.maximizeArea_verified (A : BoundarySchedule P R) (C : S.CyclicBoundary)
    (B : AreaBuckets.SupportBatch) (F : FanModel P R) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (hn : 0 < n) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    ContainedBest P R size (A.maximizeArea B F hGP size).out ∧
    (A.maximizeArea B F hGP size).steps ≤ (432 * B.factor + 14743801964) *
      ((visibleEdges P R).card * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let r := A.report hGP
  let m := (visibleEdges P R).card
  let D := (AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4
  let factor := 432 * B.factor + 14743800964
  obtain ⟨complete, hCard, hReport⟩ := A.report_verified F hGP
  change r.out.edges.length = m at hCard
  change r.steps ≤ 252 * (n + m + 1) at hReport
  have hCycle := C.report_edges F r.out complete
  have hN : n ≤ m := hCard ▸ hCycle
  have hPos := hn.trans_le hN
  have hDPos : 0 < D := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have hCharge := Nat.le_mul_of_pos_right m hDPos
  have hExtra : r.steps + 2 ≤ 1000 * (m * D) := by omega
  obtain ⟨hCorrect, hArea⟩ := runReportedArea_verified B F hCompact r.out complete size hSize hCycle
    (hn.trans_le hCycle)
  refine ⟨hCorrect, ?_⟩
  change r.steps + (runReportedArea B F r.out complete size).steps + 2 ≤ (factor + 1000) * (m * D)
  change (runReportedArea B F r.out complete size).steps ≤ factor * (r.out.edges.length * D) at hArea
  rw [hCard] at hArea
  rw [Nat.add_mul]
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
