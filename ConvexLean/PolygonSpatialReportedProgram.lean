import ConvexLean.PolygonSpatialFanSolve
import ConvexLean.PolygonBoundaryCosts
import ConvexLean.VisibilityDeltaReports

/-! Add the measured cost of a visibility reporter to the concrete
area solver and express the bound in the exact visibility edge count. -/

noncomputable section

namespace ConvexLean.PolygonVisibility.FanPrepare

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R} [NeZero n]

theorem runSpatialReportedArea_polygon_verified (B : S.CyclicBoundary) (F : FanModel P R) (hCompact : IsCompact R)
    (rep : Reports P R) (hComplete : rep.Complete) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    ContainedBest P R size (runSpatialReportedArea F rep hComplete size).out ∧
      (runSpatialReportedArea F rep hComplete size).steps ≤
        (432 * spatialFanFactor + 14743800964) *
          (rep.edges.length * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  have hCycle := B.report_edges F rep hComplete
  exact runSpatialReportedArea_verified F hCompact rep hComplete size hSize hCycle ((Nat.pos_of_ne_zero (NeZero.ne n)).trans_le hCycle)

end ConvexLean.PolygonVisibility.FanPrepare

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FanPrepare

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R} [NeZero n]

theorem completeReport_edge_count (rep : Reports P R) (hComplete : rep.Complete) :
    rep.edges.length = (visibleEdges P R).card := by
  have hEdges : rep.edges.toFinset = visibleEdges P R := by
    ext ⟨a, b⟩
    simp only [List.mem_toFinset, visibleEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨rep.canonical (a, b) h, rep.visible (a, b) h⟩, fun h => hComplete h.1 h.2⟩
  rw [← List.toFinset_card_of_nodup rep.nodup, hEdges]

def maximizeSpatialAreaFromReport (F : FanModel P R) (reported : Counted (Reports P R))
    (complete : reported.out.Complete) (size : Option ℕ) : Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let best := runSpatialReportedArea F reported.out complete size
  ⟨best.out, reported.steps + best.steps + 2⟩

theorem maximizeSpatialAreaFromReport_verified (B : S.CyclicBoundary) (F : FanModel P R) (hCompact : IsCompact R)
    (reported : Counted (Reports P R)) (complete : reported.out.Complete) (size : Option ℕ)
    (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSpatialAreaFromReport F reported complete size
    ContainedBest P R size result.out ∧
      result.steps ≤ reported.steps + (432 * spatialFanFactor + 14743800964) *
        ((visibleEdges P R).card * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) + 2 := by
  obtain ⟨hCorrect, hSteps⟩ := runSpatialReportedArea_polygon_verified B F hCompact reported.out complete size hSize
  rw [completeReport_edge_count reported.out complete] at hSteps
  exact ⟨hCorrect, Nat.add_le_add_right (Nat.add_le_add_left hSteps _) _⟩

end ConvexLean.PolygonVisibility.ParentJournal
