import ConvexLean.VisibilityRunSolve
import ConvexLean.PolygonSpatialReportedProgram
import ConvexLean.PolygonScheduledCounting

/-! Connect the certified visibility reporters to the concrete spatial
area solver for a simple polygon. -/

noncomputable section

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FanPrepare

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R} [NeZero n]

private theorem spatialArea_add_report_overhead {report area mass : ℕ}
    (hArea : area ≤ report + (432 * spatialFanFactor + 14743800964) * mass + 2)
    (hReport : report + 2 ≤ 1000 * mass) :
    area ≤ (432 * spatialFanFactor + 14743801964) * mass := by
  calc
    _ ≤ report + (432 * spatialFanFactor + 14743800964) * mass + 2 := hArea
    _ = (432 * spatialFanFactor + 14743800964) * mass + (report + 2) := by ac_rfl
    _ ≤ (432 * spatialFanFactor + 14743800964) * mass + 1000 * mass := Nat.add_le_add_left hReport _
    _ = _ := by rw [← Nat.add_mul, Nat.add_assoc]

def maximizeSpatialAreaWithRunSearch (F : FanModel P R)
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) (size : Option ℕ) :
    Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let reports := reportWithRunSearch order hn trees F.generalPosition hNo
  let complete : reports.out.Complete := (reportWithRunSearch_verified order hn trees F.generalPosition hNo F.horizontal).1
  maximizeSpatialAreaFromReport F reports complete size

theorem maximizeSpatialAreaWithRunSearch_verified (B : S.CyclicBoundary) (F : FanModel P R) (hCompact : IsCompact R)
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) (size : Option ℕ)
    (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSpatialAreaWithRunSearch F order hn trees hNo size
    ContainedBest P R size result.out ∧
      result.steps ≤ (432 * spatialFanFactor + 14743801964) *
        ((visibleEdges P R).card * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let reports := reportWithRunSearch order hn trees F.generalPosition hNo
  let m := (visibleEdges P R).card
  let D := (AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4
  obtain ⟨hComplete, hCycle, hCard, hReport⟩ := reportWithRunSearch_polygon_steps B F order hn trees hNo
  have hN : n ≤ m := by
    change n ≤ (visibleEdges P R).card
    rwa [← hCard]
  have hBase : n.log2 + 2 ≤ (n.log2 + 4) ^ 4 := calc
    _ ≤ n.log2 + 4 := by omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hD : n.log2 + 2 ≤ D := hBase.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hRate : reports.steps ≤ 800 * (m * D) :=
    hReport.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD))
  have hPos : 0 < m * D := Nat.mul_pos ((Nat.zero_lt_of_lt hn).trans_le hN) (by omega)
  have hExtra : reports.steps + 2 ≤ 1000 * (m * D) := by omega
  have hResult := maximizeSpatialAreaFromReport_verified B F hCompact reports hComplete size hSize
  exact ⟨hResult.1, spatialArea_add_report_overhead hResult.2 hExtra⟩

def BoundarySchedule.maximizeSpatialArea (schedule : BoundarySchedule P R) (F : FanModel P R) (size : Option ℕ) :
    Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let reports := schedule.report F.generalPosition
  let complete : reports.out.Complete := (schedule.report_verified F F.generalPosition).1
  maximizeSpatialAreaFromReport F reports complete size

theorem BoundarySchedule.maximizeSpatialArea_verified (schedule : BoundarySchedule P R) (B : S.CyclicBoundary)
    (F : FanModel P R) (hCompact : IsCompact R) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    ContainedBest P R size (schedule.maximizeSpatialArea F size).out ∧
      (schedule.maximizeSpatialArea F size).steps ≤ (432 * spatialFanFactor + 14743801964) *
        ((visibleEdges P R).card * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let reports := schedule.report F.generalPosition
  let m := (visibleEdges P R).card
  let D := (AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4
  obtain ⟨hComplete, hCard, hReport⟩ := schedule.report_verified F F.generalPosition
  have hCycle := B.report_edges F reports.out hComplete
  have hN : n ≤ m := by
    change n ≤ (visibleEdges P R).card
    rwa [← hCard]
  have hPositive := (Nat.pos_of_ne_zero (NeZero.ne n)).trans_le hN
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have hCharge := Nat.le_mul_of_pos_right m hD
  change reports.steps ≤ 252 * (n + m + 1) at hReport
  have hExtra : reports.steps + 2 ≤ 1000 * (m * D) := by omega
  have hResult := maximizeSpatialAreaFromReport_verified B F hCompact reports hComplete size hSize
  exact ⟨hResult.1, spatialArea_add_report_overhead hResult.2 hExtra⟩

end ConvexLean.PolygonVisibility.ParentJournal
