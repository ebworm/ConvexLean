import ConvexLean.PolygonSpatialAreaShear
import ConvexLean.PolygonSpatialReportedProgram

/-! Recover optimum area on the original polygon from a report on the
sheared coordinates. The report retains its own measured cost. -/

noncomputable section

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FanPrepare

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R} [NeZero n]

def maximizeSpatialAreaFromShearedReport (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hLeft : S.LeftNeighborhood)
    (reported : Counted (Reports (sheared P) (shear (shearCoefficient P) '' R)))
    (complete : reported.out.Complete) (size : Option ℕ) : Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  maximizeSpatialAreaFromReport (B.shearedFanModel hGP hCompact hOutside hLeft) reported complete size

theorem maximizeSpatialAreaFromShearedReport_verified (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hLeft : S.LeftNeighborhood)
    (reported : Counted (Reports (sheared P) (shear (shearCoefficient P) '' R)))
    (complete : reported.out.Complete) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSpatialAreaFromShearedReport B hGP hCompact hOutside hLeft reported complete size
    let m := (visibleEdges (sheared P) (shear (shearCoefficient P) '' R)).card
    ContainedBest P R size result.out ∧
      result.steps ≤ reported.steps + (432 * spatialFanFactor + 14743800964) *
        (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) + 2 := by
  let F := B.shearedFanModel hGP hCompact hOutside hLeft
  have hImage : IsCompact (shear (shearCoefficient P) '' R) :=
    (shearHomeomorph (shearCoefficient P)).isCompact_image.mpr hCompact
  obtain ⟨hCorrect, hCost⟩ := maximizeSpatialAreaFromReport_verified B.sheared F hImage reported complete size hSize
  exact ⟨(containedBest_sheared_iff size _).mp hCorrect, hCost⟩

end ConvexLean.PolygonVisibility.ParentJournal
