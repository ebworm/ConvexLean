import ConvexLean.PolygonMeshIndexedReporter
import ConvexLean.PolygonOriginalSpatialArea
import ConvexLean.PolygonVisibilityPairCount

/-! Produce a certified visibility report and optimize area from raw boundary coordinates. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal FanPrepare
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def prepareReportingMesh (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) :
    Counted {T : RawTriangles n (n - 2) // T.Conforming (sheared P) ∧
      (⋃ i, T.faceRegion (sheared P) i) = shear (shearCoefficient P) '' R ∧ ∀ i, T.faceTurn (sheared P) i < 0} := by
  let prepared := preparePolygonTriangulation P
  have hVerified := prepareBoundaryTriangulation_verified (sheared P) ((generalPosition_sheared_iff P).mpr hGP)
    (sheared_x_injective P) model.sheared hn
  have hOut : prepared.out = (prepareBoundaryTriangulation (sheared P)).out := by
    simp only [prepared, preparePolygonTriangulation, CoordinateFastShear.run_out]
  have hSome : prepared.out.isSome := by
    obtain ⟨T, hT, _⟩ := hVerified
    rw [hOut, hT]
    rfl
  let T := prepared.out.get hSome
  refine ⟨⟨T, ?_⟩, prepared.steps + 4⟩
  obtain ⟨U, hU, hMesh, hCover, hCW, _⟩ := hVerified
  have hTU : T = U := by
    simp [T, hOut.trans hU]
  rw [hTU]
  exact ⟨hMesh, hCover, hCW⟩

theorem prepareReportingMesh_steps (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) :
    (prepareReportingMesh model hn hGP).steps ≤ 1200 * (n + 1) ^ 2 + 4 := by
  obtain ⟨_,_,_,_,_,hCost⟩ := preparePolygonTriangulation_verified P hGP model hn
  exact Nat.add_le_add_right hCost 4

def reportFromPolygonBoundary [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) :
    Counted (Reports (sheared P) (shear (shearCoefficient P) '' R)) :=
  let mesh := prepareReportingMesh model hn hGP
  let reported := reportFromPolygonMesh model.sheared hn mesh.out.val ((generalPosition_sheared_iff P).mpr hGP)
    (sheared_x_injective P) mesh.out.property.2.2 mesh.out.property.1 mesh.out.property.2.1
  ⟨reported.out, mesh.steps + reported.steps + 4⟩

theorem reportFromPolygonBoundary_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let report := reportFromPolygonBoundary model hn hGP
    let m := (originalVisiblePairs P R).card
    report.out.Complete ∧ report.out.edges.length = m ∧
      report.steps ≤ 1200 * (n + 1) ^ 2 + 7000 * ((n ^ 2 + m) * (n.log2 + 2)) + 12 * n + 12 := by
  let mesh := prepareReportingMesh model hn hGP
  obtain ⟨_, _, _, _, _, hPrep⟩ := preparePolygonTriangulation_verified P hGP model hn
  obtain ⟨hComplete, hLength, hReport⟩ := reportFromPolygonMesh_verified model.sheared hn mesh.out.val
    ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P) mesh.out.property.2.2
    mesh.out.property.1 mesh.out.property.2.1 (Nat.sub_le _ _)
  rw [visibleEdges_sheared_card] at hLength hReport
  refine ⟨hComplete, hLength, ?_⟩
  change (preparePolygonTriangulation P).steps + 4 +
    (reportFromPolygonMesh model.sheared hn mesh.out.val ((generalPosition_sheared_iff P).mpr hGP)
      (sheared_x_injective P) mesh.out.property.2.2 mesh.out.property.1 mesh.out.property.2.1).steps + 4 ≤ _
  omega

def maximizeSpatialAreaFromPolygonBoundary [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) : Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let reported := reportFromPolygonBoundary model hn hGP
  maximizeSpatialAreaFromShearedReport model.boundary hGP model.compact model.exterior model.left reported
    (reportFromPolygonBoundary_verified model hn hGP).1 size

theorem maximizeSpatialAreaFromPolygonBoundary_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSpatialAreaFromPolygonBoundary model hn hGP size
    let m := (originalVisiblePairs P R).card
    ContainedBest P R size result.out ∧
      result.steps ≤ 1200 * (n + 1) ^ 2 + 7000 * ((n ^ 2 + m) * (n.log2 + 2)) + 12 * n + 14 +
        (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let report := reportFromPolygonBoundary model hn hGP
  obtain ⟨hComplete, _, hReport⟩ := reportFromPolygonBoundary_verified model hn hGP
  obtain ⟨hBest, hCost⟩ := maximizeSpatialAreaFromShearedReport_verified model.boundary hGP model.compact model.exterior
    model.left report hComplete size hSize
  refine ⟨hBest, ?_⟩
  let charged := maximizeSpatialAreaFromShearedReport model.boundary hGP model.compact model.exterior
    model.left report hComplete size
  let m := (originalVisiblePairs P R).card
  let limit := 1200 * (n + 1) ^ 2 + 7000 * ((n ^ 2 + m) * (n.log2 + 2)) + 12 * n
  let work := (432 * spatialFanFactor + 14743800964) *
    (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4))
  have hBound : report.steps ≤ limit + 12 := hReport
  change charged.steps ≤ report.steps + _ + 2 at hCost
  rw [visibleEdges_sheared_card] at hCost
  change charged.steps ≤ limit + 14 + work
  calc
    charged.steps ≤ report.steps + work + 2 := hCost
    _ ≤ limit + 12 + work + 2 := Nat.add_le_add_right (Nat.add_le_add_right hBound _) _
    _ = limit + 14 + work := by
      rw [Nat.add_right_comm (limit + 12) work 2, Nat.add_assoc]

end
end ConvexLean.PolygonVisibility.ParentJournal
