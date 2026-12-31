import ConvexLean.PolygonMovingWholeMeshReporter
import ConvexLean.PolygonOriginalIndexedReporter
import ConvexLean.PolygonMonotoneExactSize

/-! Construct original-coordinate area optima using the output-sensitive visibility sweep. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal FanPrepare
noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

def reportSparseFromMonotonePieces [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (pieces : List (MonotoneTriangulation.Piece n)) (hPart : MonotoneTriangulation.PiecePartition P pieces R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) : Counted (Reports P R) := by
  let mesh := MonotoneTriangulation.prepareLoopMesh P pieces
  have hChecked := MonotoneTriangulation.prepareLoopMesh_verified model hn hPart hGP hX
  obtain ⟨_,hMesh,hCover,hCW,_,_⟩ := hChecked
  let reported := reportSparseFromPolygonMesh model hn mesh.out.triangles hGP hX hCW hMesh hCover
  exact ⟨reported.out,mesh.steps+reported.steps+4⟩

theorem reportSparseFromMonotonePieces_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (pieces : List (MonotoneTriangulation.Piece n)) (hPart : MonotoneTriangulation.PiecePartition P pieces R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    let result := reportSparseFromMonotonePieces model hn pieces hPart hGP hX
    let m := (visibleEdges P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧
      result.steps ≤ 18000 * (m * (n.log2 + 2)) + 344 * n + 40 := by
  let mesh := MonotoneTriangulation.prepareLoopMesh P pieces
  obtain ⟨_,hMesh,hCover,hCW,_,_⟩ := MonotoneTriangulation.prepareLoopMesh_verified model hn hPart hGP hX
  obtain ⟨hFaces,hSetup⟩ := MonotoneTriangulation.prepareLoopMesh_exact_size model hn hPart hGP hX
  have hN : mesh.out.faces ≤ n := hFaces.symm ▸ Nat.sub_le _ _
  let reported := reportSparseFromPolygonMesh model hn mesh.out.triangles hGP hX hCW hMesh hCover
  obtain ⟨hComplete,hLength,hWork⟩ := reportSparseFromPolygonMesh_verified model hn mesh.out.triangles
    hGP hX hCW hMesh hCover hN
  refine ⟨hComplete,hLength,?_⟩
  change mesh.steps + reported.steps + 4 ≤ _
  change reported.steps ≤ _ at hWork
  change mesh.steps ≤ _ at hSetup
  omega

private def reportSparseFromPreparedPieces [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (pieces : List (MonotoneTriangulation.Piece n))
    (hPart : MonotoneTriangulation.PiecePartition (sheared P) pieces (shear (shearCoefficient P) '' R))
    (hGP : Projection.GeneralPosition P) (Q : Input n) (hQ : Q = sheared P) :
    Counted (Reports Q (shear (shearCoefficient P) '' R)) :=
  reportSparseFromMonotonePieces (hQ.symm ▸ model.sheared) hn pieces (hQ.symm ▸ hPart)
    (hQ.symm ▸ (generalPosition_sheared_iff P).mpr hGP) (hQ.symm ▸ sheared_x_injective P)

private theorem reportSparseFromPreparedPieces_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (pieces : List (MonotoneTriangulation.Piece n))
    (hPart : MonotoneTriangulation.PiecePartition (sheared P) pieces (shear (shearCoefficient P) '' R))
    (hGP : Projection.GeneralPosition P) (Q : Input n) (hQ : Q = sheared P) :
    let result := reportSparseFromPreparedPieces model hn pieces hPart hGP Q hQ
    let m := (originalVisiblePairs P R).card
    (show Reports (sheared P) (shear (shearCoefficient P) '' R) from hQ ▸ result.out).Complete ∧
      result.out.edges.length = m ∧ result.steps ≤ 18000*(m*(n.log2+2))+344*n+40 := by
  subst Q
  simpa only [reportSparseFromPreparedPieces,visibleEdges_sheared_card] using
    reportSparseFromMonotonePieces_verified model.sheared hn pieces hPart
      ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P)

def reportSparseFromOriginalMonotonePieces [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (pieces : List (MonotoneTriangulation.Piece n))
    (hPart : MonotoneTriangulation.PiecePartition (sheared P) pieces (shear (shearCoefficient P) '' R))
    (hGP : Projection.GeneralPosition P) : Counted (Reports (sheared P) (shear (shearCoefficient P) '' R)) :=
  let coordinates := CoordinateFastShear.run P
  let hQ : coordinates.out = sheared P := CoordinateFastShear.run_out P
  let reported := reportSparseFromPreparedPieces model hn pieces hPart hGP coordinates.out hQ
  ⟨hQ ▸ reported.out,coordinates.steps+reported.steps+4⟩

theorem reportSparseFromOriginalMonotonePieces_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (pieces : List (MonotoneTriangulation.Piece n))
    (hPart : MonotoneTriangulation.PiecePartition (sheared P) pieces (shear (shearCoefficient P) '' R))
    (hGP : Projection.GeneralPosition P) :
    let result := reportSparseFromOriginalMonotonePieces model hn pieces hPart hGP
    let m := (originalVisiblePairs P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧
      result.steps ≤ 150*(n.log2+2)*(n+1)+18000*(m*(n.log2+2))+344*n+44 := by
  let coordinates := CoordinateFastShear.run P
  let hQ : coordinates.out = sheared P := CoordinateFastShear.run_out P
  let reported := reportSparseFromPreparedPieces model hn pieces hPart hGP coordinates.out hQ
  obtain ⟨hComplete,hLength,hCost⟩ := reportSparseFromPreparedPieces_verified model hn pieces hPart hGP coordinates.out hQ
  have hCast {Q : Input n} (he : Q = sheared P) (r : Reports Q (shear (shearCoefficient P) '' R)) :
      (show Reports (sheared P) (shear (shearCoefficient P) '' R) from he ▸ r).edges = r.edges := by
    subst Q
    rfl
  refine ⟨hComplete,?_,?_⟩
  · change (show Reports (sheared P) (shear (shearCoefficient P) '' R) from hQ ▸ reported.out).edges.length = _
    rw [hCast]
    exact hLength
  · have hShear := CoordinateFastShear.run_steps P
    change coordinates.steps ≤ _ at hShear
    change reported.steps ≤ _ at hCost
    change coordinates.steps+reported.steps+4 ≤ _
    omega

def maximizeSparseSpatialAreaFromMonotonePieces [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (pieces : List (MonotoneTriangulation.Piece n))
    (hPart : MonotoneTriangulation.PiecePartition (sheared P) pieces (shear (shearCoefficient P) '' R))
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) : Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let reported := reportSparseFromOriginalMonotonePieces model hn pieces hPart hGP
  maximizeSpatialAreaFromShearedReport model.boundary hGP model.compact model.exterior model.left reported
    (reportSparseFromOriginalMonotonePieces_verified model hn pieces hPart hGP).1 size

theorem maximizeSparseSpatialAreaFromMonotonePieces_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (pieces : List (MonotoneTriangulation.Piece n))
    (hPart : MonotoneTriangulation.PiecePartition (sheared P) pieces (shear (shearCoefficient P) '' R))
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSparseSpatialAreaFromMonotonePieces model hn pieces hPart hGP size
    let m := (originalVisiblePairs P R).card
    ContainedBest P R size result.out ∧
      result.steps ≤ 150*(n.log2+2)*(n+1)+18000*(m*(n.log2+2))+344*n+46 +
        (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let report := reportSparseFromOriginalMonotonePieces model hn pieces hPart hGP
  obtain ⟨hComplete,_,hReport⟩ := reportSparseFromOriginalMonotonePieces_verified model hn pieces hPart hGP
  obtain ⟨hBest,hCost⟩ := maximizeSpatialAreaFromShearedReport_verified model.boundary hGP model.compact model.exterior
    model.left report hComplete size hSize
  refine ⟨hBest,?_⟩
  let charged := maximizeSpatialAreaFromShearedReport model.boundary hGP model.compact model.exterior model.left report hComplete size
  let m := (originalVisiblePairs P R).card
  let setup := 150*(n.log2+2)*(n+1)+18000*(m*(n.log2+2))+344*n
  let work := (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4))
  have hBound : report.steps ≤ setup+44 := hReport
  change charged.steps ≤ report.steps + _ + 2 at hCost
  rw [visibleEdges_sheared_card] at hCost
  change charged.steps ≤ setup+46+work
  calc
    charged.steps ≤ report.steps+work+2 := hCost
    _ ≤ setup+44+work+2 := Nat.add_le_add_right (Nat.add_le_add_right hBound _) _
    _ = setup+46+work := by rw [Nat.add_right_comm (setup+44) work 2,Nat.add_assoc]

def reportSparseFromPolygonBoundary [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) :
    Counted (Reports (sheared P) (shear (shearCoefficient P) '' R)) :=
  let mesh := prepareReportingMesh model hn hGP
  let reported := reportSparseFromPolygonMesh model.sheared hn mesh.out.val ((generalPosition_sheared_iff P).mpr hGP)
    (sheared_x_injective P) mesh.out.property.2.2 mesh.out.property.1 mesh.out.property.2.1
  ⟨reported.out, mesh.steps + reported.steps + 4⟩

theorem reportSparseFromPolygonBoundary_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := reportSparseFromPolygonBoundary model hn hGP
    let m := (originalVisiblePairs P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧
      result.steps ≤ 1200 * (n + 1) ^ 2 + 18000 * (m * (n.log2 + 2)) + 8 := by
  let mesh := prepareReportingMesh model hn hGP
  let report := reportSparseFromPolygonMesh model.sheared hn mesh.out.val ((generalPosition_sheared_iff P).mpr hGP)
    (sheared_x_injective P) mesh.out.property.2.2 mesh.out.property.1 mesh.out.property.2.1
  obtain ⟨hComplete,hLength,hWork⟩ := reportSparseFromPolygonMesh_verified model.sheared hn mesh.out.val
    ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P) mesh.out.property.2.2 mesh.out.property.1
    mesh.out.property.2.1 (Nat.sub_le _ _)
  rw [visibleEdges_sheared_card] at hLength hWork
  have hSetup := prepareReportingMesh_steps model hn hGP
  refine ⟨hComplete,hLength,?_⟩
  change mesh.steps + report.steps + 4 ≤ _
  change report.steps ≤ _ at hWork
  change mesh.steps ≤ _ at hSetup
  omega

def maximizeSparseSpatialAreaFromPolygonBoundary [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) : Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let reported := reportSparseFromPolygonBoundary model hn hGP
  maximizeSpatialAreaFromShearedReport model.boundary hGP model.compact model.exterior model.left reported
    (reportSparseFromPolygonBoundary_verified model hn hGP).1 size

theorem maximizeSparseSpatialAreaFromPolygonBoundary_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSparseSpatialAreaFromPolygonBoundary model hn hGP size
    let m := (originalVisiblePairs P R).card
    ContainedBest P R size result.out ∧
      result.steps ≤ 1200 * (n + 1) ^ 2 + 18000 * (m * (n.log2 + 2)) + 10 +
        (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let report := reportSparseFromPolygonBoundary model hn hGP
  obtain ⟨hComplete,_,hReport⟩ := reportSparseFromPolygonBoundary_verified model hn hGP
  obtain ⟨hBest,hCost⟩ := maximizeSpatialAreaFromShearedReport_verified model.boundary hGP model.compact model.exterior
    model.left report hComplete size hSize
  refine ⟨hBest,?_⟩
  let charged := maximizeSpatialAreaFromShearedReport model.boundary hGP model.compact model.exterior model.left report hComplete size
  let m := (originalVisiblePairs P R).card
  let limit := 1200 * (n + 1) ^ 2 + 18000 * (m * (n.log2 + 2))
  let work := (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4))
  have hBound : report.steps ≤ limit + 8 := hReport
  change charged.steps ≤ report.steps + _ + 2 at hCost
  rw [visibleEdges_sheared_card] at hCost
  change charged.steps ≤ limit + 10 + work
  calc
    charged.steps ≤ report.steps + work + 2 := hCost
    _ ≤ limit + 8 + work + 2 := Nat.add_le_add_right (Nat.add_le_add_right hBound _) _
    _ = limit + 10 + work := by rw [Nat.add_right_comm (limit + 8) work 2, Nat.add_assoc]

end
end ConvexLean.PolygonVisibility.ParentJournal
