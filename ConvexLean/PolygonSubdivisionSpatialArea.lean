import ConvexLean.PolygonHalfEdgeMonotoneAssembly
import ConvexLean.PolygonOutputSensitiveArea

/-! The actual half-edge mesh of a certified monotone subdivision supplies
the sparse visibility sweep and the original-coordinate area optimizer. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open HalfEdge FunnelTraversal FanPrepare
noncomputable section

variable {n g : ℕ} {P : Input n} {R : Set Point} {edges : Edges n g}

def subdivisionTriangulationBudget (n g : ℕ) : ℕ :=
  128*((2*g).log2+2)*max 1 (2*g)+312*g+922*n+84

def reportSparseFromMonotoneSubdivision [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model edges) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) : Counted (Reports P R) := by
  let mesh := triangulateMonotoneSubdivision C hGP hX hNo hRight
  obtain ⟨_,hMesh,hCover,hCW,_⟩ := triangulateMonotoneSubdivision_verified hn C hGP hX hNo hRight
  let report := reportSparseFromPolygonMesh model hn mesh.out.2 hGP hX hCW hMesh hCover
  exact ⟨report.out,mesh.steps+report.steps+4⟩

theorem reportSparseFromMonotoneSubdivision_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model edges) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1) :
    let result := reportSparseFromMonotoneSubdivision model hn C hGP hX hNo hRight
    let m := (visibleEdges P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧
      result.steps ≤ subdivisionTriangulationBudget n g+18000*(m*(n.log2+2))+4 := by
  let mesh := triangulateMonotoneSubdivision C hGP hX hNo hRight
  obtain ⟨hCount,hMesh,hCover,hCW,hWork⟩ := triangulateMonotoneSubdivision_verified hn C hGP hX hNo hRight
  have hFaces : mesh.out.1 ≤ n := hCount.symm ▸ Nat.sub_le _ _
  let report := reportSparseFromPolygonMesh model hn mesh.out.2 hGP hX hCW hMesh hCover
  obtain ⟨hComplete,hLength,hReport⟩ := reportSparseFromPolygonMesh_verified model hn mesh.out.2 hGP hX hCW hMesh hCover hFaces
  refine ⟨hComplete,hLength,?_⟩
  change mesh.steps+report.steps+4 ≤ _
  change mesh.steps ≤ subdivisionTriangulationBudget n g at hWork
  change report.steps ≤ _ at hReport
  omega

private def reportSparseFromPreparedSubdivision [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model.sheared edges) (hGP : Projection.GeneralPosition P)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, ((sheared P).pt e.1).1 < ((sheared P).pt e.2).1)
    (Q : Input n) (hQ : Q = sheared P) : Counted (Reports Q (shear (shearCoefficient P) '' R)) := by
  subst Q
  exact reportSparseFromMonotoneSubdivision model.sheared hn C ((generalPosition_sheared_iff P).mpr hGP)
    (sheared_x_injective P) hNo hRight

private theorem reportSparseFromPreparedSubdivision_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model.sheared edges) (hGP : Projection.GeneralPosition P)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, ((sheared P).pt e.1).1 < ((sheared P).pt e.2).1)
    (Q : Input n) (hQ : Q = sheared P) :
    let result := reportSparseFromPreparedSubdivision model hn C hGP hNo hRight Q hQ
    let m := (originalVisiblePairs P R).card
    (show Reports (sheared P) (shear (shearCoefficient P) '' R) from hQ ▸ result.out).Complete ∧
      result.out.edges.length = m ∧ result.steps ≤ subdivisionTriangulationBudget n g+18000*(m*(n.log2+2))+4 := by
  subst Q
  simpa only [reportSparseFromPreparedSubdivision,visibleEdges_sheared_card] using
    reportSparseFromMonotoneSubdivision_verified model.sheared hn C ((generalPosition_sheared_iff P).mpr hGP)
      (sheared_x_injective P) hNo hRight

def reportSparseFromOriginalSubdivision [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model.sheared edges) (hGP : Projection.GeneralPosition P)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, ((sheared P).pt e.1).1 < ((sheared P).pt e.2).1) :
    Counted (Reports (sheared P) (shear (shearCoefficient P) '' R)) :=
  let coordinates := CoordinateFastShear.run P
  let hQ : coordinates.out = sheared P := CoordinateFastShear.run_out P
  let report := reportSparseFromPreparedSubdivision model hn C hGP hNo hRight coordinates.out hQ
  ⟨hQ ▸ report.out,coordinates.steps+report.steps+4⟩

theorem reportSparseFromOriginalSubdivision_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model.sheared edges) (hGP : Projection.GeneralPosition P)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, ((sheared P).pt e.1).1 < ((sheared P).pt e.2).1) :
    let result := reportSparseFromOriginalSubdivision model hn C hGP hNo hRight
    let m := (originalVisiblePairs P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧
      result.steps ≤ 150*(n.log2+2)*(n+1)+subdivisionTriangulationBudget n g+18000*(m*(n.log2+2))+8 := by
  let coordinates := CoordinateFastShear.run P
  let hQ : coordinates.out = sheared P := CoordinateFastShear.run_out P
  let report := reportSparseFromPreparedSubdivision model hn C hGP hNo hRight coordinates.out hQ
  obtain ⟨hComplete,hLength,hCost⟩ := reportSparseFromPreparedSubdivision_verified model hn C hGP hNo hRight coordinates.out hQ
  have hCast {Q : Input n} (h : Q = sheared P) (r : Reports Q (shear (shearCoefficient P) '' R)) :
      (show Reports (sheared P) (shear (shearCoefficient P) '' R) from h ▸ r).edges = r.edges := by
    subst Q
    rfl
  refine ⟨hComplete,?_,?_⟩
  · change (show Reports (sheared P) (shear (shearCoefficient P) '' R) from hQ ▸ report.out).edges.length = _
    rw [hCast]
    exact hLength
  · have hShear := CoordinateFastShear.run_steps P
    change coordinates.steps ≤ _ at hShear
    change report.steps ≤ _ at hCost
    change coordinates.steps+report.steps+4 ≤ _
    omega

def maximizeSparseSpatialAreaFromSubdivision [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model.sheared edges) (hGP : Projection.GeneralPosition P)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, ((sheared P).pt e.1).1 < ((sheared P).pt e.2).1)
    (size : Option ℕ) : Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  let report := reportSparseFromOriginalSubdivision model hn C hGP hNo hRight
  maximizeSpatialAreaFromShearedReport model.boundary hGP model.compact model.exterior model.left report
    (reportSparseFromOriginalSubdivision_verified model hn C hGP hNo hRight).1 size

theorem maximizeSparseSpatialAreaFromSubdivision_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (C : MonotoneSubdivision model.sheared edges) (hGP : Projection.GeneralPosition P)
    (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, ((sheared P).pt e.1).1 < ((sheared P).pt e.2).1)
    (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeSparseSpatialAreaFromSubdivision model hn C hGP hNo hRight size
    let m := (originalVisiblePairs P R).card
    ContainedBest P R size result.out ∧
      result.steps ≤ 150*(n.log2+2)*(n+1)+subdivisionTriangulationBudget n g+18000*(m*(n.log2+2))+10 +
        (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let report := reportSparseFromOriginalSubdivision model hn C hGP hNo hRight
  obtain ⟨hComplete,_,hReport⟩ := reportSparseFromOriginalSubdivision_verified model hn C hGP hNo hRight
  obtain ⟨hBest,hCost⟩ := maximizeSpatialAreaFromShearedReport_verified model.boundary hGP model.compact model.exterior
    model.left report hComplete size hSize
  refine ⟨hBest,?_⟩
  let charged := maximizeSpatialAreaFromShearedReport model.boundary hGP model.compact model.exterior model.left report hComplete size
  let m := (originalVisiblePairs P R).card
  let setup := 150*(n.log2+2)*(n+1)+subdivisionTriangulationBudget n g+18000*(m*(n.log2+2))
  let work := (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4))
  have hBound : report.steps ≤ setup+8 := hReport
  change charged.steps ≤ report.steps + _ + 2 at hCost
  rw [visibleEdges_sheared_card] at hCost
  change charged.steps ≤ setup+10+work
  calc
    charged.steps ≤ report.steps+work+2 := hCost
    _ ≤ setup+8+work+2 := Nat.add_le_add_right (Nat.add_le_add_right hBound _) _
    _ = setup+10+work := by rw [Nat.add_right_comm (setup+8) work 2,Nat.add_assoc]

end

end ConvexLean.PolygonVisibility.ParentJournal
