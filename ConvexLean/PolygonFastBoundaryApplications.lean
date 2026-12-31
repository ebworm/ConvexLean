import ConvexLean.PolygonFastSubdivision
import ConvexLean.PolygonAutomaticTriangulation

/-! End-to-end entry points for a simple polygon in original coordinates. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal FanPrepare
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} [NeZero n]

private theorem sweptSubdivisionSetup_linearEdges : CertifiedSubdivisionSetup.linearEdges (sweptSubdivisionSetup (n := n)) :=
  fun model hn hGP hX => sweptSubdivisionSetup_edgeCount model hn hGP hX

def prepareFastPolygonTriangulation (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) :
    Counted (Σ faces : ℕ, RawTriangles n faces) :=
  triangulateRawFromSetup sweptSubdivisionSetup model hn hGP

theorem prepareFastPolygonTriangulation_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := prepareFastPolygonTriangulation model hn hGP
    let raw := result.out.2
    result.out.1 = n-2 ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      (∀ i, raw.faceTurn P i < 0) ∧ result.steps ≤ 6004*(n*(n.log2+2))+92 := by
  simpa only [prepareFastPolygonTriangulation,sweptSubdivisionBudget,← Nat.add_mul] using
    triangulateRawFromSetup_verified sweptSubdivisionSetup sweptSubdivisionSetup_bounded sweptSubdivisionSetup_linearEdges
      model hn hGP

def buildFastMetricBoundaryShortestPathTree (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (root : Fin n) : Counted (Option (IndexedTree n)) :=
  buildMetricRawTreeFromSetup sweptSubdivisionSetup model hn hGP root

theorem buildFastMetricBoundaryShortestPathTree_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (root : Fin n) :
    let result := buildFastMetricBoundaryShortestPathTree model hn hGP root
    let trees := meshRootPaths model hn hGP
    ∃ tree, result.out = some tree ∧ tree.parent.get = rootParents trees root ∧
      (∀ v, tree.distance.get v = walkDistance P root ((trees root).paths v)) ∧
      result.steps ≤ 12504*(n*(n.log2+2))+136 := by
  simpa only [buildFastMetricBoundaryShortestPathTree,sweptSubdivisionBudget,← Nat.add_mul] using
    buildMetricRawTreeFromSetup_verified sweptSubdivisionSetup sweptSubdivisionSetup_bounded sweptSubdivisionSetup_linearEdges
      model hn hGP root

def reportFastVisibilityFromPolygonBoundary (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) : Counted (Reports (sheared P) (shear (shearCoefficient P) '' R)) :=
  reportSparseRawFromSetup sweptSubdivisionSetup (model.withLabelCycle (by omega)) hn hGP

theorem reportFastVisibilityFromPolygonBoundary_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) :
    let result := reportFastVisibilityFromPolygonBoundary model hn hGP
    let m := (originalVisiblePairs P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧ result.steps ≤ 21804*(m*(n.log2+2))+96 :=
  reportSparseRawFromSetup_linearithmic_rate sweptSubdivisionSetup 2404 sweptSubdivisionSetup_bounded
    (model.withLabelCycle (by omega)) hn hGP

omit [NeZero n] in
private theorem shearedReport_original_pair (report : Reports (sheared P) (shear (shearCoefficient P) '' R))
    (hComplete : report.Complete) {a b : Fin n} (hNe : a ≠ b) :
    ((a,b) ∈ report.edges ∨ (b,a) ∈ report.edges) ↔ Sees R (P.pt a) (P.pt b) := by
  have hShear (u v : Fin n) :
      Sees (shear (shearCoefficient P) '' R) ((sheared P).pt u) ((sheared P).pt v) ↔ Sees R (P.pt u) (P.pt v) :=
    sees_shear_iff _ _ _
  have hSwap : Sees R (P.pt b) (P.pt a) ↔ Sees R (P.pt a) (P.pt b) := by
    rw [Sees,Sees,segment_symm ℝ (P.pt b) (P.pt a)]
  constructor
  · rintro (h | h)
    · exact (hShear a b).mp (report.visible (a,b) h)
    · exact hSwap.mp ((hShear b a).mp (report.visible (b,a) h))
  · intro h
    have hXNe : ((sheared P).pt a).1 ≠ ((sheared P).pt b).1 := fun he => hNe (sheared_x_injective P he)
    rcases lt_or_gt_of_ne hXNe with hAB | hBA
    · exact Or.inl (hComplete (a := a) (b := b) hAB ((hShear a b).mpr h))
    · exact Or.inr (hComplete (a := b) (b := a) hBA ((hShear b a).mpr (hSwap.mpr h)))

theorem reportFastVisibilityFromPolygonBoundary_pair_iff (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) {a b : Fin n} (hNe : a ≠ b) :
    let report := (reportFastVisibilityFromPolygonBoundary model hn hGP).out
    ((a,b) ∈ report.edges ∨ (b,a) ∈ report.edges) ↔ Sees R (P.pt a) (P.pt b) :=
  shearedReport_original_pair _ (reportFastVisibilityFromPolygonBoundary_verified model hn hGP).1 hNe

def maximizeFastSpatialAreaFromPolygonBoundary (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) : Counted (Option (EmptyDagSolve.WeightedCandidate n)) :=
  maximizeSparseRawSpatialAreaFromSetup sweptSubdivisionSetup (model.withLabelCycle (by omega)) hn hGP size

theorem maximizeFastSpatialAreaFromPolygonBoundary_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    let result := maximizeFastSpatialAreaFromPolygonBoundary model hn hGP size
    let m := (originalVisiblePairs P R).card
    ContainedBest P R size result.out ∧ result.steps ≤ 21804*(m*(n.log2+2))+98 +
      (432 * spatialFanFactor + 14743800964) * (m * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) :=
  maximizeSparseRawSpatialAreaFromSetup_linearithmic_rate sweptSubdivisionSetup 2404 sweptSubdivisionSetup_bounded
    (model.withLabelCycle (by omega)) hn hGP size hSize

end
end ConvexLean.PolygonVisibility.ParentJournal
