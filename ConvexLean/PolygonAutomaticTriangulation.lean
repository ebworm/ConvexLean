import ConvexLean.PolygonAutomaticSparseArea
import ConvexLean.PolygonFastTriangulationBudget
import ConvexLean.PolygonMetricBoundaryTree

/-! Triangulate original coordinates and construct a metric shortest-path tree
using the counted fast subdivision. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open HalfEdge FunnelTraversal
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def CertifiedSubdivisionSetup.linearEdges (setup : CertifiedSubdivisionSetup n) : Prop :=
  ∀ {Q : Input n} {T : Set Point} (model : LoopRegion Q T) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition Q) (hX : Function.Injective fun i => (Q.pt i).1),
    (setup model hn hGP hX).out.edgeCount ≤ 3*n

private def triangulateWithSetup (setup : CertifiedSubdivisionSetup n)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) : Counted (Σ faces : ℕ, RawTriangles n faces) :=
  let graph := setup model hn hGP hX
  let mesh := triangulateMonotoneSubdivisionAt graph.out.exteriorDart graph.out.certificate
    hGP hX graph.out.nodup graph.out.forward
  ⟨mesh.out,graph.steps+mesh.steps+4⟩

private theorem triangulateWithSetup_verified [NeZero n] (setup : CertifiedSubdivisionSetup n) {budget : ℕ}
    (hSetup : setup.bounded budget) (hEdges : setup.linearEdges)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) :
    let result := triangulateWithSetup setup model hn hGP hX
    let raw := result.out.2
    result.out.1 = n-2 ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      (∀ i, raw.faceTurn P i < 0) ∧ result.steps ≤ budget+3300*(n*(n.log2+2))+88 := by
  let graph := setup model hn hGP hX
  let mesh := triangulateMonotoneSubdivisionAt graph.out.exteriorDart graph.out.certificate
    hGP hX graph.out.nodup graph.out.forward
  obtain ⟨hCount,hMesh,hCover,hCW,hWork⟩ :=
    triangulateMonotoneSubdivisionAt_verified hn graph.out.exteriorDart graph.out.certificate
      hGP hX graph.out.nodup graph.out.forward
  have hRun := hSetup model hn hGP hX
  have hGraph := subdivisionTriangulationBudget_linear_log (by omega) (hEdges model hn hGP hX)
  change subdivisionTriangulationBudget n graph.out.edgeCount ≤ _ at hGraph
  change mesh.steps ≤ subdivisionTriangulationBudget n graph.out.edgeCount at hWork
  refine ⟨hCount,hMesh,hCover,hCW,?_⟩
  change graph.steps+mesh.steps+4 ≤ _
  change graph.steps ≤ budget at hRun
  omega

private def triangulateInPreparedCoordinates (setup : CertifiedSubdivisionSetup n) (model : LoopRegion P R)
    (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) (Q : Input n) (hQ : Q = sheared P) :
    Counted (Σ faces : ℕ, RawTriangles n faces) :=
  triangulateWithSetup setup (hQ.symm ▸ model.sheared) hn
    (hQ.symm ▸ (generalPosition_sheared_iff P).mpr hGP) (hQ.symm ▸ sheared_x_injective P)

private theorem triangulateInPreparedCoordinates_eq (setup : CertifiedSubdivisionSetup n) (model : LoopRegion P R)
    (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) (Q : Input n) (hQ : Q = sheared P) :
    triangulateInPreparedCoordinates setup model hn hGP Q hQ =
      triangulateWithSetup setup model.sheared hn ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P) := by
  subst Q
  rfl

def triangulateRawFromSetup (setup : CertifiedSubdivisionSetup n) (model : LoopRegion P R)
    (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) : Counted (Σ faces : ℕ, RawTriangles n faces) :=
  let coordinates := CoordinateFastShear.run P
  let mesh := triangulateInPreparedCoordinates setup model hn hGP coordinates.out (CoordinateFastShear.run_out P)
  ⟨mesh.out,coordinates.steps+mesh.steps+4⟩

theorem triangulateRawFromSetup_verified [NeZero n] (setup : CertifiedSubdivisionSetup n) {budget : ℕ}
    (hSetup : setup.bounded budget) (hEdges : setup.linearEdges)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) :
    let result := triangulateRawFromSetup setup model hn hGP
    let raw := result.out.2
    result.out.1 = n-2 ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      (∀ i, raw.faceTurn P i < 0) ∧ result.steps ≤ budget+3600*(n*(n.log2+2))+92 := by
  let mesh := triangulateWithSetup setup model.sheared hn ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P)
  obtain ⟨hCount,hMesh,hCover,hCW,hCost⟩ := triangulateWithSetup_verified setup hSetup hEdges model.sheared hn
    ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P)
  have hOut : (triangulateRawFromSetup setup model hn hGP).out = mesh.out := by
    simp only [triangulateRawFromSetup,triangulateInPreparedCoordinates_eq,mesh]
  obtain ⟨hMesh',hCover'⟩ := rawTriangles_preserved_by_shear P mesh.out.2 hMesh hCover
  change ∀ i, mesh.out.2.faceTurn (sheared P) i < 0 at hCW
  have hCW' (i : Fin mesh.out.1) : mesh.out.2.faceTurn P i < 0 := by
    simpa only [RawTriangles.faceTurn,sheared,orient_shear] using hCW i
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hOut]; exact hCount
  · rw [hOut]; exact hMesh'
  · rw [hOut]; exact hCover'
  · rw [hOut]; exact hCW'
  · have hShear := CoordinateFastShear.run_steps P
    have hLinear : 150*(n.log2+2)*(n+1) ≤ 300*(n*(n.log2+2)) := calc
      _ = (150*(n+1))*(n.log2+2) := by ring
      _ ≤ (300*n)*(n.log2+2) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    change mesh.steps ≤ _ at hCost
    simp only [triangulateRawFromSetup,triangulateInPreparedCoordinates_eq]
    change (CoordinateFastShear.run P).steps+mesh.steps+4 ≤ _
    omega

def buildMetricRawTreeFromSetup [NeZero n] (setup : CertifiedSubdivisionSetup n) (model : LoopRegion P R)
    (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) (root : Fin n) : Counted (Option (IndexedTree n)) :=
  let mesh := triangulateRawFromSetup setup model hn hGP
  let tree := buildMetricMeshShortestPathTree P mesh.out.2 root
  ⟨tree.out,mesh.steps+tree.steps+8⟩

theorem buildMetricRawTreeFromSetup_verified [NeZero n] (setup : CertifiedSubdivisionSetup n) {budget : ℕ}
    (hSetup : setup.bounded budget) (hEdges : setup.linearEdges)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P) (root : Fin n) :
    let result := buildMetricRawTreeFromSetup setup model hn hGP root
    let trees := meshRootPaths model hn hGP
    ∃ tree, result.out = some tree ∧ tree.parent.get = rootParents trees root ∧
      (∀ v, tree.distance.get v = walkDistance P root ((trees root).paths v)) ∧
      result.steps ≤ budget+10100*(n*(n.log2+2))+136 := by
  let mesh := triangulateRawFromSetup setup model hn hGP
  obtain ⟨hCount,hMesh,hCover,hCW,hCost⟩ := triangulateRawFromSetup_verified setup hSetup hEdges model hn hGP
  obtain ⟨tree,hOut,hParent,hDistance,hTree⟩ := buildMetricMeshShortestPathTree_verified model hn mesh.out.2 hGP
    hCW hMesh hCover root
  have hFaces : mesh.out.1 ≤ n := hCount.symm ▸ Nat.sub_le n 2
  have hIndexed := indexedTreeSteps_linear_log (by omega) hFaces
  have hFrame : 180*(n.log2+2)*(n+1) ≤ 360*(n*(n.log2+2)) := calc
    _ = (180*(n+1))*(n.log2+2) := by ring
    _ ≤ (360*n)*(n.log2+2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hMass : 2*n ≤ n*(n.log2+2) := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left n (show 2 ≤ n.log2+2 by omega)
  refine ⟨tree,hOut,hParent,hDistance,?_⟩
  change mesh.steps ≤ _ at hCost
  change (buildMetricMeshShortestPathTree P mesh.out.2 root).steps ≤ _ at hTree
  change mesh.steps+(buildMetricMeshShortestPathTree P mesh.out.2 root).steps+8 ≤ _
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
