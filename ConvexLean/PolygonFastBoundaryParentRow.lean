import ConvexLean.PolygonFastBoundaryApplications
import ConvexLean.PolygonFunnelParentOnlySimilarity
import ConvexLean.PolygonFunnelTautSelector

/-! Build the Euclidean shortest-path parent tree directly from a boundary,
using orientation tests and without computing numerical path lengths. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelSequence FunnelTraversal
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} [NeZero n]

def buildFastEuclideanBoundaryParentRow (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (root : Fin n) : Counted (Option (Vector (Option (Fin n)) n)) :=
  let mesh := prepareFastPolygonTriangulation model hn hGP
  let result := buildEuclideanMeshParentRow P mesh.out.2 root (fun Q => selectTautFrameParent Q (polygonLabelCycle n))
  ⟨result.out,mesh.steps+result.steps+4⟩

theorem buildFastEuclideanBoundaryParentRow_verified (model : LoopRegion P R) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (root : Fin n) :
    let result := buildFastEuclideanBoundaryParentRow model hn hGP root
    ∃ parents, result.out = some parents ∧ parents.get = rootParents (meshRootPaths model hn hGP) root ∧
      result.steps ≤ 12600*(n*(n.log2+2))+128 := by
  let mesh := prepareFastPolygonTriangulation model hn hGP
  let M := model.similar (shearCoefficient P)
  let pick (Q : Input n) := selectTautFrameParent Q (polygonLabelCycle n)
  let run := buildEuclideanMeshParentRow P mesh.out.2 root pick
  have hPick : FrameParentPicker.Verified (pick (similarInput P (shearCoefficient P)))
      (meshRootPaths M hn (similarInput_general P _ hGP) root) (704*n.log2+1100) := by
    unfold pick
    rw [← M.next_eq_polygonLabelCycle (by omega)]
    exact selectTautFrameParent_verified M
  obtain ⟨hCount,hMesh,hCover,hCW,hCost⟩ := prepareFastPolygonTriangulation_verified model hn hGP
  obtain ⟨parents,hOut,hParent,hWork⟩ := buildEuclideanMeshParentRow_verified model hn mesh.out.2 hGP
    hCW hMesh hCover root pick hPick
  have hFaces : mesh.out.1 ≤ n := hCount.symm ▸ Nat.sub_le n 2
  have hIndexed := indexedTreeSteps_linear_log (by omega) hFaces
  have hFrame : 180*(n.log2+2)*(n+1) ≤ 360*(n*(n.log2+2)) := calc
    _ = (180*(n+1))*(n.log2+2) := by ring
    _ ≤ (360*n)*(n.log2+2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hMass : 2*n ≤ n*(n.log2+2) := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left n (show 2 ≤ n.log2+2 by omega)
  refine ⟨parents,hOut,hParent,?_⟩
  change mesh.steps ≤ _ at hCost
  change run.steps ≤ _ at hWork
  change mesh.steps+run.steps+4 ≤ _
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
