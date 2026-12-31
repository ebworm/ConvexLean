import ConvexLean.PolygonFunnelParentOnlyMesh
import ConvexLean.PolygonMetricPaths

/-! Resolve equal abscissae by a similarity without evaluating its Euclidean
scale factor. The shortest-path parents are invariant under the similarity. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal
noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

def prepareParentSimilarity (P : Input n) : Counted (Input n) :=
  let extrema := CoordinateFastShear.extrema P
  let k := extrema.out.1/(2*(1+extrema.out.2))
  ⟨similarInput P k,extrema.steps+32*n+12⟩

theorem prepareParentSimilarity_out (P : Input n) :
    (prepareParentSimilarity P).out = similarInput P (shearCoefficient P) :=
  congrArg MetricInput.points (prepareMetricInput_out P)

theorem prepareParentSimilarity_steps (P : Input n) :
    (prepareParentSimilarity P).steps ≤ 180*(n.log2+2)*(n+1) := by
  have h := prepareMetricInput_steps P
  change (CoordinateFastShear.extrema P).steps+32*n+16 ≤ _ at h
  change (CoordinateFastShear.extrema P).steps+32*n+12 ≤ _
  omega

def buildEuclideanMeshParentRow [NeZero n] (P : Input n) (T : RawTriangles n faces) (root : Fin n)
    (pick : Input n → FrameParentPicker n) : Counted (Option (Vector (Option (Fin n)) n)) :=
  let setup := prepareParentSimilarity P
  let result := buildPolygonMeshParentRow (P := setup.out) (pick setup.out) T root
  ⟨result.out,setup.steps+result.steps+4⟩

theorem buildEuclideanMeshParentRow_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (root : Fin n) (pick : Input n → FrameParentPicker n)
    (hPick : FrameParentPicker.Verified (pick (similarInput P (shearCoefficient P)))
      (meshRootPaths (model.similar (shearCoefficient P)) hn (similarInput_general P _ hGP) root) (704*n.log2+1100)) :
    let result := buildEuclideanMeshParentRow P T root pick
    ∃ parents, result.out = some parents ∧ parents.get = rootParents (meshRootPaths model hn hGP) root ∧
      result.steps ≤ 180*(n.log2+2)*(n+1) + indexedTreeSteps n faces + 24*n + 308*faces + 32 := by
  let k := shearCoefficient P
  let Q := similarInput P k
  let imageModel := model.similar k
  let setup := prepareParentSimilarity P
  let similar := meshRootPaths imageModel hn (similarInput_general P k hGP)
  have hCW' (i : Fin faces) : T.faceTurn Q i < 0 := by
    rw [faceTurn_similarity]
    exact mul_neg_of_pos_of_neg (by positivity) (hCW i)
  obtain ⟨parents,hOut,hParent,hWork⟩ := buildPolygonMeshParentRow_verified imageModel hn T
    (similarInput_general P k hGP) (metricInput_horizontal P) hCW' (conforming_similarity T k hMesh)
    (meshCover_similarity T k hCover) root (pick Q) hPick
  refine ⟨parents,?_,hParent.trans (rootParents_similarity (meshRootPaths model hn hGP) similar root),?_⟩
  · change (buildPolygonMeshParentRow (P := setup.out) (pick setup.out) T root).out = _
    rw [prepareParentSimilarity_out] <;> exact hOut
  · have hStep := prepareParentSimilarity_steps P
    change setup.steps + (buildPolygonMeshParentRow (P := setup.out) (pick setup.out) T root).steps + 4 ≤ _
    rw [show setup.out = Q from prepareParentSimilarity_out P]
    change (buildPolygonMeshParentRow (P := Q) (pick Q) T root).steps ≤ _ at hWork
    change setup.steps ≤ _ at hStep
    omega

end
end ConvexLean.PolygonVisibility.ParentJournal
