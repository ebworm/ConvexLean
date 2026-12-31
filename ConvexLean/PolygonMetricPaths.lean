import ConvexLean.PolygonMetricRegion
import ConvexLean.PolygonMeshIndexedReporter

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal (IndexedTree RawTriangles)

noncomputable section

variable {n faces : Nat} {P : Input n} {R : Set Point} {root : Fin n}

def RootPaths.similar (F : RootPaths P R root) (k : ℝ) :
    RootPaths (similarInput P k) (similarity k '' R) root where
  paths := F.paths
  feasible := fun v => (similarInput_walk_iff P k).mpr (F.feasible v)
  nodup := F.nodup
  shortest := fun v xs h => by
    simpa only [walkDistance_similarity] using mul_le_mul_of_nonneg_left
      (F.shortest v xs ((similarInput_walk_iff P k).mp h)) (similarityFactor_pos k).le
  unique := fun v xs h hSimple hMin =>
    F.unique v xs ((similarInput_walk_iff P k).mp h) hSimple (fun ys hy => by
      have hh := hMin ys ((similarInput_walk_iff P k).mpr hy)
      rw [walkDistance_similarity,walkDistance_similarity] at hh
      exact (mul_le_mul_iff_of_pos_left (similarityFactor_pos k)).mp hh)

def RootPaths.fromSimilarity {k : ℝ} (F : RootPaths (similarInput P k) (similarity k '' R) root) :
    RootPaths P R root where
  paths := F.paths
  feasible := fun v => (similarInput_walk_iff P k).mp (F.feasible v)
  nodup := F.nodup
  shortest := fun v xs h => by
    have hh := F.shortest v xs ((similarInput_walk_iff P k).mpr h)
    rw [walkDistance_similarity,walkDistance_similarity] at hh
    exact (mul_le_mul_iff_of_pos_left (similarityFactor_pos k)).mp hh
  unique := fun v xs h hSimple hMin =>
    F.unique v xs ((similarInput_walk_iff P k).mpr h) hSimple (fun ys hy => by
      simpa only [walkDistance_similarity] using mul_le_mul_of_nonneg_left
        (hMin ys ((similarInput_walk_iff P k).mp hy)) (similarityFactor_pos k).le)

theorem RootPaths.similar_paths_eq {k : ℝ} (F : RootPaths P R root)
    (G : RootPaths (similarInput P k) (similarity k '' R) root) (v : Fin n) : G.paths v = F.paths v :=
  F.unique v (G.fromSimilarity.paths v) (G.fromSimilarity.feasible v) (G.fromSimilarity.nodup v)
    (G.fromSimilarity.shortest v)

theorem rootParents_similarity {k : ℝ} (F : ∀ root : Fin n, RootPaths P R root)
    (G : ∀ root : Fin n, RootPaths (similarInput P k) (similarity k '' R) root) (v : Fin n) :
    rootParents G v = rootParents F v := by
  funext u
  rw [rootParents,rootParents,(F u).similar_paths_eq (G u)]

theorem similarity_triangle (k : ℝ) (a b c : Point) :
    similarity k '' Projection.triangle a b c = Projection.triangle (similarity k a) (similarity k b) (similarity k c) := by
  unfold Projection.triangle
  change similarityMap k '' convexHull ℝ {a,b,c} = _
  rw [(similarityMap k).image_convexHull]
  simp [Set.image_insert_eq,similarityMap]

theorem faceRegion_similarity (T : RawTriangles n faces) (P : Input n) (k : ℝ) (i : Fin faces) :
    T.faceRegion (similarInput P k) i = similarity k '' T.faceRegion P i := by
  simp only [RawTriangles.faceRegion,similarInput_pt,similarity_triangle]

theorem faceTurn_similarity (T : RawTriangles n faces) (P : Input n) (k : ℝ) (i : Fin faces) :
    T.faceTurn (similarInput P k) i = (1+k^2)*T.faceTurn P i := by
  simp only [RawTriangles.faceTurn,similarInput_pt,orient_similarity]

theorem conforming_similarity (T : RawTriangles n faces) (k : ℝ) (h : T.Conforming P) :
    T.Conforming (similarInput P k) := by
  constructor
  · intro i
    rw [faceTurn_similarity]
    exact mul_ne_zero (by positivity) (h.nondegenerate i)
  · intro i j hij
    rw [faceRegion_similarity,faceRegion_similarity]
    let f := similarityHomeomorph k
    change Disjoint (interior (f '' T.faceRegion P i)) (interior (f '' T.faceRegion P j))
    rw [← f.image_interior,← f.image_interior,Set.disjoint_left]
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp (h.disjoint i j hij) hx (f.injective he ▸ hy)

theorem meshCover_similarity (T : RawTriangles n faces) (k : ℝ) (h : (⋃ i, T.faceRegion P i) = R) :
    (⋃ i, T.faceRegion (similarInput P k) i) = similarity k '' R := by
  simp only [faceRegion_similarity]
  rw [← Set.image_iUnion,h]

/-- Run the indexed shortest-path algorithm on a similar polygon whose
    horizontal coordinates are distinct, then restore original distances. -/
def buildMetricMeshShortestPathTree [NeZero n] (P : Input n) (T : RawTriangles n faces) (root : Fin n) :
    Counted (Option (IndexedTree n)) :=
  let setup := prepareMetricInput P
  let result := buildPolygonMeshShortestPathTree (P := setup.out.points) T root
  let trees := result.out.map fun tree => ⟨tree.parent,tree.distance.map (fun d => d/setup.out.factor)⟩
  ⟨trees,setup.steps+result.steps+16*n+8⟩

theorem buildMetricMeshShortestPathTree_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (root : Fin n) :
    let result := buildMetricMeshShortestPathTree P T root
    let trees := meshRootPaths model hn hGP
    ∃ tree, result.out = some tree ∧ tree.parent.get = rootParents trees root ∧
      (∀ v, tree.distance.get v = walkDistance P root ((trees root).paths v)) ∧
      result.steps ≤ 180*(n.log2+2)*(n+1)+indexedTreeSteps n faces+40*n+108*faces+36 := by
  let k := shearCoefficient P
  let Q := similarInput P k
  let setup := prepareMetricInput P
  let original := meshRootPaths model hn hGP
  let similar := meshRootPaths (model.similar k) hn (similarInput_general P k hGP)
  have hCW' (i : Fin faces) : T.faceTurn Q i < 0 := by
    rw [faceTurn_similarity]
    exact mul_neg_of_pos_of_neg (by positivity) (hCW i)
  obtain ⟨tree,hOut,hParent,hDist,hWork⟩ := buildPolygonMeshShortestPathTree_verified (model.similar k) hn T
    (similarInput_general P k hGP) (metricInput_horizontal P) hCW' (conforming_similarity T k hMesh)
    (meshCover_similarity T k hCover) root
  let restored : IndexedTree n := ⟨tree.parent,tree.distance.map (fun d => d/similarityFactor k)⟩
  have hSetup := prepareMetricInput_steps P
  refine ⟨restored,?_,?_,?_,?_⟩
  · change ((buildPolygonMeshShortestPathTree (P := (prepareMetricInput P).out.points) T root).out.map
      fun t => IndexedTree.mk t.parent (t.distance.map (fun d => d/(prepareMetricInput P).out.factor))) = _
    rw [prepareMetricInput_out]
    change ((buildPolygonMeshShortestPathTree (P := Q) T root).out.map
      fun t => IndexedTree.mk t.parent (t.distance.map (fun d => d/similarityFactor k))) = _
    rw [hOut]
    rfl
  · exact hParent.trans (rootParents_similarity original similar root)
  · intro v
    change (tree.distance.map (fun d => d/similarityFactor k))[v.val] = _
    rw [Vector.getElem_map]
    change tree.distance.get v / similarityFactor k = _
    rw [hDist,walkDistance_similarity,(original root).similar_paths_eq (similar root)]
    field_simp [(similarityFactor_pos k).ne']
    rfl
  · change setup.steps+(buildPolygonMeshShortestPathTree (P := (prepareMetricInput P).out.points) T root).steps+16*n+8 ≤ _
    rw [prepareMetricInput_out]
    change setup.steps+(buildPolygonMeshShortestPathTree (P := Q) T root).steps+16*n+8 ≤ _
    change setup.steps ≤ _ at hSetup
    change (buildPolygonMeshShortestPathTree (P := Q) T root).steps ≤ _ at hWork
    omega

end
end ConvexLean.PolygonVisibility.ParentJournal
