import ConvexLean.PolygonFunnelParentArray
import ConvexLean.VisibilitySearchEvents

/-! Feed measured parent arrays to the boundary-run reporter. This version
builds one complete tree per root. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

structure IndexedTreeEntry (n faces : ℕ) where
  neighbor : Fin n
  face : Option (Entry faces)

structure IndexedTreeEntry.Certified (P : Input n) (R : Set Point) (triangles : RawTriangles n faces)
    (root : Fin n) (start : IndexedTreeEntry n faces) : Prop where
  distinct : root ≠ start.neighbor
  visible : Sees R (P.pt root) (P.pt start.neighbor)
  traversal : ∃ (plan : FunnelTraversal.Plan n) (visited : List (Fin faces)),
    DirectoryVisits (buildDirectory triangles).out start.face plan visited ∧ visited.Nodup ∧
    FrameGeometry P R root root start.neighbor plan ∧
    (∀ x ∈ plan.labels, x ∉ [start.neighbor, root]) ∧ plan.labels.Nodup ∧
    (∀ x : Fin n, x ≠ root → x ≠ start.neighbor → x ∈ plan.labels)

def buildBoundaryIndexedForest (P : Input n) (triangles : RawTriangles n faces) (entries : Vector (IndexedTreeEntry n faces) n) :
    Counted (Vector (Option (IndexedTree n)) n) :=
  let runs := Vector.ofFn (fun root =>
    let start := entries.get root
    buildBoundaryIndexedTree P triangles start.face root start.neighbor)
  ⟨runs.map Counted.out, (runs.toList.map Counted.steps).sum + 16 * n + 8⟩

def indexedTreeSteps (n faces : ℕ) : ℕ :=
  110 * ((3 * faces).log2 + 2) * max 1 (3 * faces) + (3776 * n.log2 + 3931) * faces + 24 * n + 152

def indexedForestParents (forest : Vector (Option (IndexedTree n)) n) (root : Fin n) : ParentMap n :=
  fun vertex => (forest.get root).bind fun t => t.parent.get vertex

theorem buildBoundaryIndexedForest_verified (triangles : RawTriangles n faces) (entries : Vector (IndexedTreeEntry n faces) n)
    (hEntries : ∀ root, IndexedTreeEntry.Certified P R triangles root (entries.get root))
    (trees : ∀ v : Fin n, RootPaths P R v) (hGP : Projection.GeneralPosition P) :
    let result := buildBoundaryIndexedForest P triangles entries
    (∀ root, ∃ tree, result.out.get root = some tree ∧ tree.parent.get = rootParents trees root ∧
      ∀ v, tree.distance.get v = walkDistance P root ((trees root).paths v)) ∧
    indexedForestParents result.out = rootParents trees ∧
    result.steps ≤ n * indexedTreeSteps n faces + 16 * n + 8 := by
  let calls (root : Fin n) := buildBoundaryIndexedTree P triangles (entries.get root).face root (entries.get root).neighbor
  have hEach (root : Fin n) : ∃ tree, (calls root).out = some tree ∧ tree.parent.get = rootParents trees root ∧
      (∀ v, tree.distance.get v = walkDistance P root ((trees root).paths v)) ∧
      (calls root).steps ≤ indexedTreeSteps n faces := by
    let input := hEntries root
    obtain ⟨plan, visited, hVisit, hNodup, hGeo, hFresh, hLabels, hCover⟩ := input.traversal
    exact buildBoundaryIndexedTree_verified trees hGP input.distinct input.visible hVisit hNodup hGeo hFresh hLabels hCover
  have hOut (root : Fin n) : (buildBoundaryIndexedForest P triangles entries).out.get root = (calls root).out := by
    change ((Vector.ofFn calls).map Counted.out)[root.val] = (calls root).out
    rw [Vector.getElem_map, Vector.getElem_ofFn]
  refine ⟨?_, ?_, ?_⟩
  · intro root
    obtain ⟨tree, hTree, hParent, hDist, _⟩ := hEach root
    exact ⟨tree, (hOut root).trans hTree, hParent, hDist⟩
  · funext root vertex
    obtain ⟨tree, hTree, hParent, _, _⟩ := hEach root
    change ((buildBoundaryIndexedForest P triangles entries).out.get root).bind (fun t => t.parent.get vertex) = _
    rw [hOut, hTree]
    exact congrFun hParent vertex
  · let runs := Vector.ofFn calls
    have hSum : (runs.toList.map Counted.steps).sum ≤ n * indexedTreeSteps n faces := by
      have hBound : ∀ call ∈ runs.toList, call.steps ≤ indexedTreeSteps n faces := by
        intro call hCall
        obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hCall
        have hi' : i < n := by simpa [runs] using hi
        have hEq : calls ⟨i, hi'⟩ = call := by simpa [runs] using hGet
        obtain ⟨_, _, _, _, hSteps⟩ := hEach ⟨i, hi'⟩
        rwa [hEq] at hSteps
      have hList := List.sum_le_length_nsmul (runs.toList.map Counted.steps) (indexedTreeSteps n faces) (by
        intro x hx
        obtain ⟨call, hCall, rfl⟩ := List.mem_map.mp hx
        exact hBound call hCall)
      simpa [nsmul_eq_mul] using hList
    change (runs.toList.map Counted.steps).sum + 16 * n + 8 ≤ _
    omega

def reportFromParentArrays [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hGP : Projection.GeneralPosition P) (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (parents : Fin n → ParentMap n) (hParents : parents = rootParents trees) : Counted (FanPrepare.Reports P R) :=
  let data := searchSnapshotEvents order hn parents
  let proof := schedule_certified_of_rootPaths hGP trees order data.out.first data.out.events data.out.initial
    (by subst parents; exact searchSnapshotEvents_diffs order hn trees hNo)
  let result := reportScheduled order data.out.first data.out.events proof
  ⟨result.out, data.steps + result.steps + 4⟩

theorem reportFromParentArrays_verified [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hGP : Projection.GeneralPosition P) (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (hx : Function.Injective fun v => (P.pt v).1) (parents : Fin n → ParentMap n) (hParents : parents = rootParents trees) :
    let result := reportFromParentArrays order hn trees hGP hNo parents hParents
    result.out.Complete ∧ result.out.edges.length = (visibleEdges P R).card ∧
      result.steps ≤ (16 * (n.log2 + 1) + 124) * (n + 2 * (visibleEdges P R).card) + 288 * n + 104 := by
  subst parents
  exact reportWithRunSearch_verified order hn trees hGP hNo hx

def reportWithBoundaryTrees [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hGP : Projection.GeneralPosition P) (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (triangles : RawTriangles n faces) (entries : Vector (IndexedTreeEntry n faces) n)
    (hEntries : ∀ root, IndexedTreeEntry.Certified P R triangles root (entries.get root)) : Counted (FanPrepare.Reports P R) :=
  let forest := buildBoundaryIndexedForest P triangles entries
  let reports := reportFromParentArrays order hn trees hGP hNo (indexedForestParents forest.out)
    (buildBoundaryIndexedForest_verified triangles entries hEntries trees hGP).2.1
  ⟨reports.out, forest.steps + reports.steps + 4⟩

theorem reportWithBoundaryTrees_verified [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hGP : Projection.GeneralPosition P) (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (hx : Function.Injective fun v => (P.pt v).1) (triangles : RawTriangles n faces) (entries : Vector (IndexedTreeEntry n faces) n)
    (hEntries : ∀ root, IndexedTreeEntry.Certified P R triangles root (entries.get root)) :
    let result := reportWithBoundaryTrees order hn trees hGP hNo triangles entries hEntries
    result.out.Complete ∧ result.out.edges.length = (visibleEdges P R).card ∧
      result.steps ≤ n * indexedTreeSteps n faces +
        (16 * (n.log2 + 1) + 124) * (n + 2 * (visibleEdges P R).card) + 304 * n + 116 := by
  let forest := buildBoundaryIndexedForest P triangles entries
  obtain ⟨_, hParents, hForest⟩ := buildBoundaryIndexedForest_verified triangles entries hEntries trees hGP
  obtain ⟨hComplete, hCount, hReports⟩ := reportFromParentArrays_verified order hn trees hGP hNo hx (indexedForestParents forest.out) hParents
  refine ⟨hComplete, hCount, ?_⟩
  change forest.steps ≤ _ at hForest
  change (reportFromParentArrays order hn trees hGP hNo (indexedForestParents forest.out) hParents).steps ≤ _ at hReports
  change forest.steps + (reportFromParentArrays order hn trees hGP hNo (indexedForestParents forest.out) hParents).steps + 4 ≤ _
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
