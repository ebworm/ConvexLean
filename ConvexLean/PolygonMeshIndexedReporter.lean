import ConvexLean.PolygonMeshSubtreeCertificate
import ConvexLean.PolygonMeshTraversalPartition
import ConvexLean.PolygonFunnelBoundaryEntries
import ConvexLean.PolygonTriangulationBoundaryLookup
import ConvexLean.PolygonGeodesicUnique

/-! Turn an actual polygon mesh into indexed shortest-path trees and reports. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal FanPrepare
noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

def orderedBoundary [NeZero n] (hn : 3 ≤ n) : BoundaryOrder n :=
  BoundaryOrder.ofEnumeration (Equiv.refl _) (by omega)

theorem orderedBoundary_next [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n) (i : Fin n) :
    (orderedBoundary hn).next i = model.boundary.next i := by
  rw [congrFun model.order i]
  exact BoundaryOrder.ofEnumeration_next (Equiv.refl _) (by omega) i

def orderedPrevious (n : ℕ) [NeZero n] : Vector (Fin n) n :=
  Vector.ofFn (BoundaryOrder.previousInEnumeration (Equiv.refl _))

theorem orderedPrevious_get [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n) (i : Fin n) :
    (orderedPrevious n).get i = model.boundary.next.symm i := by
  apply model.boundary.next.injective
  rw [model.boundary.next.apply_symm_apply, ← orderedBoundary_next model hn]
  have he : (orderedPrevious n).get i = BoundaryOrder.previousInEnumeration (Equiv.refl _) i := by
    simp [orderedPrevious, Vector.get]
    exact Fin.ext rfl
  rw [he]
  exact BoundaryOrder.ofEnumeration_previous (Equiv.refl _) (by omega) i

theorem mesh_boundary_entries [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P)
    (hCW : ∀ i, T.faceTurn P i < 0) (hCover : (⋃ i, T.faceRegion P i) = R) (root : Fin n) :
    ∃ e : FunnelTraversal.Entry faces, (T.occurrence e).first = root ∧ (T.occurrence e).second = (orderedPrevious n).get root := by
  rw [orderedPrevious_get model hn]
  exact T.boundary_side_reversed_occurs model.sides model.left hGP hCover hCW (model.boundary.incoming root)

theorem mesh_boundary_entry_certified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (root : Fin n) (e : FunnelTraversal.Entry faces) (hp : (T.occurrence e).first = root)
    (hq : (T.occurrence e).second = (orderedPrevious n).get root) :
    IndexedTreeEntry.Certified P R T root ⟨(orderedPrevious n).get root, some e⟩ := by
  let B := model.boundary
  have hCycle := model.boundary_isCycle (by omega)
  let D := MeshTraversalCuts.ofPolygon T B (orderedBoundary hn) (orderedBoundary_next model hn)
    model.left model.compact model.exterior hGP hX hCW hMesh hCover
  have hConn := T.dual_connected_along_boundary model.sides B hCycle model.left hGP hCW hMesh hCover
  have hSide : ((T.occurrence e).second, (T.occurrence e).first) ∈ model.sides.sides := by
    rw [hp, hq, orderedPrevious_get model hn]
    exact B.incoming root
  have hCert := D.boundary_entry_certified model.sides B hCycle model.left hGP hX model.compact model.exterior
    hCW hMesh hCover e hSide (D.face_partition hGP hCW hMesh hConn)
  rwa [hp, hq] at hCert

def meshRootPaths [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (root : Fin n) : RootPaths P R root :=
  RootPaths.ofSimplePolygon model.boundary (orderedBoundary hn) (orderedBoundary_next model hn)
    model.left model.compact model.exterior hGP root

def reportFromPolygonMesh [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R) :
    Counted (Reports P R) :=
  let trees := meshRootPaths model hn hGP
  let hNo := boundary_noncrossing_of_polygon model.boundary model.left hGP model.compact hX model.exterior
    (orderedBoundary hn) (orderedBoundary_next model hn) trees
  let reported := reportFromBoundaryTriangles (Equiv.refl _) (by omega) trees hGP hNo T (orderedPrevious n)
    (mesh_boundary_entries model hn T hGP hCW hCover)
    (mesh_boundary_entry_certified model hn T hGP hX hCW hMesh hCover)
  ⟨reported.out, reported.steps + 12 * n + 4⟩

theorem reportFromPolygonMesh_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (hFaces : faces ≤ n) :
    let result := reportFromPolygonMesh model hn T hGP hX hCW hMesh hCover
    result.out.Complete ∧ result.out.edges.length = (visibleEdges P R).card ∧
      result.steps ≤ 7000 * ((n ^ 2 + (visibleEdges P R).card) * (n.log2 + 2)) + 12 * n + 4 := by
  let trees := meshRootPaths model hn hGP
  let hNo := boundary_noncrossing_of_polygon model.boundary model.left hGP model.compact hX model.exterior
    (orderedBoundary hn) (orderedBoundary_next model hn) trees
  let hE := mesh_boundary_entries model hn T hGP hCW hCover
  let hG := mesh_boundary_entry_certified model hn T hGP hX hCW hMesh hCover
  obtain ⟨hComplete, hLength, _⟩ := reportFromBoundaryTriangles_verified (Equiv.refl _) (by omega)
    trees hGP hNo hX T (orderedPrevious n) hE hG
  have hSteps := reportFromBoundaryTriangles_rate (Equiv.refl _) (by omega)
    trees hGP hNo hX T (orderedPrevious n) hFaces hE hG
  refine ⟨hComplete, hLength, ?_⟩
  change (reportFromBoundaryTriangles (Equiv.refl _) (by omega) trees hGP hNo T (orderedPrevious n) hE hG).steps +
    12 * n + 4 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_right hSteps _) _

def buildPolygonMeshShortestPathTree [NeZero n] (T : RawTriangles n faces) (root : Fin n) :
    Counted (Option (IndexedTree n)) :=
  let starts := prepareBoundaryTreeEntries T (orderedPrevious n)
  let start := starts.out.get root
  let run := buildBoundaryIndexedTree P T start.face root start.neighbor
  ⟨run.out, starts.steps + run.steps + 12 * n + 8⟩

theorem buildPolygonMeshShortestPathTree_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (root : Fin n) :
    let result := buildPolygonMeshShortestPathTree (P := P) T root
    let trees := meshRootPaths model hn hGP
    ∃ tree, result.out = some tree ∧ tree.parent.get = rootParents trees root ∧
      (∀ v, tree.distance.get v = walkDistance P root ((trees root).paths v)) ∧
      result.steps ≤ indexedTreeSteps n faces + 24 * n + 108 * faces + 28 := by
  let starts := prepareBoundaryTreeEntries T (orderedPrevious n)
  let start := starts.out.get root
  let trees := meshRootPaths model hn hGP
  let hExists := mesh_boundary_entries model hn T hGP hCW hCover
  let hGeo := mesh_boundary_entry_certified model hn T hGP hX hCW hMesh hCover
  have hStart := prepareBoundaryTreeEntries_certified T (orderedPrevious n) hExists hGeo root
  obtain ⟨plan, visited, hVisit, hNo, hFrame, hFresh, hDistinct, hCovers⟩ := hStart.traversal
  obtain ⟨tree, hOut, hParent, hDist, hWork⟩ := buildBoundaryIndexedTree_verified trees hGP
    hStart.distinct hStart.visible hVisit hNo hFrame hFresh hDistinct hCovers
  have hSetup := (prepareBoundaryTreeEntries_verified T (orderedPrevious n) hExists).2
  refine ⟨tree, hOut, hParent, hDist, ?_⟩
  change starts.steps + (buildBoundaryIndexedTree P T start.face root start.neighbor).steps + 12 * n + 8 ≤ _
  change (buildBoundaryIndexedTree P T start.face root start.neighbor).steps ≤ indexedTreeSteps n faces at hWork
  change starts.steps ≤ _ at hSetup
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
