import ConvexLean.PolygonFunnelParentOnlyMesh
import ConvexLean.PolygonFunnelTautSelector
import ConvexLean.PolygonFunnelBoundaryCycleReporter

/-! One measured indexed tree initializes the output-sensitive sweep
around a conforming polygon mesh. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal FunnelSequence

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

private theorem mesh_get_of_some {α : Type*} {value : Option α} (hSome : value.isSome) {a : α}
    (hValue : value = some a) : value.get hSome = a := by
  subst value
  rfl

private def measuredMeshSeed [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R) :
    Counted (Vector (Option (Fin n)) n) := by
  let pick := selectTautFrameParent P model.boundary.next
  let seed := buildPolygonMeshParentRow (P := P) pick T (0 : Fin n)
  have hSome : seed.out.isSome := by
    obtain ⟨parents,hOut,_,_⟩ := buildPolygonMeshParentRow_verified model hn T hGP hX hCW hMesh hCover 0 pick
      (selectTautFrameParent_verified model)
    change seed.out = some parents at hOut
    simp [hOut]
  exact ⟨seed.out.get hSome,seed.steps⟩

private theorem measuredMeshSeed_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R) :
    let seed := measuredMeshSeed model hn T hGP hX hCW hMesh hCover
    seed.out.get = rootParents (meshRootPaths model hn hGP) 0 ∧
      seed.steps ≤ indexedTreeSteps n faces+24*n+308*faces+28 := by
  obtain ⟨parents,hOut,hParents,hWork⟩ := buildPolygonMeshParentRow_verified model hn T hGP hX hCW hMesh hCover 0
    (selectTautFrameParent P model.boundary.next) (selectTautFrameParent_verified model)
  have hSeed : (measuredMeshSeed model hn T hGP hX hCW hMesh hCover).out = parents := mesh_get_of_some _ hOut
  exact ⟨hSeed.symm ▸ hParents,hWork⟩

def reportSparseFromPolygonMesh [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R) :
    Counted (FanPrepare.Reports P R) :=
  let trees := meshRootPaths model hn hGP
  let seed := measuredMeshSeed model hn T hGP hX hCW hMesh hCover
  let sweep := reportMovingWholeVisibility trees model.left model.boundary model.compact model.exterior hGP hX
    (orderedBoundary hn) (orderedBoundary_next model hn) 0 seed.out
    (measuredMeshSeed_verified model hn T hGP hX hCW hMesh hCover).1
  ⟨sweep.out,seed.steps+sweep.steps+8⟩

theorem reportSparseFromPolygonMesh_verified [NeZero n] (model : LoopRegion P R) (hn : 3 ≤ n)
    (T : RawTriangles n faces) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (hFaces : faces ≤ n) :
    let result := reportSparseFromPolygonMesh model hn T hGP hX hCW hMesh hCover
    let m := (visibleEdges P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧ result.steps ≤ 18000*(m*(n.log2+2)) := by
  let seed := measuredMeshSeed model hn T hGP hX hCW hMesh hCover
  let trees := meshRootPaths model hn hGP
  let m := (visibleEdges P R).card
  let L := n.log2+2
  let sweep := reportMovingWholeVisibility trees model.left model.boundary model.compact model.exterior hGP hX
    (orderedBoundary hn) (orderedBoundary_next model hn) 0 seed.out
    (measuredMeshSeed_verified model hn T hGP hX hCW hMesh hCover).1
  obtain ⟨hParent,hSeed⟩ := measuredMeshSeed_verified model hn T hGP hX hCW hMesh hCover
  obtain ⟨hComplete,hLength,hWork⟩ := reportMovingWholeVisibility_verified trees model.left model.boundary model.compact
    model.exterior hGP hX (orderedBoundary hn) (orderedBoundary_next model hn) 0 seed.out hParent
  have hN : n ≤ m := by
    have hBoundary := model.boundary.report_edges (model.boundary.fanModel hGP hX model.compact model.exterior model.left)
      sweep.out hComplete
    change sweep.out.edges.length = m at hLength
    rwa [hLength] at hBoundary
  have hM : 1 ≤ m := (by omega : 1 ≤ n).trans hN
  have hMass : m ≤ m*L := Nat.le_mul_of_pos_right m (by unfold L; omega)
  have hTree : indexedTreeSteps n faces ≤ 6000*(m*L) :=
    (indexedTreeSteps_linear_log (by omega) hFaces).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN))
  change seed.steps ≤ indexedTreeSteps n faces+24*n+308*faces+28 at hSeed
  change sweep.steps ≤ 11000*(m*L) at hWork
  refine ⟨hComplete,hLength,?_⟩
  change seed.steps+sweep.steps+8 ≤ 18000*(m*L)
  omega

end
end ConvexLean.PolygonVisibility.ParentJournal
