import ConvexLean.PolygonMonotoneBoundaryIndex
import ConvexLean.PolygonMeshIndexedReporter

/-! Boundary-ranked loops use their actual predecessor array. The computed
entries already satisfy the shortest-path tree input certificate. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open Cost (Counted)
open ParentJournal FunnelTraversal
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def prepareLoopMesh [NeZero n] (P : Input n) (pieces : List (Piece n)) : Counted (IndexedMesh n) :=
  let mesh := prepareIndexedMesh P pieces (orderedPrevious n)
  ⟨mesh.out,mesh.steps+12*n+4⟩

theorem prepareLoopMesh_verified [NeZero n] {pieces : List (Piece n)}
    (model : LoopRegion P R) (hn : 3 ≤ n) (hPart : PiecePartition P pieces R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    let result := prepareLoopMesh P pieces
    let mesh := result.out
    mesh.faces = (pieces.map Piece.mass).sum ∧ mesh.triangles.Conforming P ∧
      (⋃ i, mesh.triangles.faceRegion P i) = R ∧ (∀ i, mesh.triangles.faceTurn P i < 0) ∧
      (∀ root, IndexedTreeEntry.Certified P R mesh.triangles root (mesh.entries.get root)) ∧
      result.steps ≤ 320*(pieces.map Piece.mass).sum+24*n+36 := by
  let mesh := prepareIndexedMesh P pieces (orderedPrevious n)
  obtain ⟨hCount,hMesh,hCover,hCW,hEntry,hWork⟩ := prepareIndexedMesh_verified hPart hGP hX
    model.sides model.left model.boundary (orderedPrevious n) (orderedPrevious_get model hn)
  refine ⟨hCount,hMesh,hCover,hCW,?_,?_⟩
  · intro root
    obtain ⟨e,he,hFirst,hSecond⟩ := hEntry root
    change mesh.out.entries.get root = _ at he
    change IndexedTreeEntry.Certified P R mesh.out.triangles root (mesh.out.entries.get root)
    rw [he]
    exact mesh_boundary_entry_certified model hn _ hGP hX hCW hMesh hCover root e hFirst hSecond
  · change mesh.steps+12*n+4 ≤ _
    change mesh.steps ≤ _ at hWork
    omega

theorem prepareLoopMesh_linear_rate [NeZero n] {pieces : List (Piece n)}
    (model : LoopRegion P R) (hn : 3 ≤ n) (hPart : PiecePartition P pieces R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hMass : (pieces.map Piece.mass).sum ≤ n) :
    (prepareLoopMesh P pieces).steps ≤ 344*n+36 := by
  obtain ⟨_,_,_,_,_,hWork⟩ := prepareLoopMesh_verified model hn hPart hGP hX
  omega

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
