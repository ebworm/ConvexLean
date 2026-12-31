import ConvexLean.PolygonMonotonePieces
import ConvexLean.PolygonTriangulationBoundaryIncidence
import ConvexLean.PolygonTriangulationMesh
import ConvexLean.PolygonFunnelBoundaryEntries

/-! The monotone piece assembly produces the physical face array and the
incoming face for every outer boundary vertex in the same linear budget. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open Cost (Counted)
open ParentJournal FunnelTraversal
noncomputable section

variable {n : ℕ} {P : Input n}

structure IndexedMesh (n : ℕ) where
  faces : ℕ
  triangles : RawTriangles n faces
  entries : Vector (IndexedTreeEntry n faces) n

def prepareIndexedMesh (P : Input n) (pieces : List (Piece n))
    (previous : Vector (Fin n) n) : Counted (IndexedMesh n) :=
  let mesh := triangulatePieces P pieces
  let raw := rawTrianglesOf mesh.out
  let index := prepareBoundaryTreeEntries raw previous
  ⟨⟨mesh.out.length,raw,index.out⟩,mesh.steps+16*mesh.out.length+index.steps+8⟩

private theorem piecePartition_length_le_mass {pieces : List (Piece n)} {R : Set Point}
    (h : PiecePartition P pieces R) : pieces.length ≤ (pieces.map Piece.mass).sum := by
  induction h with
  | nil => simp
  | @cons p ps A B hp _ _ ih =>
    have hLength := hp.length
    have hSize : p.boundary.length = p.mass+2 := by
      simp [Piece.boundary,Piece.mass,counterclockwiseLoop]
      omega
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem prepareIndexedMesh_verified {pieces : List (Piece n)} {R : Set Point}
    (hPart : PiecePartition P pieces R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (previous : Vector (Fin n) n) (hPrevious : ∀ root, previous.get root = B.next.symm root) :
    let result := prepareIndexedMesh P pieces previous
    let mesh := result.out
    mesh.faces = (pieces.map Piece.mass).sum ∧ mesh.triangles.Conforming P ∧
      (⋃ i, mesh.triangles.faceRegion P i) = R ∧ (∀ i, mesh.triangles.faceTurn P i < 0) ∧
      (∀ root, ∃ e, mesh.entries.get root = ⟨previous.get root,some e⟩ ∧
        (mesh.triangles.occurrence e).first = root ∧
        (mesh.triangles.occurrence e).second = previous.get root) ∧
      result.steps ≤ 320*(pieces.map Piece.mass).sum+12*n+32 := by
  let mesh := triangulatePieces P pieces
  let raw := rawTrianglesOf mesh.out
  let index := prepareBoundaryTreeEntries raw previous
  have hMesh : BoundaryMesh P R mesh.out := triangulatePieces_verified hPart hGP hX
  obtain ⟨hCount,hSteps⟩ := triangulatePieces_count_and_steps P pieces
  have hCover := hMesh.raw_cover
  have hCW := hMesh.raw_clockwise
  have hExists (root : Fin n) : ∃ e, (raw.occurrence e).first = root ∧
      (raw.occurrence e).second = previous.get root := by
    rw [hPrevious]
    exact raw.boundary_side_reversed_occurs S hLeft hGP hCover hCW (B.incoming root)
  obtain ⟨hIndex,hIndexSteps⟩ := prepareBoundaryTreeEntries_verified raw previous hExists
  refine ⟨hCount,hMesh.raw_conforming,hCover,hCW,hIndex,?_⟩
  have hLen := piecePartition_length_le_mass hPart
  change mesh.steps ≤ _ at hSteps
  change mesh.out.length = _ at hCount
  change index.steps ≤ 108*mesh.out.length+12*n+20 at hIndexSteps
  change mesh.steps+16*mesh.out.length+index.steps+8 ≤ _
  omega

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
