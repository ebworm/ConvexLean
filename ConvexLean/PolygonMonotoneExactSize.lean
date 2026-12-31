import ConvexLean.PolygonMonotoneLoopMesh
import ConvexLean.PolygonMeshFaceCount

/-! An exact certified decomposition automatically has the right number of
faces. The preprocessing bound needs no independent piece-size hypothesis. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open ParentJournal FunnelTraversal
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem prepareLoopMesh_exact_size [NeZero n] {pieces : List (Piece n)}
    (model : LoopRegion P R) (hn : 3 ≤ n) (hPart : PiecePartition P pieces R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1) :
    let result := prepareLoopMesh P pieces
    result.out.faces = n-2 ∧ result.steps ≤ 344*n+36 := by
  obtain ⟨hCount,hMesh,hCover,hCW,_,_⟩ := prepareLoopMesh_verified model hn hPart hGP hX
  have hFaces := (prepareLoopMesh P pieces).out.triangles.faces_eq_polygon_size
    model hn hGP hX hCW hMesh hCover
  refine ⟨hFaces,prepareLoopMesh_linear_rate model hn hPart hGP hX ?_⟩
  omega

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
