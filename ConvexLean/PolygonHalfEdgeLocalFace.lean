import ConvexLean.PolygonHalfEdgeConformingSuccessor

namespace ConvexLean.PolygonVisibility.HalfEdge

noncomputable section

variable {n m size : Nat} {P : Input n} {Q : Input size} {R : Set Point}

/-- A face can use a proper subset of the global vertices. Its local
    boundary certificate is transferred along the original labels. -/
theorem faceNext_of_local_polygon_sector (S : PolygonSides Q R) (hLeft : S.LeftNeighborhood)
    (labels : Fin size ↪ Fin n) (coords : ∀ i, Q.pt i = P.pt (labels i))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (edges : Edges n m) (hNo : edges.toList.Nodup) (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    {incoming outgoing : Dart m} {a p b : Fin size}
    (hIncoming : endpoints edges incoming = (labels a,labels p))
    (hOutgoing : endpoints edges outgoing = (labels p,labels b))
    (hPrev : (a,p) ∈ S.sides) (hNext : (p,b) ∈ S.sides) (hNe : a ≠ b)
    (hEnds : ∀ e ∈ S.sides, (e.1 = p ∨ e.2 = p) → e = (a,p) ∨ e = (p,b))
    (hNoEntry : ∀ d, Disjoint (openSegment ℝ (P.pt (source edges d)) (P.pt (destination edges d))) (interior R)) :
    (faceNext P edges).out.get incoming = outgoing := by
  have hA : source edges incoming = labels a := congrArg Prod.fst hIncoming
  have hp : destination edges incoming = labels p := congrArg Prod.snd hIncoming
  have hp' : source edges outgoing = labels p := congrArg Prod.fst hOutgoing
  have hB : destination edges outgoing = labels b := congrArg Prod.snd hOutgoing
  have hNe' : source edges incoming ≠ destination edges outgoing := by
    rw [hA,hB]
    exact labels.injective.ne hNe
  have hLocal : Projection.GeneralPosition Q := by
    intro a b c hAB hAC hBC
    simp only [coords]
    exact hGP _ _ _ (labels.injective.ne hAB) (labels.injective.ne hAC) (labels.injective.ne hBC)
  apply faceNext_of_empty_strict_corner hGP hX edges hNo hRight (hp.trans hp'.symm) hNe'
  intro d hD hCorner
  rw [hA,hp,hB,← coords a,← coords p,← coords b] at hCorner
  obtain ⟨y,hy,hInterior⟩ := strictCorner_ray_enters_polygon S hLeft hLocal hPrev hNext hNe hEnds hCorner
  rw [coords p,← hp,← hD] at hy
  exact Set.disjoint_left.mp (hNoEntry d) hy hInterior

end
end ConvexLean.PolygonVisibility.HalfEdge
