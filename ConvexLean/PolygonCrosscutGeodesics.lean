import ConvexLean.PolygonCrosscutGeometry
import ConvexLean.PolygonTravel
import ConvexLean.VisibilityTreeParents

/-! Geometric shortest-path trees have nonalternating edges in boundary order. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem vertexWalk_sees_of_infix {s t a b : Fin n} {path : List (Fin n)}
    (hWalk : VertexWalk P R s t path) (hEdge : [a,b] <:+: s :: path) :
    Sees R (P.pt a) (P.pt b) := by
  induction hWalk with
  | nil =>
    have hLen := hEdge.length_le
    simp at hLen
  | @cons u v w tail hFirst _ ih =>
    rcases List.infix_cons_iff.mp hEdge with hHead | hRest
    · obtain ⟨ha,hTail⟩ := List.cons_prefix_cons.mp hHead
      obtain ⟨hb,_⟩ := List.cons_prefix_cons.mp hTail
      rwa [ha,hb]
    · exact ih hRest

theorem RootPaths.treeEdge_visible {root : Fin n} (F : RootPaths P R root) {a b : Fin n}
    (hEdge : F.TreeEdge a b) : Sees R (P.pt a) (P.pt b) := by
  obtain ⟨t,h | h⟩ := hEdge
  · exact vertexWalk_sees_of_infix (F.feasible t) h
  · rw [Sees,segment_symm]
    exact vertexWalk_sees_of_infix (F.feasible t) h

theorem boundary_noncrossing_of_polygon {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P) (hCompact : IsCompact R)
    (hX : Function.Injective fun p => (P.pt p).1) (hExterior : IsPreconnected Rᶜ)
    (C : BoundaryOrder n) (hNext : ∀ p, C.next p = B.next p)
    (trees : ∀ r : Fin n, RootPaths P R r) : BoundaryNoncrossing C trees := by
  intro root a b c d hAB hCD hAlt
  let order := C.fromRoot root
  let i := order.symm a
  let j := order.symm b
  let k := order.symm c
  let l := order.symm d
  have hA : order i = a := order.apply_symm_apply a
  have hB : order j = b := order.apply_symm_apply b
  have hC : order k = c := order.apply_symm_apply c
  have hD : order l = d := order.apply_symm_apply d
  have hVisAB : Sees R (P.pt (order i)) (P.pt (order j)) := by
    rw [hA,hB]
    exact (trees root).treeEdge_visible hAB
  have hVisCD : Sees R (P.pt (order k)) (P.pt (order l)) := by
    rw [hC,hD]
    exact (trees root).treeEdge_visible hCD
  have hRank : i < k ∧ k < j ∧ (l < i ∨ j < l) := by
    rcases hAlt with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · exact ⟨h₁,h₂,Or.inr h₃⟩
    · exact ⟨h₂,h₃,Or.inl h₁⟩
  have hCross := PolygonWinding.alternating_visible_chords_cross B hLeft hGP hX hExterior
    (S.farLeft_of_compact hCompact) C hNext root hRank.1 hRank.2.1 hRank.2.2 hVisAB hVisCD
  change VisibilityTest.Crosses (P.pt (order i)) (P.pt (order j)) (P.pt (order k)) (P.pt (order l)) at hCross
  rw [hA,hB,hC,hD] at hCross
  exact (trees root).geometrically_noncrossing_of_compact S hLeft hCompact hGP hAB hCD hCross

end ConvexLean.PolygonVisibility.ParentJournal
