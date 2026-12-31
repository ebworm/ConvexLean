import ConvexLean.PolygonCoordinateVisibility

/-! In a convex polygon every boundary-vertex subset is a clique. The
exact visibility count therefore has linear binary length. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

variable {n : ℕ} [NeZero n]

theorem countCoordinateVisibilityCliques_convex_exact (P : Input n) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P)
    (hConvex : Convex ℝ (coordinatePolygonRegion P hn)) :
    (countCoordinateVisibilityCliques P hn hGP hSimple).out = 2^n := by
  let R := coordinatePolygonRegion P hn
  obtain ⟨_,_,⟨model⟩⟩ := simpleCoordinateBoundary_loopRegion hn hGP hSimple
  have hPoints (i : Fin n) : P.pt i ∈ R := by
    have hFront : P.pt i ∈ frontier R := by
      rw [coordinatePolygonRegion_frontier hn hGP hSimple]
      exact ⟨i,left_mem_segment ℝ _ _⟩
    change P.pt i ∈ coordinatePolygonRegion P hn
    rw [← model.sides.closed.closure_eq]
    exact frontier_subset_closure hFront
  obtain ⟨⟨cliques,hCl,hy⟩,_⟩ := countCoordinateVisibilityCliques_verified P hn hGP hSimple
  have hFull : cliques = (Finset.univ : Finset (Fin n)).powerset := by
    ext s
    rw [hCl,Finset.mem_powerset]
    exact ⟨fun _ => Finset.subset_univ s,fun _ a _ b _ => hConvex.segment_subset (hPoints a) (hPoints b)⟩
  rw [hy,hFull,Finset.card_powerset,Finset.card_univ,Fintype.card_fin]

theorem countCoordinateVisibilityCliques_convex_bits (P : Input n) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P)
    (hConvex : Convex ℝ (coordinatePolygonRegion P hn)) :
    let value := (countCoordinateVisibilityCliques P hn hGP hSimple).out
    0 < value ∧ value.log2 + 1 = n + 1 := by
  dsimp only
  rw [countCoordinateVisibilityCliques_convex_exact P hn hGP hSimple hConvex,Nat.log2_two_pow]
  exact ⟨Nat.two_pow_pos n,rfl⟩

end ConvexLean.PolygonVisibility.ParentJournal
