import ConvexLean.PolygonMonotoneEndpointSigns

/-! The first band begins between the two sides at the leftmost vertex.
At a finish, its two boundary paths reach the same vertex. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem leftmost_start_band (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) (hMin : ∀ u ≠ v, (P.pt v).1 < (P.pt u).1)
    (hNotSplit : monotoneVertexKind P B.next v ≠ .split)
    {hi : ℝ} (hHi : (P.pt v).1 < hi) (hNo : ∀ u, ¬ (P.pt u).1 ∈ Set.Ioo (P.pt v).1 hi) :
    helperBand (P.pt v).1 hi (P.pt v) (P.pt (B.next v)) (P.pt (B.next.symm v)) (P.pt v) ⊆ R := by
  have hp := hMin (B.next.symm v) (S.distinctEndpoints _ (B.incoming v))
  have hq := hMin (B.next v) (S.distinctEndpoints _ (B.outgoing v)).symm
  have hTurn : 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v)) := by
    by_contra h
    apply hNotSplit
    simp [monotoneVertexKind,hp,hq,h]
  let mid := ((P.pt v).1+hi)/2
  have hm : mid ∈ Set.Ioo (P.pt v).1 hi := ⟨by dsimp [mid]; linarith,by dsimp [mid]; linarith⟩
  have hBeyond (u : Fin n) (hu : (P.pt v).1 < (P.pt u).1) : hi ≤ (P.pt u).1 :=
    le_of_not_gt fun h => hNo u ⟨hu,h⟩
  have he : spansColumn P B.next mid v := by
    rw [spansColumn,min_eq_left hq.le,max_eq_right hq.le]
    exact ⟨hm.1,hm.2.trans_le (hBeyond _ hq)⟩
  have hpSpans : min (P.pt (B.next.symm v)).1 (P.pt v).1 < mid ∧
      mid < max (P.pt (B.next.symm v)).1 (P.pt v).1 := by
    rw [min_eq_right hp.le,max_eq_left hp.le]
    exact ⟨hm.1,hm.2.trans_le (hBeyond _ hp)⟩
  have hf : spansColumn P B.next mid (B.next.symm v) := by
    simpa only [spansColumn,Equiv.apply_symm_apply] using hpSpans
  have hOrder : lowerHeight P B.next v mid < lowerHeight P B.next (B.next.symm v) mid := by
    simpa only [lowerHeight,Equiv.apply_symm_apply] using start_outgoing_below_incoming hp hq hTurn hm.1
  have hAdjacent (u : Fin n) (hu : spansColumn P B.next mid u) : u = v ∨ u = B.next.symm v := by
    have hSmall (i : Fin n) (h : (P.pt i).1 < mid) : i = v := by
      by_contra hNe
      exact h.not_ge (hm.2.le.trans (hBeyond _ (hMin _ hNe)))
    rcases (min_lt_iff.mp hu.1).elim (fun h => Or.inl (hSmall _ h)) (fun h => Or.inr (hSmall _ h)) with h | h
    · exact Or.inl h
    · exact Or.inr (B.next.injective (h.trans (B.next.apply_symm_apply v).symm))
  have hLocal := helperBand_of_consecutive_sides B hLeft hX hm hNo hq he hf hOrder (by
    intro u hu hBetween
    rcases hAdjacent u hu with rfl | rfl
    · exact (lt_irrefl _) hBetween.1
    · exact (lt_irrefl _) hBetween.2)
  simpa only [Equiv.apply_symm_apply] using hLocal

private theorem edge_height_at_vertex (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {v u : Fin n}
    (h : lowerHeight P B.next u (P.pt v).1 = (P.pt v).2) : v = u ∨ v = B.next u := by
  have hNe := S.distinctEndpoints _ (B.outgoing u)
  apply vertex_or_endpoint hGP hNe
  simp only [orient_eq_height (fun h => hNe (hX h.symm)),← h,lowerHeight,sub_self,mul_zero]

theorem lower_finish_matches_upper (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) (hFinish : monotoneVertexKind P B.next v = .finish) {lo : ℝ} (hLo : lo < (P.pt v).1)
    {f : Fin n} (hF : (P.pt (B.next f)).1 < (P.pt v).1)
    (hOrder : (P.pt v).2 ≤ lowerHeight P B.next f (P.pt v).1)
    (hBand : helperBand lo (P.pt v).1 (P.pt (B.next.symm v)) (P.pt v) (P.pt f) (P.pt (B.next f)) ⊆ R) :
    f = v := by
  have hHigh := lower_finish_has_no_gap_above B hGP hX v hFinish hLo hBand
  have hEq : lowerHeight P B.next f (P.pt v).1 = (P.pt v).2 := le_antisymm hHigh hOrder
  exact ((edge_height_at_vertex B hGP hX hEq).resolve_right fun h => hF.ne (congrArg (fun i => (P.pt i).1) h).symm).symm

theorem upper_finish_matches_lower (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) (hFinish : monotoneVertexKind P B.next v = .finish) {lo : ℝ} (hLo : lo < (P.pt v).1)
    {e : Fin n} (hE : (P.pt e).1 < (P.pt v).1)
    (hOrder : lowerHeight P B.next e (P.pt v).1 ≤ (P.pt v).2)
    (hBand : helperBand lo (P.pt v).1 (P.pt e) (P.pt (B.next e)) (P.pt v) (P.pt (B.next v)) ⊆ R) :
    B.next e = v := by
  have hLow := upper_finish_has_no_gap_below B hGP hX v hFinish hLo hBand
  have hEq : lowerHeight P B.next e (P.pt v).1 = (P.pt v).2 := le_antisymm hOrder hLow
  exact ((edge_height_at_vertex B hGP hX hEq).resolve_left fun h => hE.ne (congrArg (fun i => (P.pt i).1) h).symm).symm

end

end ConvexLean.PolygonVisibility.MonotoneStatus
