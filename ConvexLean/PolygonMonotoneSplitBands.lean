import ConvexLean.PolygonMonotoneHelperEvent
import ConvexLean.PolygonMonotoneBandContinuation

/-! At a split, the old band is replaced by the two bands adjacent to the new sides. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

private theorem event_subband_after (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) {lo hi sample : ℝ}
    (hLo : lo < (P.pt v).1) (hSample : sample ∈ Set.Ioo (P.pt v).1 hi)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi)
    {a b c d : Point} (hBand : helperBand lo (P.pt v).1 a b c d ⊆ R)
    {e f : Fin n} (he : spansColumn P B.next sample e) (hf : spansColumn P B.next sample f)
    (hLow : height a b (P.pt v).1 ≤ lowerHeight P B.next e (P.pt v).1)
    (hHigh : lowerHeight P B.next f (P.pt v).1 ≤ height c d (P.pt v).1)
    (hOrder : lowerHeight P B.next e (P.pt v).1 < lowerHeight P B.next f (P.pt v).1)
    (hNoInside : ¬ (lowerHeight P B.next e (P.pt v).1 < (P.pt v).2 ∧
      (P.pt v).2 < lowerHeight P B.next f (P.pt v).1))
    (hContacts : ∀ u, spansColumn P B.next sample u →
      (lowerHeight P B.next u (P.pt v).1 = lowerHeight P B.next e (P.pt v).1 →
        lowerHeight P B.next u sample ≤ lowerHeight P B.next e sample) ∧
      (lowerHeight P B.next u (P.pt v).1 = lowerHeight P B.next f (P.pt v).1 →
        lowerHeight P B.next f sample ≤ lowerHeight P B.next u sample)) :
    lowerHeight P B.next e sample < lowerHeight P B.next f sample ∧
      ∀ u, spansColumn P B.next sample u →
        ¬ (lowerHeight P B.next e sample < lowerHeight P B.next u sample ∧
          lowerHeight P B.next u sample < lowerHeight P B.next f sample) := by
  let x := (P.pt v).1
  let h (e : Fin n) := lowerHeight P B.next e x
  have hGap (i : Fin n) : ¬ (P.pt i).1 ∈ Set.Ioo x sample := fun hi => hNo i ⟨hi.1,hi.2.trans hSample.2⟩
  have hKeep (i : Fin n) (hi : spansColumn P B.next sample i) (t : ℝ) (ht : t ∈ Set.Ioc x sample) :
      spansColumn P B.next t i := ⟨(active_after_vertex_bounds P B.next v hGap hi).trans_lt ht.1, ht.2.trans_lt hi.2⟩
  refine ⟨side_order_after_endpoint B hGP hX hSample.1.le (hKeep e he) (hKeep f hf) hOrder, ?_⟩
  intro u hu hBetween
  have hAtLow : h e < h u := by
    rcases lt_trichotomy (h u) (h e) with hLess | hSame | hMore
    · exact (hBetween.1.not_gt (side_order_after_endpoint B hGP hX hSample.1.le (hKeep u hu) (hKeep e he) hLess)).elim
    · exact (hBetween.1.not_ge ((hContacts u hu).1 hSame)).elim
    · exact hMore
  have hAtHigh : h u < h f := by
    rcases lt_trichotomy (h u) (h f) with hLess | hSame | hMore
    · exact hLess
    · exact (hBetween.2.not_ge ((hContacts u hu).2 hSame)).elim
    · exact (hBetween.2.not_gt (side_order_after_endpoint B hGP hX hSample.1.le (hKeep f hf) (hKeep u hu) hMore)).elim
  rcases lt_or_eq_of_le (active_after_vertex_bounds P B.next v hGap hu) with hLeft | hEnd
  · exact previous_band_excludes_side B hX hLo hBand hLeft (hSample.1.trans hu.2).le
      ⟨hLow.trans_lt hAtLow,hAtHigh.trans_le hHigh⟩
  · have hVertex : h u = (P.pt v).2 := by
      rcases le_total (P.pt u).1 (P.pt (B.next u)).1 with hOrd | hOrd
      · rw [min_eq_left hOrd] at hEnd
        have heq : u = v := hX hEnd
        subst u
        exact height_left _ _
      · rw [min_eq_right hOrd] at hEnd
        have heq : B.next u = v := hX hEnd
        have hDX : (P.pt (B.next u)).1 ≠ (P.pt u).1 :=
          fun hd => S.distinctEndpoints _ (B.outgoing u) (hX hd).symm
        change height (P.pt u) (P.pt (B.next u)) (P.pt v).1 = (P.pt v).2
        rw [← heq,height_right hDX]
    exact hNoInside ⟨hAtLow.trans_eq hVertex,hVertex.symm.trans_lt hAtHigh⟩

private theorem split_incoming_below_outgoing {p z q : Point} (hp : z.1 < p.1) (hq : z.1 < q.1)
    (hTurn : orient p z q < 0) {x : ℝ} (hx : z.1 < x) : height p z x < height z q x := by
  have hAtQ : height p z q.1 < q.2 := by
    rw [orient_eq_height hp.ne] at hTurn
    refine sub_pos.mp ?_
    by_contra! h
    exact hTurn.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp.le) h)
  have hLine (x : ℝ) : height p z x = z.2 + slope p z * (x-z.1) := by
    have he := height_right hp.ne
    unfold height at he ⊢
    linear_combination he
  have hY : q.2 = z.2+slope z q*(q.1-z.1) := (height_right hq.ne').symm
  rw [hLine,hY] at hAtQ
  have hSlope : slope p z < slope z q := by
    by_contra! h
    linarith only [hAtQ, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hq.le)]
  rw [hLine,height]
  linarith only [mul_lt_mul_of_pos_right hSlope (sub_pos.mpr hx)]

theorem split_vertex_subdivides_band (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) (hSplit : monotoneVertexKind P B.next v = .split) {lo hi : ℝ}
    (hLo : lo < (P.pt v).1) (hHi : (P.pt v).1 < hi) (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi)
    {e f : Fin n} (he : spansColumn P B.next (P.pt v).1 e) (hf : spansColumn P B.next (P.pt v).1 f)
    (hForward : (P.pt e).1 < (P.pt (B.next e)).1)
    (hLow : lowerHeight P B.next e (P.pt v).1 < (P.pt v).2)
    (hHigh : (P.pt v).2 < lowerHeight P B.next f (P.pt v).1)
    (hPrev : helperBand lo (P.pt v).1 (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R) :
    helperBand (P.pt v).1 hi (P.pt e) (P.pt (B.next e)) (P.pt (B.next.symm v)) (P.pt v) ⊆ R ∧
    helperBand (P.pt v).1 hi (P.pt v) (P.pt (B.next v)) (P.pt f) (P.pt (B.next f)) ⊆ R := by
  let p := B.next.symm v
  let x := (P.pt v).1
  let y := (P.pt v).2
  let sample := (x+hi)/2
  let h (u : Fin n) := lowerHeight P B.next u x
  have hpNext : B.next p = v := B.next.apply_symm_apply v
  have hSample : sample ∈ Set.Ioo x hi := ⟨by dsimp [sample,x]; linarith, by dsimp [sample,x]; linarith⟩
  have hFlags := monotoneVertexKind_signature B hGP hX v
  simp only [hSplit] at hFlags
  obtain ⟨hp,hq,hTurn⟩ : x < (P.pt p).1 ∧ x < (P.pt (B.next v)).1 ∧
    orient (P.pt p) (P.pt v) (P.pt (B.next v)) < 0 := hFlags
  have hpHeight : h p = y := by
    change height (P.pt p) (P.pt (B.next p)) x = y
    rw [hpNext,height_right hp.ne]
  have hvHeight : h v = y := height_left _ _
  have he' := spans_after_event P B.next v hNo hSample he.1.le he.2
  have hf' := spans_after_event P B.next v hNo hSample hf.1.le hf.2
  have hp' : spansColumn P B.next sample p := by
    apply spans_after_event P B.next v hNo hSample
    · rw [hpNext]
      exact min_le_right _ _
    · exact hp.trans_le (le_max_left _ _)
  have hv' : spansColumn P B.next sample v := spans_after_event P B.next v hNo hSample
    (min_le_left _ _) (hq.trans_le (le_max_right _ _))
  have hPair : lowerHeight P B.next p sample < lowerHeight P B.next v sample := by
    change height (P.pt p) (P.pt (B.next p)) sample < _
    rw [hpNext]
    exact split_incoming_below_outgoing hp hq hTurn hSample.1
  have hIncidentOnly (u : Fin n) (hu : h u = y) : u = p ∨ u = v := by
    rcases side_height_eq_vertex_only_at_endpoint B hGP hX hu with he | he
    · exact Or.inr he.symm
    · exact Or.inl (B.next.injective (he.symm.trans hpNext.symm))
  have hLeftStep := event_subband_after B hGP hX v hLo hSample hNo hPrev he' hp' (le_refl _)
    (by change h p ≤ h f; rw [hpHeight]; exact hHigh.le)
    (by change h e < h p; rw [hpHeight]; exact hLow)
    (by change ¬ (h e < y ∧ y < h p); rw [hpHeight]; simp)
  have hRightStep := event_subband_after B hGP hX v hLo hSample hNo hPrev hv' hf'
    (by change h e ≤ h v; rw [hvHeight]; exact hLow.le) (le_refl _)
    (by change h v < h f; rw [hvHeight]; exact hHigh)
    (by change ¬ (h v < y ∧ y < h f); rw [hvHeight]; simp)
  obtain ⟨hLeftOrder,hLeftNeighbors⟩ := hLeftStep (by
    intro u hu
    constructor
    · intro hEq
      have hEU := endpoint_height_owner_of_open B hGP hX v hNo hSample he hu hEq.symm
      subst u
      exact le_rfl
    · intro hEq
      rcases hIncidentOnly u (hEq.trans hpHeight) with rfl | rfl
      · exact le_rfl
      · exact hPair.le)
  obtain ⟨hRightOrder,hRightNeighbors⟩ := hRightStep (by
    intro u hu
    constructor
    · intro hEq
      rcases hIncidentOnly u (hEq.trans hvHeight) with rfl | rfl
      · exact hPair.le
      · exact le_rfl
    · intro hEq
      have hFU := endpoint_height_owner_of_open B hGP hX v hNo hSample hf hu hEq.symm
      subst u
      exact le_rfl)
  have hLeftBand := helperBand_of_consecutive_sides B hLeft hX hSample hNo hForward he' hp' hLeftOrder hLeftNeighbors
  change helperBand x hi (P.pt e) (P.pt (B.next e)) (P.pt p) (P.pt (B.next p)) ⊆ R at hLeftBand
  rw [hpNext] at hLeftBand
  exact ⟨hLeftBand, helperBand_of_consecutive_sides B hLeft hX hSample hNo hq hv' hf' hRightOrder hRightNeighbors⟩

end
end ConvexLean.PolygonVisibility.MonotoneStatus
