import ConvexLean.PolygonMonotoneSplitBands
import ConvexLean.PolygonMonotoneEndpointSigns

/-! At a merge the two adjacent old bands join above the surviving lower side. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem start_vertex_opens_band (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) (hStart : monotoneVertexKind P B.next v = .start) {hi : ℝ}
    (hHi : (P.pt v).1 < hi) (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi) :
    helperBand (P.pt v).1 hi (P.pt v) (P.pt (B.next v)) (P.pt (B.next.symm v)) (P.pt v) ⊆ R := by
  let p := B.next.symm v
  let x := (P.pt v).1
  let y := (P.pt v).2
  let sample := (x+hi)/2
  let h (u : Fin n) := lowerHeight P B.next u x
  have hpNext : B.next p = v := B.next.apply_symm_apply v
  have hSample : sample ∈ Set.Ioo x hi := ⟨by dsimp [sample,x]; linarith, by dsimp [sample,x]; linarith⟩
  have hGap (i : Fin n) : ¬ (P.pt i).1 ∈ Set.Ioo x sample := fun hi => hNo i ⟨hi.1,hi.2.trans hSample.2⟩
  have hFlags := monotoneVertexKind_signature B hGP hX v
  simp only [hStart] at hFlags
  obtain ⟨hp,hq,hTurn⟩ : x < (P.pt p).1 ∧ x < (P.pt (B.next v)).1 ∧
    0 < orient (P.pt p) (P.pt v) (P.pt (B.next v)) := hFlags
  have hpHeight : h p = y := by
    change height (P.pt p) (P.pt (B.next p)) x = y
    rw [hpNext,height_right hp.ne]
  have hvHeight : h v = y := height_left _ _
  have hp' : spansColumn P B.next sample p := by
    apply spans_after_event P B.next v hNo hSample
    · rw [hpNext]
      exact min_le_right _ _
    · exact hp.trans_le (le_max_left _ _)
  have hv' : spansColumn P B.next sample v := spans_after_event P B.next v hNo hSample
    (min_le_left _ _) (hq.trans_le (le_max_right _ _))
  have hPair : lowerHeight P B.next v sample < lowerHeight P B.next p sample := by
    change _ < height (P.pt p) (P.pt (B.next p)) sample
    rw [hpNext]
    exact start_outgoing_below_incoming hp hq hTurn hSample.1
  have hSpans (u : Fin n) (hu : spansColumn P B.next sample u) (t : ℝ) (ht : t ∈ Set.Ioc x sample) :
      spansColumn P B.next t u := ⟨(active_after_vertex_bounds P B.next v hGap hu).trans_lt ht.1,ht.2.trans_lt hu.2⟩
  have hBand := helperBand_of_consecutive_sides B hLeft hX hSample hNo hq hv' hp' hPair (by
    intro u hu hBetween
    rcases lt_trichotomy (h u) y with hLo | hEq | hHi
    · have hLow : h u < h v := hLo.trans_eq hvHeight.symm
      exact hBetween.1.not_gt (side_order_after_endpoint B hGP hX hSample.1.le (hSpans u hu) (hSpans v hv') hLow)
    · rcases side_height_eq_vertex_only_at_endpoint B hGP hX hEq with rfl | hEnd
      · exact (lt_irrefl _) hBetween.1
      · have huEq : u = p := B.next.injective (hEnd.symm.trans hpNext.symm)
        subst u
        exact (lt_irrefl _) hBetween.2
    · have hHigh : h p < h u := hpHeight.trans_lt hHi
      exact hBetween.2.not_gt (side_order_after_endpoint B hGP hX hSample.1.le (hSpans p hp') (hSpans u hu) hHigh))
  change helperBand x hi (P.pt v) (P.pt (B.next v)) (P.pt p) (P.pt (B.next p)) ⊆ R at hBand
  rwa [hpNext] at hBand

theorem merge_vertex_joins_bands (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (v : Fin n) (hMerge : monotoneVertexKind P B.next v = .merge) {lo hi : ℝ}
    (hLo : lo < (P.pt v).1) (hHi : (P.pt v).1 < hi) (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 hi)
    {e f : Fin n} (he : spansColumn P B.next (P.pt v).1 e) (hf : spansColumn P B.next (P.pt v).1 f)
    (hForward : (P.pt e).1 < (P.pt (B.next e)).1)
    (hLow : lowerHeight P B.next e (P.pt v).1 < (P.pt v).2)
    (hHigh : (P.pt v).2 < lowerHeight P B.next f (P.pt v).1)
    (hBelow : helperBand lo (P.pt v).1 (P.pt e) (P.pt (B.next e)) (P.pt v) (P.pt (B.next v)) ⊆ R)
    (hAbove : helperBand lo (P.pt v).1 (P.pt (B.next.symm v)) (P.pt v) (P.pt f) (P.pt (B.next f)) ⊆ R) :
    helperBand (P.pt v).1 hi (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R := by
  let p := B.next.symm v
  let x := (P.pt v).1
  let y := (P.pt v).2
  let sample := (x+hi)/2
  let h (e : Fin n) := lowerHeight P B.next e x
  have hSample : sample ∈ Set.Ioo x hi := ⟨by dsimp [sample,x]; linarith, by dsimp [sample,x]; linarith⟩
  have hGap (i : Fin n) : ¬ (P.pt i).1 ∈ Set.Ioo x sample := fun hi => hNo i ⟨hi.1,hi.2.trans hSample.2⟩
  have hFlags := monotoneVertexKind_signature B hGP hX v
  simp only [hMerge] at hFlags
  obtain ⟨hp,hq,_⟩ : (P.pt p).1 < x ∧ (P.pt (B.next v)).1 < x ∧
    orient (P.pt p) (P.pt v) (P.pt (B.next v)) < 0 := hFlags
  have hNotIncident (u : Fin n) (hu : spansColumn P B.next sample u) : u ≠ v ∧ B.next u ≠ v := by
    refine ⟨fun hEq => ?_, fun hEq => ?_⟩
    · subst u
      have hLt := hu.2
      rw [max_eq_left hq.le] at hLt
      exact hSample.1.not_gt hLt
    · have huP : u = p := B.next.injective (hEq.trans (B.next.apply_symm_apply v).symm)
      have hLess : (P.pt u).1 < x := by rwa [huP]
      have hLt := hu.2
      rw [hEq,max_eq_right hLess.le] at hLt
      exact hSample.1.not_gt hLt
  have hRemain (u : Fin n) (hu : spansColumn P B.next sample u) : spansColumn P B.next x u := by
    have hL := active_after_vertex_bounds P B.next v hGap hu
    refine ⟨lt_of_le_of_ne hL ?_, hSample.1.trans hu.2⟩
    intro hEq
    rcases le_total (P.pt u).1 (P.pt (B.next u)).1 with hOrd | hOrd
    · rw [min_eq_left hOrd] at hEq
      exact (hNotIncident u hu).1 (hX hEq)
    · rw [min_eq_right hOrd] at hEq
      exact (hNotIncident u hu).2 (hX hEq)
  have hSpans (u : Fin n) (hu : spansColumn P B.next sample u) (t : ℝ) (ht : t ∈ Set.Ioc x sample) :
      spansColumn P B.next t u := ⟨(hRemain u hu).1.trans ht.1,ht.2.trans_lt hu.2⟩
  have he' := spans_after_event P B.next v hNo hSample he.1.le he.2
  have hf' := spans_after_event P B.next v hNo hSample hf.1.le hf.2
  have hOrder := side_order_after_endpoint B hGP hX hSample.1.le (hSpans e he') (hSpans f hf') (hLow.trans hHigh)
  apply helperBand_of_consecutive_sides B hLeft hX hSample hNo hForward he' hf' hOrder
  intro u hu hBetween
  have hEu : e ≠ u := fun hEq => hBetween.1.ne (congrArg (fun k => lowerHeight P B.next k sample) hEq)
  have hUf : u ≠ f := fun hEq => hBetween.2.ne (congrArg (fun k => lowerHeight P B.next k sample) hEq)
  have hAtLow : h e < h u := (lt_or_gt_of_ne (side_heights_distinct B hGP hX hEu he (hRemain u hu))).resolve_right
    (fun rev => hBetween.1.not_gt (side_order_after_endpoint B hGP hX hSample.1.le (hSpans u hu) (hSpans e he') rev))
  have hAtHigh : h u < h f := (lt_or_gt_of_ne (side_heights_distinct B hGP hX hUf (hRemain u hu) hf)).resolve_right
    (fun rev => hBetween.2.not_gt (side_order_after_endpoint B hGP hX hSample.1.le (hSpans f hf') (hSpans u hu) rev))
  have hDifferent : h u ≠ y := by
    intro hEq
    rcases side_height_eq_vertex_only_at_endpoint B hGP hX hEq with h | h
    · exact (hNotIncident u hu).1 h.symm
    · exact (hNotIncident u hu).2 h.symm
  rcases lt_or_gt_of_ne hDifferent with hDown | hUp
  · exact previous_band_excludes_side B hX hLo hBelow (hRemain u hu).1 (hRemain u hu).2.le
      ⟨hAtLow, by simpa only [height_left] using hDown⟩
  · exact previous_band_excludes_side B hX hLo hAbove (hRemain u hu).1 (hRemain u hu).2.le
      ⟨by change height (P.pt p) (P.pt v) x < h u; rw [height_right hp.ne']; exact hUp,hAtHigh⟩

end
end ConvexLean.PolygonVisibility.MonotoneStatus
