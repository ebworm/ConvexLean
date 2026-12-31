import ConvexLean.PolygonMonotoneUpperContact
import ConvexLean.PolygonMonotoneHelperSegment

/-! When a lower edge gets a new helper, that vertex belongs to its next band. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem previous_band_excludes_side (B : S.CyclicBoundary) (hX : Function.Injective fun i => (P.pt i).1)
    {lo hi : ℝ} {a b c d : Point} (hWidth : lo < hi) (hBand : helperBand lo hi a b c d ⊆ R)
    {e : Fin n} (hL : min (P.pt e).1 (P.pt (B.next e)).1 < hi) (hR : hi ≤ max (P.pt e).1 (P.pt (B.next e)).1) :
    ¬ (height a b hi < lowerHeight P B.next e hi ∧ lowerHeight P B.next e hi < height c d hi) := by
  intro hBetween
  let f (x : ℝ) := lowerHeight P B.next e x
  let left := min (P.pt e).1 (P.pt (B.next e)).1
  let U : Set ℝ := {x | height a b x < f x ∧ f x < height c d x}
  have hCont (a b : Point) : Continuous (height a b) := by unfold height; fun_prop
  have hf : Continuous f := hCont (P.pt e) (P.pt (B.next e))
  have hOpen : IsOpen U := (isOpen_lt (hCont a b) hf).inter (isOpen_lt hf (hCont c d))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hBetween)
  let δ := min ε (min (hi-lo) (hi-left))/2
  have hδ : 0 < δ := by
    have hMin := lt_min hε (lt_min (sub_pos.mpr hWidth) (sub_pos.mpr hL))
    dsimp [δ,left]; linarith
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε (min (hi-lo) (hi-left))]
  have hδLo : δ < hi-lo := by
    have hLe := (min_le_right ε (min (hi-lo) (hi-left))).trans (min_le_left (hi-lo) (hi-left))
    dsimp [δ]; linarith
  have hδE : δ < hi-left := by
    have hLe := (min_le_right ε (min (hi-lo) (hi-left))).trans (min_le_right (hi-lo) (hi-left))
    change left < hi at hL
    dsimp [δ]; linarith
  let x := hi-δ
  have hNear : x ∈ Metric.ball hi ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x-hi = -δ by dsimp [x]; ring, abs_neg, abs_of_pos hδ]
    exact hδε
  have hMid := show height a b x < f x ∧ f x < height c d x from hBall hNear
  have hIn : (x,f x) ∈ interior R := helperBand_interior hBand (by dsimp [x]; linarith) (by dsimp [x]; linarith)
    hMid.1 hMid.2
  have hSpans : spansColumn P B.next x e := ⟨by change left < x; dsimp [x]; linarith,
    (show x < hi by dsimp [x]; linarith).trans_le hR⟩
  exact Set.disjoint_left.mp disjoint_interior_frontier hIn (S.onFrontier _ (B.outgoing e) (side_height_on_column B hX hSpans))

theorem active_after_vertex_bounds (P : Input n) (next : Fin n → Fin n) (v : Fin n) {sample : ℝ}
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 sample) {e : Fin n} (he : spansColumn P next sample e) :
    min (P.pt e).1 (P.pt (next e)).1 ≤ (P.pt v).1 := by
  by_contra! h
  have hLower := he.1
  rcases le_total (P.pt e).1 (P.pt (next e)).1 with hOrder | hOrder
  · rw [min_eq_left hOrder] at h hLower
    exact hNo e ⟨h, hLower⟩
  · rw [min_eq_right hOrder] at h hLower
    exact hNo (next e) ⟨h, hLower⟩

theorem helper_vertex_in_next_band (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n) {lo sample hi : ℝ}
    (hLo : lo < (P.pt v).1) (hSample : (P.pt v).1 < sample) (hHi : (P.pt v).1 ≤ hi)
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo (P.pt v).1 sample)
    {e f : Fin n} {a b : Point} (hContinues : spansColumn P B.next (P.pt v).1 e)
    (he : spansColumn P B.next sample e) (hf : spansColumn P B.next sample f)
    (hOrdered : lowerHeight P B.next e sample < lowerHeight P B.next f sample)
    (hPrev : helperBand lo (P.pt v).1 (P.pt e) (P.pt (B.next e)) a b ⊆ R)
    (hLow : lowerHeight P B.next e (P.pt v).1 < (P.pt v).2)
    (hTop : (P.pt v).2 ≤ height a b (P.pt v).1) :
    P.pt v ∈ helperBand (P.pt v).1 hi (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) := by
  let x := (P.pt v).1
  have hFMin := active_after_vertex_bounds P B.next v hNo hf
  have hEOpen (t : ℝ) (ht : t ∈ Set.Ioc x sample) : spansColumn P B.next t e :=
    ⟨hContinues.1.trans ht.1, ht.2.trans_lt he.2⟩
  have hFOpen (t : ℝ) (ht : t ∈ Set.Ioc x sample) : spansColumn P B.next t f :=
    ⟨hFMin.trans_lt ht.1, ht.2.trans_lt hf.2⟩
  have hWeak : lowerHeight P B.next e x ≤ lowerHeight P B.next f x := by
    by_contra! hOpp
    exact hOrdered.not_gt (side_order_after_endpoint B hGP hX hSample.le hFOpen hEOpen hOpp)
  refine ⟨le_rfl,hHi,hLow.le,?_⟩
  by_contra! hBelow
  have hMinNe : min (P.pt f).1 (P.pt (B.next f)).1 ≠ x := by
    intro hEq
    rcases le_total (P.pt f).1 (P.pt (B.next f)).1 with h | h
    · rw [min_eq_left h] at hEq
      have hIndex : f = v := hX hEq
      have hH : lowerHeight P B.next f x = (P.pt v).2 := by
        subst f
        exact height_left _ _
      exact hBelow.ne hH
    · rw [min_eq_right h] at hEq
      have hN : (P.pt (B.next f)).1 ≠ (P.pt f).1 :=
        fun h => S.distinctEndpoints _ (B.outgoing f) (hX h).symm
      have hH : lowerHeight P B.next f x = (P.pt v).2 := by
        have hIndex : B.next f = v := hX hEq
        change height (P.pt f) (P.pt (B.next f)) (P.pt v).1 = (P.pt v).2
        rw [← hIndex, height_right hN]
      exact hBelow.ne hH
  have hFAt : spansColumn P B.next x f := ⟨lt_of_le_of_ne hFMin hMinNe, hSample.trans hf.2⟩
  have hNe : e ≠ f := fun h => (lt_irrefl _) (h ▸ hOrdered)
  have hStrict := lt_of_le_of_ne hWeak (side_heights_distinct B hGP hX hNe hContinues hFAt)
  exact previous_band_excludes_side B hX hLo hPrev hFAt.1 hFAt.2.le ⟨hStrict,hBelow.trans_le hTop⟩

theorem side_height_eq_vertex_only_at_endpoint (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {f v : Fin n} (hAt : lowerHeight P B.next f (P.pt v).1 = (P.pt v).2) :
    v = f ∨ v = B.next f := by
  have hd : (P.pt (B.next f)).1 ≠ (P.pt f).1 := fun h => S.distinctEndpoints _ (B.outgoing f) (hX h).symm
  apply vertex_or_endpoint hGP (S.distinctEndpoints _ (B.outgoing f))
  rw [orient_eq_height hd]
  exact show ((P.pt (B.next f)).1 - (P.pt f).1) * ((P.pt v).2 - lowerHeight P B.next f (P.pt v).1) = 0 by
    rw [hAt,sub_self,mul_zero]

theorem merge_strictly_below_next_upper (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {v f : Fin n} {sample : ℝ} (hSample : (P.pt v).1 < sample)
    (hf : spansColumn P B.next sample f) (hMerge : monotoneVertexKind P B.next v = .merge)
    (hTop : (P.pt v).2 ≤ lowerHeight P B.next f (P.pt v).1) :
    (P.pt v).2 < lowerHeight P B.next f (P.pt v).1 := by
  have hv := monotoneVertexKind_signature B hGP hX v
  simp only [hMerge] at hv
  obtain ⟨hPrev,hNext,_⟩ := hv
  refine lt_of_le_of_ne hTop (fun he => ?_)
  rcases side_height_eq_vertex_only_at_endpoint B hGP hX he.symm with h | h
  · subst f
    exact (hSample.trans hf.2).not_ge (max_eq_left hNext.le).le
  · have hh : f = B.next.symm v := by rw [h, Equiv.symm_apply_apply]
    have hBound : max (P.pt f).1 (P.pt (B.next f)).1 = (P.pt v).1 := by
      rw [← h, max_eq_right (by rw [hh]; exact hPrev.le)]
    exact (hSample.trans hf.2).not_ge hBound.le

theorem split_strictly_below_previous_upper (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {v f : Fin n} {sample : ℝ} (hSample : sample < (P.pt v).1)
    (hf : spansColumn P B.next sample f) (hSplit : monotoneVertexKind P B.next v = .split)
    (hTop : (P.pt v).2 ≤ lowerHeight P B.next f (P.pt v).1) :
    (P.pt v).2 < lowerHeight P B.next f (P.pt v).1 := by
  have hv := monotoneVertexKind_signature B hGP hX v
  simp only [hSplit] at hv
  obtain ⟨hPrev,hNext,_⟩ := hv
  refine lt_of_le_of_ne hTop (fun he => ?_)
  rcases side_height_eq_vertex_only_at_endpoint B hGP hX he.symm with h | h
  · subst f
    exact (hf.1.trans hSample).not_ge (min_eq_left hNext.le).ge
  · have hh : f = B.next.symm v := by rw [h, Equiv.symm_apply_apply]
    have hBound : min (P.pt f).1 (P.pt (B.next f)).1 = (P.pt v).1 := by
      rw [← h, min_eq_right (by rw [hh]; exact hPrev.le)]
    exact (hf.1.trans hSample).not_ge hBound.ge

end
end ConvexLean.PolygonVisibility.MonotoneStatus
