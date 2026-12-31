import ConvexLean.AreaEnvelope

/-! Exact three-coefficient comparisons for locating symbolic area queries
and retaining only cells with interior. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def drift (q : Point) (t : ℝ) : Point := (q.1 + t, q.2 + t ^ 2)

def FirstPositive (a b c : ℝ) : Prop :=
  0 < a ∨ a = 0 ∧ (0 < b ∨ b = 0 ∧ 0 < c)

private theorem near_positive (f : ℝ → ℝ) (hC : Continuous f) (h₀ : 0 < f 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → 0 < f t := by
  have hOpen : IsOpen (f ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hC
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen 0 h₀
  refine ⟨δ, hδ, ?_⟩
  intro t ht hsmall
  apply hBall
  simpa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht] using hsmall

theorem firstPositive_eventually {a b c : ℝ} (h : FirstPositive a b c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → 0 < a + b * t + c * t ^ 2 := by
  rcases h with ha | ⟨rfl, hb | ⟨rfl, hc⟩⟩
  · exact near_positive _ (by fun_prop) (by simpa using ha)
  · obtain ⟨δ, hδ, hNear⟩ := near_positive (fun t => b + c * t) (by fun_prop) (by simpa using hb)
    refine ⟨δ, hδ, fun t ht hsmall => ?_⟩
    have hPos := mul_pos ht (hNear t ht hsmall)
    convert hPos using 1
    ring
  · exact ⟨1, zero_lt_one, fun t ht _ => by simpa using mul_pos hc (pow_pos ht 2)⟩

theorem firstPositive_eventually_sign {a b c : ℝ} (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → (0 < a + b * t + c * t ^ 2 ↔ FirstPositive a b c) := by
  by_cases h : FirstPositive a b c
  · obtain ⟨δ, hδ, hp⟩ := firstPositive_eventually h
    exact ⟨δ, hδ, fun t ht hsmall => ⟨fun _ => h, fun _ => hp t ht hsmall⟩⟩
  · have hn' : FirstPositive (-a) (-b) (-c) := by
      unfold FirstPositive at h ⊢
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · exact Or.inl (neg_pos.mpr ha)
      · rcases lt_trichotomy b 0 with hb | rfl | hb
        · exact Or.inr ⟨neg_zero, Or.inl (neg_pos.mpr hb)⟩
        · have hc : c < 0 := by
            rcases lt_trichotomy c 0 with hc | hc | hc
            · exact hc
            · exact (hn.elim (fun h => h rfl) (fun h => h.elim (fun h => h rfl) (fun h => h hc))).elim
            · exact (h (Or.inr ⟨rfl, Or.inr ⟨rfl, hc⟩⟩)).elim
          exact Or.inr ⟨neg_zero, Or.inr ⟨neg_zero, neg_pos.mpr hc⟩⟩
        · exact (h (Or.inr ⟨rfl, Or.inl hb⟩)).elim
      · exact (h (Or.inl ha)).elim
    obtain ⟨δ, hδ, hp⟩ := firstPositive_eventually hn'
    refine ⟨δ, hδ, fun t ht hsmall => ⟨?_, fun hFalse => (h hFalse).elim⟩⟩
    intro htPos
    have hNeg := hp t ht hsmall
    linarith only [htPos, hNeg]

theorem orient_drift (a b q : Point) (t : ℝ) :
    orient a b (drift q t) = orient a b q + (a.2 - b.2) * t + (b.1 - a.1) * t ^ 2 := by
  unfold orient drift
  simp only
  ring

theorem symbolic_orientation (a b q : Point) (hab : a ≠ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      (0 < orient a b (drift q t) ↔ FirstPositive (orient a b q) (a.2 - b.2) (b.1 - a.1)) := by
  have h : orient a b q ≠ 0 ∨ a.2 - b.2 ≠ 0 ∨ b.1 - a.1 ≠ 0 := by
    by_contra! hn
    exact hab (Prod.ext (sub_eq_zero.mp hn.2.2).symm (sub_eq_zero.mp hn.2.1))
  simpa only [orient_drift] using firstPositive_eventually_sign h

theorem value_drift (q : Point) (u v : Lift) (t : ℝ) :
    value (drift q t) v - value (drift q t) u =
      (value q v - value q u) + (v.1.1 - u.1.1) * t + (v.1.2 - u.1.2) * t ^ 2 := by
  unfold value drift
  simp only
  ring

def betterSymbolically (q : Point) (u v : Lift) : Prop :=
  FirstPositive (value q v - value q u) (v.1.1 - u.1.1) (v.1.2 - u.1.2)

theorem betterSymbolically_eventually (q : Point) {u v : Lift} (h : betterSymbolically q u v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → value (drift q t) u < value (drift q t) v := by
  obtain ⟨δ, hδ, hp⟩ := firstPositive_eventually h
  exact ⟨δ, hδ, fun t ht hsmall => sub_pos.mp (by rw [value_drift]; exact hp t ht hsmall)⟩

theorem symbolic_optimum (q : Point) (S : Finset Lift) (hS : S.Nonempty)
    (hSlope : Set.InjOn Prod.fst (S : Set Lift)) :
    ∃ w ∈ S, ∀ u ∈ S, u ≠ w → betterSymbolically q u w := by
  obtain ⟨a, ha, hA⟩ := S.exists_max_image (value q) hS
  let top := S.filter fun u => value q u = value q a
  have hTop : top.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨b, hb, hB⟩ := top.exists_max_image (fun u => u.1.1) hTop
  let first := top.filter fun u => u.1.1 = b.1.1
  have hFirst : first.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  obtain ⟨w, hw, hW⟩ := first.exists_max_image (fun u => u.1.2) hFirst
  obtain ⟨hwTop, hwX⟩ := Finset.mem_filter.mp hw
  obtain ⟨hwS, hwVal⟩ := Finset.mem_filter.mp hwTop
  refine ⟨w, hwS, ?_⟩
  intro u hu hne
  have huLe : value q u ≤ value q w := (hA u hu).trans_eq hwVal.symm
  unfold betterSymbolically FirstPositive
  rcases huLe.lt_or_eq with ht | ht
  · exact Or.inl (sub_pos.mpr ht)
  · refine Or.inr ⟨sub_eq_zero.mpr ht.symm, ?_⟩
    have huTop : u ∈ top := Finset.mem_filter.mpr ⟨hu, ht.trans hwVal⟩
    have huX : u.1.1 ≤ w.1.1 := (hB u huTop).trans_eq hwX.symm
    rcases huX.lt_or_eq with hx | hx
    · exact Or.inl (sub_pos.mpr hx)
    · refine Or.inr ⟨sub_eq_zero.mpr hx.symm, ?_⟩
      have huFirst : u ∈ first := Finset.mem_filter.mpr ⟨huTop, hx.trans hwX⟩
      have huY : u.1.2 < w.1.2 := (hW u huFirst).lt_of_ne fun hy => hne (hSlope hu hwS (Prod.ext hx hy))
      exact sub_pos.mpr huY

private theorem common_radius {A : Type} (s : Finset A) (F : A → ℝ → Prop)
    (h : ∀ a ∈ s, ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → F a t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ a ∈ s, F a t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s hn ih =>
    obtain ⟨δa, ha, hFa⟩ := h a (Finset.mem_insert_self ..)
    obtain ⟨δs, hs, hFs⟩ := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
    refine ⟨min δa δs, lt_min ha hs, ?_⟩
    intro t ht hSmall v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hFa t ht (hSmall.trans_le (min_le_left _ _))
    · exact hFs t ht (hSmall.trans_le (min_le_right _ _)) v hv

private theorem continuous_value (w : Lift) : Continuous (fun q : Point => value q w) := by
  unfold value
  fun_prop

private theorem open_strict_region (s : Finset Lift) (w : Lift) :
    IsOpen {q : Point | ∀ v ∈ s, value q v < value q w} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s _ ih =>
    have he : {q : Point | ∀ u ∈ insert v s, value q u < value q w} =
        {q : Point | value q v < value q w} ∩ {q : Point | ∀ u ∈ s, value q u < value q w} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_insert]
      constructor
      · intro h
        exact ⟨h v (Or.inl rfl), fun u hu => h u (Or.inr hu)⟩
      · rintro ⟨hv, h⟩ u (rfl | hu)
        · exact hv
        · exact h u hu
    rw [he]
    exact (isOpen_lt (continuous_value v) (continuous_value w)).inter ih

theorem retained_cell_covers_query (R : Set Point) (S : Finset Lift) (hS : S.Nonempty)
    (hSlope : Set.InjOn Prod.fst (S : Set Lift)) {q : Point} (hq : q ∈ interior R) :
    ∃ w ∈ S, q ∈ Cell R S w ∧ (interior (Cell R S w)).Nonempty := by
  obtain ⟨w, hw, hW⟩ := symbolic_optimum q S hS hSlope
  obtain ⟨δ, hδ, hStrict⟩ := common_radius (S.erase w) (fun u t => value (drift q t) u < value (drift q t) w)
    (fun u hu => betterSymbolically_eventually q (hW u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)))
  let inBox := drift q ⁻¹' interior R
  have hCont : Continuous (drift q) := by unfold drift; fun_prop
  have hOpen : IsOpen inBox := isOpen_interior.preimage hCont
  have h0 : (0 : ℝ) ∈ inBox := by simpa [inBox, drift] using hq
  obtain ⟨δR, hδR, hBox⟩ := Metric.isOpen_iff.mp hOpen 0 h0
  let t := min δ δR / 2
  have ht : 0 < t := half_pos (lt_min hδ hδR)
  have htMin : t < min δ δR := half_lt_self (lt_min hδ hδR)
  have htR : t ∈ Metric.ball (0 : ℝ) δR := by
    simpa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht] using htMin.trans_le (min_le_right _ _)
  let openCell := interior R ∩ {x : Point | ∀ u ∈ S.erase w, value x u < value x w}
  have hOpenCell : IsOpen openCell := isOpen_interior.inter (open_strict_region (S.erase w) w)
  have hSub : openCell ⊆ Cell R S w := by
    rintro x ⟨hxR, hxI⟩
    refine ⟨interior_subset hxR, fun u hu => ?_⟩
    by_cases he : u = w
    · simp [he]
    · exact (hxI u (Finset.mem_erase.mpr ⟨he, hu⟩)).le
  refine ⟨w, hw, ⟨interior_subset hq, ?_⟩, ⟨drift q t, ?_⟩⟩
  · intro u hu
    by_cases he : u = w
    · simp [he]
    · have h := hW u hu he
      rcases h with h | ⟨h, _⟩
      · exact (sub_pos.mp h).le
      · exact (sub_eq_zero.mp h).symm.le
  · exact interior_maximal hSub hOpenCell
      ⟨hBox htR, hStrict t ht (htMin.trans_le (min_le_left _ _))⟩

end ConvexLean.AreaEnvelope
