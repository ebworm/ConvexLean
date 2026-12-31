import ConvexLean.PolygonRadial

/-! The two oriented sides at a vertex partition its rightward directions into at most two intervals. -/
namespace ConvexLean.PolygonVisibility

open scoped Topology

noncomputable section

structure SideSlope where
  coefficient : ℝ
  constant : ℝ
  nonzero : coefficient ≠ 0

def SideSlope.eval (f : SideSlope) (s : ℝ) : ℝ := f.coefficient * s + f.constant

def SideSlope.half (f : SideSlope) : Set ℝ := {s | 0 ≤ f.eval s}

theorem SideSlope.eval_continuous (f : SideSlope) : Continuous f.eval :=
  (continuous_const.mul continuous_id).add continuous_const

theorem SideSlope.closed_half (f : SideSlope) : IsClosed f.half :=
  isClosed_le continuous_const f.eval_continuous

def IntervalClosed (S : Set ℝ) : Prop :=
  ∀ ⦃a b s⦄, a ∈ S → b ∈ S → a ≤ s → s ≤ b → s ∈ S

theorem SideSlope.interval_half (f : SideSlope) : IntervalClosed f.half := by
  intro a b s ha hb has hsb
  change 0 ≤ f.eval s
  rcases lt_or_gt_of_ne f.nonzero with h | h
  · exact hb.trans (by unfold SideSlope.eval; linarith [mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hsb)])
  · exact ha.trans (by unfold SideSlope.eval; linarith [mul_nonneg h.le (sub_nonneg.mpr has)])

private theorem interval_union {A B : Set ℝ} (hA : IntervalClosed A) (hB : IntervalClosed B)
    (hMeet : (A ∩ B).Nonempty) : IntervalClosed (A ∪ B) := by
  obtain ⟨x, hxA, hxB⟩ := hMeet
  intro a b t ha hb hat htb
  rcases le_total t x with h | h
  · rcases ha with ha | ha
    · exact Or.inl (hA ha hxA hat h)
    · exact Or.inr (hB ha hxB hat h)
  · rcases hb with hb | hb
    · exact Or.inl (hA hxA hb h htb)
    · exact Or.inr (hB hxB hb h htb)

structure WedgeSlopes where
  incoming : SideSlope
  outgoing : SideSlope
  convex : Bool
  distinctBoundaries : ∀ s, incoming.eval s = 0 → outgoing.eval s ≠ 0

def WedgeSlopes.closedAngle (W : WedgeSlopes) : Set ℝ :=
  if W.convex then W.incoming.half ∩ W.outgoing.half else W.incoming.half ∪ W.outgoing.half

def WedgeSlopes.openAngle (W : WedgeSlopes) : Set ℝ :=
  if W.convex then {s | 0 < W.incoming.eval s ∧ 0 < W.outgoing.eval s}
  else {s | 0 < W.incoming.eval s ∨ 0 < W.outgoing.eval s}

def WedgeSlopes.band (W : WedgeSlopes) (j : Bool) : Set ℝ := by
  classical
  exact if W.convex ∨ (W.incoming.half ∩ W.outgoing.half).Nonempty then
    if j then ∅ else W.closedAngle
  else if j then W.outgoing.half else W.incoming.half

theorem WedgeSlopes.band_cover (W : WedgeSlopes) : W.band false ∪ W.band true = W.closedAngle := by
  classical
  by_cases h : W.convex ∨ (W.incoming.half ∩ W.outgoing.half).Nonempty
  · simp [WedgeSlopes.band, h]
  · have hConvex : W.convex = false := by simpa using (not_or.mp h).1
    simp [WedgeSlopes.band, WedgeSlopes.closedAngle, (not_or.mp h).2, hConvex]

theorem WedgeSlopes.band_subset (W : WedgeSlopes) (j : Bool) : W.band j ⊆ W.closedAngle := by
  rw [← W.band_cover]
  cases j
  · exact Set.subset_union_left
  · exact Set.subset_union_right

theorem WedgeSlopes.band_interval (W : WedgeSlopes) (j : Bool) : IntervalClosed (W.band j) := by
  classical
  by_cases h : W.convex ∨ (W.incoming.half ∩ W.outgoing.half).Nonempty
  · cases j
    · simp only [WedgeSlopes.band, if_pos h, Bool.false_eq_true, if_false]
      by_cases hConvex : W.convex = true
      · rw [WedgeSlopes.closedAngle, if_pos hConvex]
        intro a b s ha hb hs ht
        exact ⟨W.incoming.interval_half ha.1 hb.1 hs ht, W.outgoing.interval_half ha.2 hb.2 hs ht⟩
      · rw [WedgeSlopes.closedAngle, if_neg hConvex]
        exact interval_union W.incoming.interval_half W.outgoing.interval_half (h.resolve_left hConvex)
    · simp only [WedgeSlopes.band, if_pos h, if_true]
      intro a b s ha
      exact ha.elim
  · cases j
    · simpa [WedgeSlopes.band, h] using W.incoming.interval_half
    · simpa [WedgeSlopes.band, h] using W.outgoing.interval_half

theorem WedgeSlopes.band_unique (W : WedgeSlopes) {a : ℝ} {i j : Bool} (hi : a ∈ W.band i) (hj : a ∈ W.band j) : i = j := by
  classical
  by_cases h : W.convex ∨ (W.incoming.half ∩ W.outgoing.half).Nonempty
  · cases i <;> cases j <;> simp_all [WedgeSlopes.band]
  · have hMeet := (not_or.mp h).2
    cases i <;> cases j
    · rfl
    · exact (hMeet ⟨a, by simpa [WedgeSlopes.band, h] using hi, by simpa [WedgeSlopes.band, h] using hj⟩).elim
    · exact (hMeet ⟨a, by simpa [WedgeSlopes.band, h] using hj, by simpa [WedgeSlopes.band, h] using hi⟩).elim
    · rfl

theorem WedgeSlopes.same_band_of_between (W : WedgeSlopes) {a b : ℝ} {i j : Bool}
    (hab : a ≤ b) (ha : a ∈ W.band i) (hb : b ∈ W.band j) (hCover : Set.Icc a b ⊆ W.closedAngle) : i = j := by
  classical
  by_cases h : W.convex ∨ (W.incoming.half ∩ W.outgoing.half).Nonempty
  · cases i <;> cases j <;> simp_all [WedgeSlopes.band]
  · by_contra hNe
    let A := W.incoming.half
    let B := W.outgoing.half
    have hMeet : ¬ (A ∩ B).Nonempty := (not_or.mp h).2
    have hUnion : W.closedAngle = A ∪ B := if_neg (not_or.mp h).1
    have cover : Set.Icc a b ⊆ Aᶜ ∪ Bᶜ := by
      intro x _
      by_cases hA : x ∈ A
      · exact Or.inr (fun hB => hMeet ⟨x, hA, hB⟩)
      · exact Or.inl hA
    have key (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxA : x ∈ A) (hyB : y ∈ B) : False := by
      have hConn : IsPreconnected (Set.Icc a b) := (convex_Icc a b).isPreconnected
      obtain ⟨z, hz, hza, hzb⟩ := hConn _ _ W.incoming.closed_half.isOpen_compl W.outgoing.closed_half.isOpen_compl
        cover ⟨y, hy, fun hyA => hMeet ⟨y, hyA, hyB⟩⟩ ⟨x, hx, fun hxB => hMeet ⟨x, hxA, hxB⟩⟩
      rw [hUnion] at hCover
      exact (hCover hz).elim hza hzb
    have hLeft : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hRight : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    cases i <;> cases j
    · exact hNe rfl
    · exact key a b hLeft hRight (by simpa [WedgeSlopes.band, h, A] using ha) (by simpa [WedgeSlopes.band, h, B] using hb)
    · exact key b a hRight hLeft (by simpa [WedgeSlopes.band, h, A] using hb) (by simpa [WedgeSlopes.band, h, B] using ha)
    · exact hNe rfl

private theorem SideSlope.negative_between (f : SideSlope) {a b t : ℝ} (ha : a < t) (hb : t < b)
    (hz : f.eval t = 0) {Q : ℝ → Prop} (hQ : ∀ᶠ u in 𝓝 t, Q u) :
    ∃ u, a < u ∧ u < b ∧ f.eval u < 0 ∧ Q u := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hQ
  let d := min ε (min (t - a) (b - t)) / 2
  have hd : 0 < d := half_pos (lt_min hε (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)))
  have hdε : d < ε := by dsimp [d]; linarith [min_le_left ε (min (t - a) (b - t))]
  have hda : d < t - a := by
    dsimp [d]
    linarith [(min_le_right ε (min (t - a) (b - t))).trans (min_le_left (t - a) (b - t))]
  have hdb : d < b - t := by
    dsimp [d]
    linarith [(min_le_right ε (min (t - a) (b - t))).trans (min_le_right (t - a) (b - t))]
  have hEval (u : ℝ) : f.eval u = f.coefficient * (u - t) := by
    unfold SideSlope.eval at hz ⊢
    linear_combination hz
  rcases lt_or_gt_of_ne f.nonzero with h | h
  · refine ⟨t + d, by linarith, by linarith, ?_, hBall ?_⟩
    · rw [hEval, add_sub_cancel_left]
      exact mul_neg_of_neg_of_pos h hd
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
      exact hdε
  · refine ⟨t - d, by linarith, by linarith, ?_, hBall ?_⟩
    · rw [hEval, sub_sub_cancel_left]
      exact mul_neg_of_pos_of_neg h (neg_neg_of_pos hd)
    · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
      exact hdε

theorem WedgeSlopes.strict_between (W : WedgeSlopes) {a b t : ℝ} (ha : a < t) (hb : t < b)
    (hClosed : Set.Icc a b ⊆ W.closedAngle) : t ∈ W.openAngle := by
  have ht := hClosed ⟨ha.le, hb.le⟩
  by_cases hConvex : W.convex = true
  · have hInter : W.closedAngle = W.incoming.half ∩ W.outgoing.half := if_pos hConvex
    rw [hInter] at ht hClosed
    rw [WedgeSlopes.openAngle, if_pos hConvex]
    have hA : 0 ≤ W.incoming.eval t := ht.1
    have hB : 0 ≤ W.outgoing.eval t := ht.2
    refine ⟨?_, ?_⟩
    · rcases hA.eq_or_lt with h | h
      · obtain ⟨u, hua, hub, hu, _⟩ := W.incoming.negative_between ha hb h.symm (Filter.Eventually.of_forall fun _ => True.intro)
        exact (hu.not_ge (hClosed ⟨hua.le, hub.le⟩).1).elim
      · exact h
    · rcases hB.eq_or_lt with h | h
      · obtain ⟨u, hua, hub, hu, _⟩ := W.outgoing.negative_between ha hb h.symm (Filter.Eventually.of_forall fun _ => True.intro)
        exact (hu.not_ge (hClosed ⟨hua.le, hub.le⟩).2).elim
      · exact h
  · rw [WedgeSlopes.openAngle, if_neg hConvex]
    by_contra hn
    simp only [Set.mem_setOf_eq, not_or, not_lt] at hn
    have hUnion : W.closedAngle = W.incoming.half ∪ W.outgoing.half := if_neg hConvex
    rw [hUnion] at ht hClosed
    rcases ht with hA | hB
    · have hZero : W.incoming.eval t = 0 := le_antisymm hn.1 hA
      have hNeg : W.outgoing.eval t < 0 := lt_of_le_of_ne hn.2 (W.distinctBoundaries t hZero)
      have hNear := (isOpen_lt W.outgoing.eval_continuous continuous_const).mem_nhds hNeg
      obtain ⟨u, hua, hub, hu, huB⟩ := W.incoming.negative_between ha hb hZero hNear
      exact (hClosed ⟨hua.le, hub.le⟩).elim hu.not_ge huB.not_ge
    · have hZero : W.outgoing.eval t = 0 := le_antisymm hn.2 hB
      have hNeg : W.incoming.eval t < 0 := lt_of_le_of_ne hn.1 (fun he => W.distinctBoundaries t he hZero)
      have hNear := (isOpen_lt W.incoming.eval_continuous continuous_const).mem_nhds hNeg
      obtain ⟨u, hua, hub, hu, huA⟩ := W.outgoing.negative_between ha hb hZero hNear
      exact (hClosed ⟨hua.le, hub.le⟩).elim huA.not_ge hu.not_ge

end
end ConvexLean.PolygonVisibility
