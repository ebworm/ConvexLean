import ConvexLean.WeightedCrossings
import ConvexLean.ChainReplacement

/-! The lower support used to charge a crossing in Lemma 7.2. -/

namespace ConvexLean.CrossingBound

variable {n : ℕ} {P : Input n}

private theorem chord_residual (a b : Point) {x y t : ℝ} (hab : a.1 < b.1) :
    (b.1 - a.1) * (height a b x - (y + t * x)) =
    (b.1 - x) * (a.2 - (y + t * a.1)) + (x - a.1) * (b.2 - (y + t * b.1)) := by
  unfold height
  linear_combination (x - a.1) * slope_mul_dx (a := a) (b := b) hab.ne'

private theorem chord_below (a b : Point) {x y t : ℝ} (ha : a.1 < x) (hb : x < b.1)
    (hA : a.2 ≤ y + t * a.1) (hB : b.2 ≤ y + t * b.1)
    (hStrict : a.2 < y + t * a.1 ∨ b.2 < y + t * b.1) : height a b x < y + t * x := by
  have hLeft := sub_pos.mpr hb
  have hRight := sub_pos.mpr ha
  have hDen := sub_pos.mpr (ha.trans hb)
  have h : (b.1 - a.1) * (height a b x - (y + t * x)) < 0 := by
    rw [chord_residual a b (ha.trans hb)]
    rcases hStrict with h | h
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hLeft (sub_neg.mpr h))
        (mul_nonpos_of_nonneg_of_nonpos hRight.le (sub_nonpos.mpr hB))
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hLeft.le (sub_nonpos.mpr hA))
        (mul_neg_of_pos_of_neg hRight (sub_neg.mpr h))
  exact sub_neg.mp (neg_of_mul_neg_right h hDen.le)

def SupportsBelow (P : Input n) (S : Finset (Fin n)) (p q : Fin n) : Prop :=
  ∀ v ∈ S, height (P.pt p) (P.pt q) (P.pt v).1 ≤ (P.pt v).2

/-- A straddling chord of least height at `x` supports the whole finite set. -/
theorem exists_lower_support (P : Input n) (S : Finset (Fin n)) {x : ℝ}
    (hx : ∀ v ∈ S, (P.pt v).1 ≠ x) {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (hax : (P.pt a).1 < x) (hxb : x < (P.pt b).1) :
    ∃ p ∈ S, ∃ q ∈ S, (P.pt p).1 < x ∧ x < (P.pt q).1 ∧ SupportsBelow P S p q ∧
      (∀ u ∈ S, ∀ v ∈ S, (P.pt u).1 < x → x < (P.pt v).1 →
        height (P.pt p) (P.pt q) x ≤ height (P.pt u) (P.pt v) x) := by
  classical
  let candidates := (S ×ˢ S).filter fun e => (P.pt e.1).1 < x ∧ x < (P.pt e.2).1
  have hm {u v : Fin n} : (u, v) ∈ candidates ↔ u ∈ S ∧ v ∈ S ∧ (P.pt u).1 < x ∧ x < (P.pt v).1 := by
    simp [candidates, and_assoc]
  obtain ⟨⟨p, q⟩, hpq, hMin⟩ := candidates.exists_min_image
    (fun e => height (P.pt e.1) (P.pt e.2) x) ⟨(a, b), hm.mpr ⟨ha, hb, hax, hxb⟩⟩
  obtain ⟨hp, hq, hpx, hxq⟩ := hm.mp hpq
  have hMin' {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (hux : (P.pt u).1 < x) (hxv : x < (P.pt v).1) :
      height (P.pt p) (P.pt q) x ≤ height (P.pt u) (P.pt v) x := hMin (u, v) (hm.mpr ⟨hu, hv, hux, hxv⟩)
  refine ⟨p, hp, q, hq, hpx, hxq, ?_, fun _ hu _ hv hux hxv => hMin' hu hv hux hxv⟩
  intro z hz
  by_contra! hzLow
  let t := slope (P.pt p) (P.pt q)
  let y := (P.pt p).2 - t * (P.pt p).1
  have hg (u : ℝ) : height (P.pt p) (P.pt q) u = y + t * u := by unfold height y t; ring
  have hpLine : (P.pt p).2 = y + t * (P.pt p).1 := by rw [← hg, height_left]
  have hqLine : (P.pt q).2 = y + t * (P.pt q).1 := by rw [← hg, height_right (hpx.trans hxq).ne']
  rw [hg] at hzLow
  rcases lt_or_gt_of_ne (hx z hz) with hzx | hxz
  · have h := chord_below (P.pt z) (P.pt q) hzx hxq hzLow.le hqLine.le (Or.inl hzLow)
    rw [← hg] at h
    exact (not_lt_of_ge (hMin' hz hq hzx hxq)) h
  · have h := chord_below (P.pt p) (P.pt z) hpx hxz hpLine.le hzLow.le (Or.inr hzLow)
    rw [← hg] at h
    exact (not_lt_of_ge (hMin' hp hz hpx hxz)) h

/-- A chord from the steeper edge's left endpoint to the shallower edge's
right endpoint lies strictly below their crossing. -/
theorem outer_chord_below_crossing {a b c d : Point} {x : ℝ}
    (ha : a.1 < x) (hb : x < b.1) (hc : c.1 < x) (hd : x < d.1)
    (hMeet : height a b x = height c d x) (hSlope : slope c d < slope a b) :
    height a d x < height a b x := by
  let t := (slope a b + slope c d) / 2
  let y := height a b x - t * x
  have htA : t < slope a b := by dsimp [t]; linarith
  have htB : slope c d < t := by dsimp [t]; linarith
  have hA : a.2 < y + t * a.1 := by
    have hp := mul_pos (sub_pos.mpr htA) (sub_pos.mpr ha)
    dsimp [y]
    unfold height
    nlinarith only [hp]
  have hD : d.2 < y + t * d.1 := by
    have hp := mul_pos (sub_pos.mpr htB) (sub_pos.mpr hd)
    have hRight := height_right (a := c) (b := d) (hc.trans hd).ne'
    dsimp [y]
    rw [hMeet, ← hRight]
    unfold height
    nlinarith only [hp]
  have h := chord_below a d ha hd hA.le hD.le (Or.inl hA)
  exact h.trans_eq (by dsimp [y]; ring)

theorem lower_support_min_slope {S : Finset (Fin n)} {p q : Fin n}
    (hGPS : Projection.GeneralPosition P) (hpq : (P.pt p).1 < (P.pt q).1)
    (hS : SupportsBelow P S p q) :
    ∀ v ∈ S, (P.pt p).1 < (P.pt v).1 →
      slope (P.pt p) (P.pt q) ≤ slope (P.pt p) (P.pt v) ∧
      (slope (P.pt p) (P.pt q) = slope (P.pt p) (P.pt v) ↔ v = q) := by
  intro v hv hpv
  have hf := hS v hv
  have hpx := sub_pos.mpr hpv
  have hSl := slope_mul_dx (a := P.pt p) (b := P.pt v) hpv.ne'
  have hCmp : slope (P.pt p) (P.pt q) ≤ slope (P.pt p) (P.pt v) :=
    (mul_le_mul_iff_of_pos_right hpx).mp (by unfold height at hf; linarith)
  refine ⟨hCmp, ?_, fun h => h ▸ rfl⟩
  intro he
  by_contra hne
  have hnq : p ≠ q := fun h => hpq.ne (congrArg (fun i => (P.pt i).1) h)
  have hnv : p ≠ v := fun h => hpv.ne (congrArg (fun i => (P.pt i).1) h)
  apply hGPS p q v hnq hnv (Ne.symm hne)
  rw [orient_eq_height hpq.ne', height, he, hSl]
  ring

end ConvexLean.CrossingBound
