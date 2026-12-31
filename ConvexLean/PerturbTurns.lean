import ConvexLean.PackingPerturbation

namespace ConvexLean.CrossingBound

variable {n : ℕ}

theorem orient_eq_slope_difference {a b c : Point} (hb : b.1 ≠ a.1) (hc : c.1 ≠ a.1) :
    orient a b c = ((b.1 - a.1) * (c.1 - a.1)) * (slope a c - slope a b) := by
  unfold orient
  linear_combination (c.1 - a.1) * slope_mul_dx (a := a) (b := b) hb -
    (b.1 - a.1) * slope_mul_dx (a := a) (b := c) hc

theorem perturb_preserves_left_turn (P : Input n) (hx : Function.Injective fun v => (P.pt v).1)
    {ε : ℝ} (hStrict : ∀ e f : Edge n, e.1 ≠ e.2 → f.1 ≠ f.2 →
      Directions.edgeSlope P e < Directions.edgeSlope P f →
      Directions.edgeSlope (perturb P hx ε) e < Directions.edgeSlope (perturb P hx ε) f)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (ht : 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    0 < orient ((perturb P hx ε).pt a) ((perturb P hx ε).pt b) ((perturb P hx ε).pt c) := by
  let Q := perturb P hx ε
  have hb : (P.pt b).1 ≠ (P.pt a).1 := fun hz => hab (hx hz.symm)
  have hc : (P.pt c).1 ≠ (P.pt a).1 := fun hz => hac (hx hz.symm)
  let k := ((P.pt b).1 - (P.pt a).1) * ((P.pt c).1 - (P.pt a).1)
  rw [orient_eq_slope_difference hb hc] at ht
  rw [orient_eq_slope_difference (a := Q.pt a) (b := Q.pt b) (c := Q.pt c) hb hc]
  change 0 < k * (Directions.edgeSlope P (a, c) - Directions.edgeSlope P (a, b)) at ht
  change 0 < k * (Directions.edgeSlope Q (a, c) - Directions.edgeSlope Q (a, b))
  rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hc) : k ≠ 0) with hk | hk
  · have hP : Directions.edgeSlope P (a, c) < Directions.edgeSlope P (a, b) := by
      by_contra! hle
      exact ht.not_ge (mul_nonpos_of_nonpos_of_nonneg hk.le (sub_nonneg.mpr hle))
    exact mul_pos_of_neg_of_neg hk (sub_neg.mpr (hStrict (a, c) (a, b) hac hab hP))
  · have hP : Directions.edgeSlope P (a, b) < Directions.edgeSlope P (a, c) :=
      sub_pos.mp ((mul_pos_iff_of_pos_left hk).mp ht)
    exact mul_pos hk (sub_pos.mpr (hStrict (a, b) (a, c) hab hac hP))

end ConvexLean.CrossingBound
