import ConvexLean.RaySearch

/-! Strict record slopes and three-vertex visibility in a terrain. -/

namespace ConvexLean.RaySearch

private theorem slope_mul_span {a b : Point} (h : a.1 < b.1) :
    slope a b * (b.1 - a.1) = b.2 - a.2 := by
  unfold slope
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')

theorem height_from_right {a b : Point} (h : a.1 < b.1) (x : ℝ) :
    height a b x = b.2 - slope a b * (b.1 - x) := by
  unfold height
  linear_combination slope_mul_span h

theorem orient_eq_slope_difference {a b c : Point} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    orient a b c = (b.1 - a.1) * (c.1 - b.1) * (slope b c - slope a b) := by
  unfold orient
  linear_combination -(b.1 - a.1) * slope_mul_span hbc + (c.1 - b.1) * slope_mul_span hab

theorem Terrain.visible_iff_right_slopes {V : Type*} [LinearOrder V] (T : Terrain V) {a b : V} :
    T.Visible a b ↔ a < b ∧ ∀ w, a < w → w < b → slope (T.pt a) (T.pt b) < slope (T.pt w) (T.pt b) := by
  rw [T.visible_iff_chord]
  apply and_congr_right
  intro hab
  apply forall_congr'
  intro w
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro hwb
  rw [height_from_right (T.x_strict hab)]
  have hW : (T.pt w).2 = (T.pt b).2 - slope (T.pt w) (T.pt b) * ((T.pt b).1 - (T.pt w).1) := by
    linarith only [slope_mul_span (T.x_strict hwb)]
  rw [hW, sub_lt_sub_iff_left, mul_lt_mul_iff_of_pos_right (sub_pos.mpr (T.x_strict hwb))]

/-- When the two neighboring segments are visible, a strict left turn
    puts the long chord strictly above them. -/
theorem Terrain.visible_long_chord {V : Type*} [LinearOrder V] (T : Terrain V) {a b c : V}
    (hab : T.Visible a b) (hbc : T.Visible b c)
    (hTurn : slope (T.pt a) (T.pt b) < slope (T.pt b) (T.pt c)) : T.Visible a c := by
  let A := T.pt a
  let B := T.pt b
  let C := T.pt c
  have hAB : A.1 < B.1 := T.x_strict hab.1
  have hBC : B.1 < C.1 := T.x_strict hbc.1
  have hAC := hAB.trans hBC
  have hSplits : slope A C * (C.1 - A.1) =
      slope A B * (B.1 - A.1) + slope B C * (C.1 - B.1) := by
    rw [slope_mul_span hAC, slope_mul_span hAB, slope_mul_span hBC]
    ring
  have hLow : slope A B < slope A C := by
    apply (mul_lt_mul_iff_of_pos_right (sub_pos.mpr hAC)).mp
    calc
      _ = slope A B * (B.1 - A.1) + slope A B * (C.1 - B.1) := by ring
      _ < slope A B * (B.1 - A.1) + slope B C * (C.1 - B.1) :=
        add_lt_add_right (mul_lt_mul_of_pos_right hTurn (sub_pos.mpr hBC)) _
      _ = _ := hSplits.symm
  have hHigh : slope A C < slope B C := by
    apply (mul_lt_mul_iff_of_pos_right (sub_pos.mpr hAC)).mp
    calc
      _ = slope A B * (B.1 - A.1) + slope B C * (C.1 - B.1) := hSplits
      _ < slope B C * (B.1 - A.1) + slope B C * (C.1 - B.1) :=
        add_lt_add_left (mul_lt_mul_of_pos_right hTurn (sub_pos.mpr hAB)) _
      _ = _ := by ring
  apply T.visible_iff_chord.mpr ⟨hab.1.trans hbc.1, ?_⟩
  intro w haw hwc
  rcases lt_trichotomy w b with hLeft | rfl | hRight
  · have hSmall := (T.visible_iff_chord.mp hab).2 w haw hLeft
    apply hSmall.trans
    change height A B (T.pt w).1 < height A C (T.pt w).1
    unfold height
    exact add_lt_add_right (mul_lt_mul_of_pos_right hLow (sub_pos.mpr (T.x_strict haw))) _
  · change B.2 < height A C B.1
    have hAtB : height A B B.1 = B.2 := by rw [height_from_right hAB, sub_self, mul_zero, sub_zero]
    rw [← hAtB]
    unfold height
    exact add_lt_add_right (mul_lt_mul_of_pos_right hLow (sub_pos.mpr hAB)) _
  · have hSmall := (T.visible_iff_chord.mp hbc).2 w hRight hwc
    apply hSmall.trans
    change height B C (T.pt w).1 < height A C (T.pt w).1
    rw [height_from_right hBC, height_from_right hAC, sub_lt_sub_iff_left]
    exact mul_lt_mul_of_pos_right hHigh (sub_pos.mpr (T.x_strict hwc))

end ConvexLean.RaySearch
