import ConvexLean.ProjectionPolygon
import ConvexLean.PerturbTurns

/-! The separating arc in the cross-anchor empty-hexagon argument. -/

namespace ConvexLean.AnchorArc

noncomputable section

def point (m scale a : ℝ) : Point :=
  (scale * (a - a ^ 2 / (10 * m)), scale * (2 * a))

private theorem secantFactor_pos {m a b : ℝ} (hm : 0 < m) (hab : a ≤ b) (hB : b ≤ 2 * m) :
    0 < 1 - (a + b) / (10 * m) := by
  have hTen : 0 < 10 * m := by positivity
  rw [sub_pos, div_lt_iff₀ hTen]
  linarith

theorem x_order {m scale a b : ℝ} (hm : 0 < m) (hs : 0 < scale) (hab : a < b) (hB : b ≤ 2 * m) :
    (point m scale a).1 < (point m scale b).1 := by
  have hFactor := secantFactor_pos hm hab.le hB
  have hDiff : (point m scale b).1 - (point m scale a).1 =
      scale * ((b - a) * (1 - (a + b) / (10 * m))) := by
    unfold point
    field_simp <;> ring
  rw [← sub_pos, hDiff]
  exact mul_pos hs (mul_pos (sub_pos.mpr hab) hFactor)

theorem secant_slope {m scale a b : ℝ} (hm : 0 < m) (hs : 0 < scale) (hab : a < b) (hB : b ≤ 2 * m) :
    slope (point m scale a) (point m scale b) = 2 / (1 - (a + b) / (10 * m)) := by
  have hFactor := secantFactor_pos hm hab.le hB
  have hX := x_order hm hs hab hB
  unfold slope
  apply (div_eq_div_iff (sub_pos.mpr hX).ne' hFactor.ne').mpr
  unfold point
  field_simp <;> ring

theorem steep_secant {m scale a b : ℝ} (hm : 0 < m) (hs : 0 < scale) (hA : 0 ≤ a)
    (hab : a < b) (hB : b ≤ 2 * m) : 2 < slope (point m scale a) (point m scale b) := by
  rw [secant_slope hm hs hab hB, lt_div_iff₀ (secantFactor_pos hm hab.le hB)]
  have hPos : 0 < (a + b) / (10 * m) := div_pos (by linarith) (by positivity)
  linarith

theorem slope_increases {m scale a b c : ℝ} (hm : 0 < m) (hs : 0 < scale)
    (hab : a < b) (hbc : b < c) (hc : c ≤ 2 * m) :
    slope (point m scale a) (point m scale b) < slope (point m scale a) (point m scale c) := by
  rw [secant_slope hm hs hab (hbc.le.trans hc), secant_slope hm hs (hab.trans hbc) hc]
  apply div_lt_div_of_pos_left (by norm_num) (secantFactor_pos hm (hab.trans hbc).le hc)
  have hRatio : (a + b) / (10 * m) < (a + c) / (10 * m) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

private theorem left_turn_of_slopes {a b c : Point} (hab : a.1 < b.1) (hac : a.1 < c.1)
    (hSlope : slope a b < slope a c) : 0 < orient a b c := by
  rw [CrossingBound.orient_eq_slope_difference hab.ne' hac.ne']
  exact mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hac)) (sub_pos.mpr hSlope)

theorem intervening_arc_inside {m scale a b c : ℝ} {p : Point}
    (hm : 0 < m) (hs : 0 < scale) (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 2 * m)
    (hp : (point m scale c).1 < p.1) (hap : slope (point m scale a) p < 2)
    (hbp : slope (point m scale b) p < 2) :
    point m scale b ∈ interior (Projection.triangle (point m scale a) p (point m scale c)) := by
  let A := point m scale a
  let B := point m scale b
  let C := point m scale c
  have hAB : A.1 < B.1 := x_order hm hs hab (hbc.le.trans hc)
  have hBC : B.1 < C.1 := x_order hm hs hbc hc
  have hAC := hAB.trans hBC
  have hAP := hAC.trans hp
  have hBP := hBC.trans hp
  have hLong := steep_secant hm hs ha (hab.trans hbc) hc
  have hNear := steep_secant hm hs ha hab (hbc.le.trans hc)
  have hOther := steep_secant hm hs (ha.trans hab.le) hbc hc
  have hTri : 0 < orient A p C := left_turn_of_slopes hAP hAC (hap.trans hLong)
  refine (Projection.mem_interior_triangle_iff hTri).mpr ⟨left_turn_of_slopes hAP hAB (hap.trans hNear), ?_, ?_⟩
  · change 0 < orient p C B
    rw [orient_cycle p C B, orient_cycle C B p]
    exact left_turn_of_slopes hBP hBC (hbp.trans hOther)
  · change 0 < orient C A B
    rw [orient_cycle C A B]
    exact left_turn_of_slopes hAB hAC (slope_increases hm hs hab hbc hc)

theorem interior_triangle_forbids_empty {n : ℕ} {P : Input n} {S : Finset (Fin n)} {a b c w : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hw : P.pt w ∈ interior (Projection.triangle (P.pt a) (P.pt b) (P.pt c))) : ¬ IsEmptyHull P S := by
  intro h
  apply h w
  apply interior_mono _ hw
  apply convexHull_mono
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨a, ha, rfl⟩
  · exact ⟨b, hb, rfl⟩
  · exact ⟨c, hc, rfl⟩

end
end ConvexLean.AnchorArc
