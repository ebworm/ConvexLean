import ConvexLean.DyadicWitnesses
import ConvexLean.TerrainTurns
import Mathlib.Data.Nat.Factorization.Basic

/-! The raised parabola used in the empty-representation lower bound. -/

namespace ConvexLean.DyadicWitnesses

noncomputable section

def powerPart (i : ℕ) : ℕ := 2 ^ i.factorization 2

def raise (i : ℕ) : ℝ := (powerPart i : ℝ) ^ 2 / 4096

def raisedPoint (i : ℕ) : Point := (i, (i : ℝ) ^ 2 + raise i)

def raisedTerrain : RaySearch.Terrain ℕ := ⟨raisedPoint, by
  intro a b hab
  change (a : ℝ) < (b : ℝ)
  exact_mod_cast (show a < b from hab)⟩

def correction (d : ℕ) : ℝ := raise d / d

private theorem powerPart_dvd {d : ℕ} (hd : 0 < d) : powerPart d ∣ d :=
  (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mpr le_rfl

private theorem nextPart_not_dvd {d : ℕ} (hd : 0 < d) :
    ¬ (2 ^ (d.factorization 2 + 1) ∣ d) := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hd.ne']
  omega

private theorem part_eq_of_dvd {x d : ℕ} (hx : 0 < x)
    (hD : powerPart d ∣ x) (hn : ¬ (2 ^ (d.factorization 2 + 1) ∣ x)) :
    powerPart x = powerPart d := by
  unfold powerPart at *
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hx.ne'] at hD hn
  congr 1
  omega

theorem powerPart_at_neighbors {d v : ℕ} (hd : 0 < d) (hv : d < v)
    (hDiv : 2 ^ (d.factorization 2 + 1) ∣ v) :
    powerPart (v - d) = powerPart d ∧ powerPart (v + d) = powerPart d := by
  have hSmall : powerPart d ∣ v := (pow_dvd_pow 2 (Nat.le_succ _)).trans hDiv
  have hD := powerPart_dvd hd
  constructor
  · apply part_eq_of_dvd (by omega) (Nat.dvd_sub hSmall hD)
    intro h
    have hDiff := Nat.dvd_sub hDiv h
    rw [show v - (v - d) = d by omega] at hDiff
    exact nextPart_not_dvd hd hDiff
  · apply part_eq_of_dvd (by omega) (dvd_add hSmall hD)
    intro h
    have hDiff := Nat.dvd_sub h hDiv
    rw [Nat.add_sub_cancel_left] at hDiff
    exact nextPart_not_dvd hd hDiff

private theorem nearby_powerParts {v k d : ℕ} (hV : v.factorization 2 = k + 6)
    (hd : 0 < d) (hNear : d ≤ 2 * 2 ^ k) :
    d < v ∧ powerPart (v - d) = powerPart d ∧ powerPart (v + d) = powerPart d := by
  have hv : 0 < v := by
    by_contra! h
    have : v = 0 := by omega
    subst v
    simp at hV
  have hv' : 2 ^ k * 64 ≤ v := by
    have h := Nat.le_of_dvd hv (powerPart_dvd hv)
    simpa only [powerPart, hV, Nat.pow_add, show 2 ^ 6 = 64 by decide] using h
  have hD := Nat.le_of_dvd hd (powerPart_dvd hd)
  have hSmall : d.factorization 2 ≤ k + 1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [Nat.pow_succ']
    exact hD.trans hNear
  have hDiv : 2 ^ (d.factorization 2 + 1) ∣ v := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hv.ne').mpr
    omega
  exact ⟨by omega, powerPart_at_neighbors hd (by omega) hDiv⟩

private theorem raise_at_center {v k : ℕ} (hV : v.factorization 2 = k + 6) :
    raise v = (2 ^ k : ℝ) ^ 2 := by
  unfold raise powerPart
  rw [hV, Nat.pow_add, Nat.cast_mul, Nat.cast_pow]
  norm_num <;> ring

theorem nearby_slopes {v k d : ℕ} (hV : v.factorization 2 = k + 6)
    (hd : 0 < d) (hNear : d ≤ 2 * 2 ^ k) :
    slope (raisedPoint (v - d)) (raisedPoint v) = (2 : ℝ) * v - score (2 ^ k) d (correction d) ∧
    slope (raisedPoint v) (raisedPoint (v + d)) = (2 : ℝ) * v + score (2 ^ k) d (correction d) := by
  obtain ⟨hv, hl, hr⟩ := nearby_powerParts hV hd hNear
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hl' : raise (v - d) = raise d := by simp [raise, hl]
  have hr' : raise (v + d) = raise d := by simp [raise, hr]
  constructor
  · simp only [slope, raisedPoint, Nat.cast_sub hv.le, hl', raise_at_center hV, score, phi, correction]
    have hGap : (v : ℝ) - (v - d) = d := by ring
    rw [hGap]
    field_simp [hdR] <;> ring
  · simp only [slope, raisedPoint, Nat.cast_add, hr', raise_at_center hV, score, phi, correction]
    have hGap : (v : ℝ) + d - v = d := by ring
    rw [hGap]
    field_simp [hdR] <;> ring

def IsRecord (k d : ℕ) : Prop :=
  ∀ j, 0 < j → j < d → score (2 ^ k) j (correction j) < score (2 ^ k) d (correction d)

theorem visible_to_right_iff_record {v k d : ℕ} (hV : v.factorization 2 = k + 6)
    (hd : 0 < d) (hNear : d ≤ 2 * 2 ^ k) :
    raisedTerrain.Visible v (v + d) ↔ IsRecord k d := by
  have hEnd := (nearby_slopes hV hd hNear).2
  constructor
  · intro h j hj hlt
    have hNear' := hlt.le.trans hNear
    have hSlope := h.2 (v + j) (by omega) (by omega)
    change slope (raisedPoint v) (raisedPoint (v + j)) < slope (raisedPoint v) (raisedPoint (v + d)) at hSlope
    rw [(nearby_slopes hV hj hNear').2, hEnd] at hSlope
    linarith
  · intro h
    refine ⟨by omega, ?_⟩
    intro w hw hEndW
    have hd' : 0 < w - v := by omega
    have hlt : w - v < d := by omega
    have he : v + (w - v) = w := by omega
    have hSlope := (nearby_slopes hV hd' (hlt.le.trans hNear)).2
    rw [he] at hSlope
    change slope (raisedPoint v) (raisedPoint w) < slope (raisedPoint v) (raisedPoint (v + d))
    rw [hSlope, hEnd]
    exact add_lt_add_right (h (w - v) hd' hlt) _

theorem visible_to_left_iff_record {v k d : ℕ} (hV : v.factorization 2 = k + 6)
    (hd : 0 < d) (hNear : d ≤ 2 * 2 ^ k) :
    raisedTerrain.Visible (v - d) v ↔ IsRecord k d := by
  have hv := (nearby_powerParts hV hd hNear).1
  have hEnd := (nearby_slopes hV hd hNear).1
  rw [raisedTerrain.visible_iff_right_slopes]
  constructor
  · intro h j hj hlt
    have hSlope := h.2 (v - j) (by omega) (by omega)
    change slope (raisedPoint (v - d)) (raisedPoint v) < slope (raisedPoint (v - j)) (raisedPoint v) at hSlope
    rw [hEnd, (nearby_slopes hV hj (hlt.le.trans hNear)).1] at hSlope
    linarith
  · intro h
    refine ⟨by omega, ?_⟩
    intro w hw hEndW
    have hd' : 0 < v - w := by omega
    have hlt : v - w < d := by omega
    have he : v - (v - w) = w := by omega
    have hSlope := (nearby_slopes hV hd' (hlt.le.trans hNear)).1
    rw [he] at hSlope
    change slope (raisedPoint (v - d)) (raisedPoint v) < slope (raisedPoint w) (raisedPoint v)
    rw [hEnd, hSlope]
    linarith only [h (v - w) hd' hlt]

theorem matched_visible_triangle {v k d e : ℕ} (hV : v.factorization 2 = k + 6)
    (hd : 0 < d) (he : 0 < e) (hNearD : d ≤ 2 * 2 ^ k) (hNearE : e ≤ 2 * 2 ^ k)
    (hD : IsRecord k d) (hE : IsRecord k e)
    (hTurn : 0 < score (2 ^ k) d (correction d) + score (2 ^ k) e (correction e)) :
    List.Pairwise raisedTerrain.Visible [v - d, v, v + e] := by
  have hAB := (visible_to_left_iff_record hV hd hNearD).mpr hD
  have hBC := (visible_to_right_iff_record hV he hNearE).mpr hE
  have hAC := raisedTerrain.visible_long_chord hAB hBC (by
    change slope (raisedPoint (v - d)) (raisedPoint v) < slope (raisedPoint v) (raisedPoint (v + e))
    rw [(nearby_slopes hV hd hNearD).1, (nearby_slopes hV he hNearE).2]
    linarith)
  simpa using And.intro (And.intro hAB hAC) hBC

theorem exchanged_triangle_clockwise {v k d e : ℕ} (hV : v.factorization 2 = k + 6)
    (hd : 0 < d) (he : 0 < e) (hNearD : d ≤ 2 * 2 ^ k) (hNearE : e ≤ 2 * 2 ^ k)
    (hTurn : score (2 ^ k) d (correction d) + score (2 ^ k) e (correction e) < 0) :
    orient (raisedPoint (v - d)) (raisedPoint v) (raisedPoint (v + e)) < 0 := by
  have hv := (nearby_powerParts hV hd hNearD).1
  have hL : (raisedPoint (v - d)).1 < (raisedPoint v).1 := raisedTerrain.x_strict (by omega)
  have hR : (raisedPoint v).1 < (raisedPoint (v + e)).1 := raisedTerrain.x_strict (by omega)
  rw [RaySearch.orient_eq_slope_difference hL hR, (nearby_slopes hV hd hNearD).1, (nearby_slopes hV he hNearE).2]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hL) (sub_pos.mpr hR)) (by linarith)

end
end ConvexLean.DyadicWitnesses
