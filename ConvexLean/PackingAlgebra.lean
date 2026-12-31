import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic combination of the weighted crossing bounds in Lemma 7.2. -/

namespace ConvexLean.PackingAlgebra

theorem cubic_forcing {w E C : ℝ} (hw : 0 < w) (hSize : 6 * w ≤ E)
    (hPlanar : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ρ ^ 2 * E ≤ 3 * ρ * w + ρ ^ 4 * C) :
    E ^ 3 ≤ 72 * w ^ 2 * C := by
  have hE : 0 < E := (by positivity : 0 < 6 * w).trans_le hSize
  let ρ := 6 * w / E
  have hp : 0 < ρ := div_pos (by positivity) hE
  have hp₁ : ρ ≤ 1 := (div_le_iff₀ hE).mpr (by simpa using hSize)
  have hpE : ρ * E = 6 * w := div_mul_cancel₀ _ hE.ne'
  have h := hPlanar ρ hp.le hp₁
  have heq : ρ ^ 2 * E = 6 * ρ * w := by linear_combination ρ * hpE
  have hMul : ρ * (3 * w) ≤ ρ * (ρ ^ 3 * C) := by rw [heq] at h; linarith
  have hLower : 3 * w ≤ ρ ^ 3 * C := (mul_le_mul_iff_of_pos_left hp).mp hMul
  have hs : (3 * w) * E ^ 3 ≤ (3 * w) * (72 * w ^ 2 * C) := calc
    _ ≤ (ρ ^ 3 * C) * E ^ 3 := mul_le_mul_of_nonneg_right hLower (pow_nonneg hE.le 3)
    _ = (ρ * E) ^ 3 * C := by ring
    _ = _ := by rw [hpE]; ring
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 3 * w)).mp hs

/-- Explicit versions of the three cases at the end of Lemma 7.2. -/
theorem packing_cases {w h M E C : ℝ} (hw : 0 < w) (hh : 3 ≤ h) (hM : 0 < M)
    (hEdge : E = (h - 2) * M) (hCross : C ≤ (w + 2 * M) * M)
    (hPlanar : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ρ ^ 2 * E ≤ 3 * ρ * w + ρ ^ 4 * C) :
    h * M < 18 * w ∨ (M ≤ w ∧ h ^ 3 * M ^ 2 ≤ 5832 * w ^ 3) ∨
      (w < M ∧ h ^ 3 * M ≤ 5832 * w ^ 2) := by
  have hHM : h * M ≤ 3 * E := by rw [hEdge]; nlinarith [mul_nonneg (show 0 ≤ h - 3 by linarith) hM.le]
  rcases lt_or_ge E (6 * w) with hSmall | hLarge
  · exact Or.inl (hHM.trans_lt (by linarith))
  right
  have hForce := cubic_forcing hw hLarge hPlanar
  have hBound : h ^ 3 * M ^ 3 ≤ 1944 * w ^ 2 * (w + 2 * M) * M := calc
    _ = (h * M) ^ 3 := by ring
    _ ≤ (3 * E) ^ 3 := pow_le_pow_left₀ (by positivity) hHM 3
    _ = 27 * E ^ 3 := by ring
    _ ≤ 27 * (72 * w ^ 2 * C) := mul_le_mul_of_nonneg_left hForce (by norm_num)
    _ = 1944 * w ^ 2 * C := by ring
    _ ≤ (1944 * w ^ 2) * ((w + 2 * M) * M) := mul_le_mul_of_nonneg_left hCross (by positivity)
    _ = _ := by ring
  have hCancel : h ^ 3 * M ^ 2 ≤ 1944 * w ^ 2 * (w + 2 * M) :=
    (mul_le_mul_iff_of_pos_right hM).mp (by simpa only [pow_succ M 2, mul_assoc] using hBound)
  rcases le_or_gt M w with hLe | hGt
  · refine Or.inl ⟨hLe, hCancel.trans ?_⟩
    calc
      _ ≤ 1944 * w ^ 2 * (3 * w) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · refine Or.inr ⟨hGt, (mul_le_mul_iff_of_pos_right hM).mp ?_⟩
    calc
      _ = h ^ 3 * M ^ 2 := by ring
      _ ≤ _ := hCancel
      _ ≤ 1944 * w ^ 2 * (3 * M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

/-- The constant eight in Corollary 7.3, once the common-support count is available. -/
theorem direct_bound {w u h D E C : ℝ} (hu : 1 ≤ u) (hw : w = u ^ 3) (hD : 1 ≤ D)
    (hEdge : 2 < h → E = (h - 2) * (w / D)) (hCross : C ≤ (w + 2 * (w / D)) * (w / D))
    (hPlanar : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ρ ^ 2 * E ≤ 3 * ρ * w + ρ ^ 4 * C) :
    h ≤ 8 * D * u := by
  have hu₀ : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hw₀ : 0 < w := by rw [hw]; positivity
  have hDu : 1 ≤ D * u := by simpa using mul_le_mul hD hu zero_le_one hD₀.le
  rcases le_or_gt h 2 with hShort | hLong
  · linarith
  have hM : w / D ≤ w := (div_le_iff₀ hD₀).mpr (by simpa using mul_le_mul_of_nonneg_left hD hw₀.le)
  have hC : C ≤ 3 * w ^ 2 := calc
    _ ≤ _ := hCross
    _ ≤ (3 * w) * w := mul_le_mul (by linarith) hM (by positivity) (by positivity)
    _ = _ := by ring
  have hpBound := hPlanar (1 / u) (by positivity) ((div_le_iff₀ hu₀).mpr (by simpa using hu))
  have hb := mul_le_mul_of_nonneg_right hpBound (by positivity : 0 ≤ u ^ 4)
  have heL : (1 / u) ^ 2 * E * u ^ 4 = u ^ 2 * E := by field_simp [hu₀.ne']
  have heR : (3 * (1 / u) * w + (1 / u) ^ 4 * C) * u ^ 4 = 3 * w * u ^ 3 + C := by
    field_simp [hu₀.ne']
  rw [heL, heR, ← hw] at hb
  have hE : E ≤ 6 * u * w := (mul_le_mul_iff_of_pos_left (by positivity : 0 < u ^ 2)).mp (calc
    _ ≤ 6 * w ^ 2 := by linarith
    _ = _ := by rw [hw]; ring)
  rw [hEdge hLong] at hE
  have hCancel : h - 2 ≤ 6 * u * D := (mul_le_mul_iff_of_pos_right hw₀).mp (calc
    _ = ((h - 2) * (w / D)) * D := by field_simp [hD₀.ne']
    _ ≤ (6 * u * w) * D := mul_le_mul_of_nonneg_right hE hD₀.le
    _ = _ := by ring)
  nlinarith only [hCancel, hDu]

end ConvexLean.PackingAlgebra
