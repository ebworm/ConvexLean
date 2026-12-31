import ConvexLean.PackingTheorems
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit forms of the packing factor and of the finite-mark corollary. -/

namespace ConvexLean.CrossingBound

variable {n m h D : ℕ} {P : Input n}

noncomputable def phi (w h : ℝ) : ℝ := Real.sqrt ((w / h) ^ 3) + w ^ 2 / h ^ 3

private theorem ratio_case_bound {w h M : ℝ} (hw : 0 < w) (hh : 0 < h) (hFit : h ≤ w) (hM : 0 ≤ M)
    (hs : h * M < 18 * w ∨ (M ≤ w ∧ h ^ 3 * M ^ 2 ≤ 5832 * w ^ 3) ∨
      (w < M ∧ h ^ 3 * M ≤ 5832 * w ^ 2)) : M ≤ 5832 * phi w h := by
  let x := w / h
  have hx : 0 < x := div_pos hw hh
  have hx₁ : 1 ≤ x := (le_div_iff₀ hh).mpr (by simpa using hFit)
  let k := Real.sqrt (x ^ 3)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k ^ 2 = x ^ 3 := Real.sq_sqrt (by positivity)
  have hr : 0 ≤ w ^ 2 / h ^ 3 := by positivity
  change M ≤ 5832 * (k + w ^ 2 / h ^ 3)
  rcases hs with hSmall | ⟨_, hMiddle⟩ | ⟨_, hLarge⟩
  · have hSqrt : x ≤ k := (sq_le_sq₀ hx.le hk).mp (calc
      x ^ 2 ≤ x ^ 2 * x := by simpa using mul_le_mul_of_nonneg_left hx₁ (sq_nonneg x)
      _ = k ^ 2 := by rw [hk2]; ring)
    have hDiv : M < 18 * x := by
      dsimp [x]
      rw [← mul_div_assoc]
      exact (lt_div_iff₀ hh).mpr (by simpa [mul_comm] using hSmall)
    linarith only [hDiv, hSqrt, hk, hr]
  · have hSquare : M ^ 2 ≤ 5832 * x ^ 3 := by
      dsimp [x]
      rw [div_pow, ← mul_div_assoc]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hMiddle)
    have hBM : M ≤ 5832 * k := (sq_le_sq₀ hM (by positivity)).mp (calc
      _ ≤ 5832 * x ^ 3 := hSquare
      _ ≤ (5832 : ℝ) ^ 2 * x ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (5832 * k) ^ 2 := by rw [mul_pow, hk2])
    linarith
  · have hDiv : M ≤ 5832 * (w ^ 2 / h ^ 3) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hLarge)
    linarith

theorem ChainFamily.length_lt_input (F : ChainFamily P m) (i : Fin m) : (F.edges i).length < n := by
  let vs := F.first i :: (F.edges i).map Prod.snd
  have hs : vs.Nodup := (F.increasing i).vertex_order.imp (fun h' => ne_of_apply_ne (fun z => (P.pt z).1) h'.ne)
  have hc := Finset.card_le_univ vs.toFinset
  rw [List.toFinset_card_of_nodup hs, Fintype.card_fin] at hc
  simpa [vs, Nat.succ_le_iff] using hc

/-- Lemma 7.2 with an explicit universal constant. -/
theorem ChainFamily.packing_ratio_bound (F : ChainFamily P m) (hm : 0 < m) (hD : 0 < D) (hh : 3 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h)
    (hDepth : F.GapDepthAtMost D) : (m : ℝ) / D ≤ 5832 * phi n h := by
  have hFit : h < n := by simpa only [hLength] using F.length_lt_input ⟨0, hm⟩
  have hh₀ : 0 < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact ratio_case_bound hn₀ hh₀ (by exact_mod_cast hFit.le) (by positivity)
    (F.packing_ratio_cases hm hD hh hx hLength hDepth)

/-- The two terms of the packing factor reduce to one when `n ≤ h^3`. -/
theorem phi_le_two_sqrt {w h : ℝ} (hw : 0 ≤ w) (hh : 0 < h) (hLarge : w ≤ h ^ 3) :
    phi w h ≤ 2 * Real.sqrt ((w / h) ^ 3) := by
  have ha : 0 ≤ w ^ 2 / h ^ 3 := by positivity
  have hb := Real.sqrt_nonneg ((w / h) ^ 3)
  have hB2 := Real.sq_sqrt (show 0 ≤ (w / h) ^ 3 by positivity)
  have hA2 : (w ^ 2 / h ^ 3) ^ 2 ≤ (w / h) ^ 3 := by
    rw [div_pow, div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      (w ^ 2) ^ 2 * h ^ 3 = w ^ 3 * h ^ 3 * w := by ring
      _ ≤ w ^ 3 * h ^ 3 * h ^ 3 := mul_le_mul_of_nonneg_left hLarge (by positivity)
      _ = _ := by ring
  have hLe := (sq_le_sq₀ ha hb).mp (hA2.trans_eq hB2.symm)
  unfold phi
  linarith

theorem ChainFamily.exists_eighth_mark_rpow (F : ChainFamily P n) (hn : 0 < n) (hh : 2 ≤ h)
    (hx : Function.Injective fun i => (P.pt i).1) (hLength : ∀ i, (F.edges i).length = h) :
    ∃ p t, GapMidpoint (pairSlopes P) t ∧
      (h : ℝ) / (8 * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ ((F.cover p t).card : ℝ) := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let u := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hU : 1 ≤ u := Real.one_le_rpow hn₁ (by norm_num)
  have hCube : (n : ℝ) = u ^ 3 := by
    change (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hn₁)]
    norm_num
  exact F.exists_eighth_mark hn hh hx hLength hU hCube

end ConvexLean.CrossingBound
