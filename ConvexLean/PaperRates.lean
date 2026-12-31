import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra for the stopping rules and operation exponents in Section 8.
The selection and per-mark test bounds are explicit inputs to this module. -/

noncomputable section

namespace ConvexLean.PaperRates

open scoped BigOperators

def selectBudget (n b d s t : ℝ) : ℝ :=
  n * d * s * t * b ^ 2 + n * d ^ 2 * b ^ 3

def marksBudget (n b d s t : ℝ) : ℝ :=
  (n * s / t + n * d / t ^ 2) * b

def shortTarget (n a c : ℝ) : ℝ := n ^ 2 * a * c ^ 5

theorem cubeRoot_spec {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : Nat) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem shortTarget_as_rpow {n b : ℝ} (hn : 0 < n) (hb : 0 ≤ b) :
    shortTarget n (n ^ (1 / 3 : ℝ)) (b ^ (1 / 3 : ℝ)) = n ^ (7 / 3 : ℝ) * b ^ (5 / 3 : ℝ) := by
  rw [shortTarget, ← Real.rpow_natCast, ← Real.rpow_add hn, ← Real.rpow_natCast, ← Real.rpow_mul hb]
  norm_num

theorem dyadic_sum_le (levels : Nat) :
    (∑ i ∈ Finset.range levels, (2 : Nat) ^ i) ≤ 2 ^ levels := by
  induction levels with
  | zero => simp
  | succ levels ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

/-- The natural load parameter is the ceiling of n divided by U. -/
def loadParameter (n U : Nat) : Nat := (n + U - 1) / U

theorem loadParameter_bounds {n U : Nat} (hU : 0 < U) (hun : U ≤ n) :
    n ≤ loadParameter n U * U ∧ loadParameter n U * U ≤ 2 * n := by
  have hsplit := Nat.div_add_mod (n + U - 1) U
  have hmod := Nat.mod_lt (n + U - 1) hU
  change U * loadParameter n U + (n + U - 1) % U = n + U - 1 at hsplit
  rw [Nat.mul_comm U] at hsplit
  omega

private theorem le_of_cube_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  by_contra! hlt
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hlt hy (by decide))

private theorem le_of_square_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra! hlt
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hlt hy (by decide))

theorem short_direct {n b U a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (han : a ^ 3 = n) (hcb : c ^ 3 = b)
    (hbranch : U ^ 3 ≤ 1024 * n * b ^ 2) :
    n ^ 2 * U * b ≤ 11 * shortTarget n a c := by
  have hu : U ≤ 11 * a * c ^ 2 := by
    apply le_of_cube_le (by positivity)
    calc
      U ^ 3 ≤ 1024 * n * b ^ 2 := hbranch
      _ ≤ 1331 * n * b ^ 2 := by rw [← han, ← hcb]; gcongr; norm_num
      _ = (11 * a * c ^ 2) ^ 3 := by rw [← han, ← hcb]; ring
  calc
    _ ≤ n ^ 2 * (11 * a * c ^ 2) * b := by
      rw [← hcb]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (by positivity)
    _ = _ := by rw [shortTarget, ← hcb]; ring

theorem packed_direct {n b U : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b)
    (hbranch : U ^ 2 ≤ 1024 * n * b) : n * U ^ 2 * b ≤ 1024 * (n ^ 2 * b ^ 2) := by
  calc
    _ ≤ n * (1024 * n * b) * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbranch hn) hb
    _ = _ := by ring

theorem packed_indirect_depth {n b U d : ℝ}
    (hn : 0 < n) (hU : 0 ≤ U) (hd : 0 ≤ d)
    (hdu : d * U ≤ 2 * n) (hbranch : 1024 * n * b < U ^ 2) :
    d ^ 2 * b ≤ n := by
  have hm := mul_le_mul_of_nonneg_left hbranch.le (sq_nonneg d)
  have hs : (d * U) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (mul_nonneg hd hU) hdu _
  have hh : (d ^ 2 * b) * (1024 * n) ≤ n * (1024 * n) := by
    calc
      _ = d ^ 2 * (1024 * n * b) := by ring
      _ ≤ d ^ 2 * U ^ 2 := hm
      _ = (d * U) ^ 2 := by ring
      _ ≤ (2 * n) ^ 2 := hs
      _ ≤ n * (1024 * n) := by nlinarith only [sq_nonneg n]
  exact (mul_le_mul_iff_of_pos_right (by positivity : 0 < 1024 * n)).mp hh

private theorem short_indirect_depth {n b U d a c : ℝ} (hn : 0 < n) (hU : 0 ≤ U)
    (hd : 0 ≤ d) (han : a ^ 3 = n) (hcb : c ^ 3 = b)
    (hdu : d * U ≤ 2 * n) (hbranch : 1024 * n * b ^ 2 < U ^ 3) :
    d * c ^ 2 ≤ a ^ 2 := by
  apply le_of_cube_le (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hbranch.le (by positivity : 0 ≤ d ^ 3)
  have hs := pow_le_pow_left₀ (mul_nonneg hd hU) hdu 3
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < 1024 * n)).mp
  calc
    _ = d ^ 3 * (1024 * n * b ^ 2) := by rw [← hcb]; ring
    _ ≤ d ^ 3 * U ^ 3 := hm
    _ = (d * U) ^ 3 := by ring
    _ ≤ (2 * n) ^ 3 := hs
    _ ≤ 1024 * n ^ 3 := by
      rw [mul_pow]
      gcongr
      norm_num
    _ = (a ^ 2) ^ 3 * (1024 * n) := by rw [← han]; ring

theorem short_stopping {U t : ℝ} (hchosen : 8 * t ≤ U) (hnext : U < 8 * (2 * t)) :
    U / 16 ≤ t ∧ t ≤ U := by constructor <;> linarith

theorem packed_stopping {U d s t : ℝ} (hU : 0 ≤ U) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hsp : s ^ 2 = d) (hchosen : 64 * d * t ^ 2 ≤ U ^ 2)
    (hnext : U ^ 2 < 64 * d * (2 * t) ^ 2) :
    s * t ≤ U ∧ U ≤ 16 * s * t := by
  constructor
  · apply le_of_square_le hU
    rw [← hsp] at hchosen
    nlinarith only [hchosen, sq_nonneg (s * t)]
  · apply le_of_square_le (by positivity)
    rw [← hsp] at hnext
    nlinarith only [hnext]

theorem packed_marks_rate {n b U d s t : ℝ}
    (hn : 0 < n) (hb : 1 ≤ b) (hU : 0 < U) (ht : 0 < t) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hsd : s ^ 2 = d) (hdu : n ≤ d * U) (hdu' : d * U ≤ 2 * n)
    (hbranch : 1024 * n * b < U ^ 2) (htlo : U ≤ 16 * s * t) :
    marksBudget n b d s t ≤ 272 * (d ^ 2 * b) := by
  have hnd : n / U ≤ d := (div_le_iff₀ hU).mpr hdu
  have hdU : d / U ≤ 1 := by
    have hsmall : d * U ≤ U ^ 2 := by
      have hx : 1024 * n ≤ 1024 * n * b := by
        simpa using mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1024 * n)
      linarith only [hdu', hbranch, hx, hn]
    have hd' : d ≤ U := (mul_le_mul_iff_of_pos_right hU).mp (by simpa [pow_two] using hsmall)
    exact (div_le_iff₀ hU).mpr (by simpa using hd')
  have hRatio : U / t ≤ 16 * s := (div_le_iff₀ ht).mpr htlo
  have hRatioSq : (U / t) ^ 2 ≤ (16 * s) ^ 2 := pow_le_pow_left₀ (by positivity) hRatio 2
  have hfirst : (n / U) * s * (U / t) ≤ 16 * d ^ 2 := by
    calc
      _ ≤ ((n / U) * s) * (16 * s) := mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = (16 * d) * (n / U) := by rw [← hsd]; ring
      _ ≤ (16 * d) * d := mul_le_mul_of_nonneg_left hnd (by positivity)
      _ = _ := by ring
  have hsecond : (n / U) * (d / U) * (U / t) ^ 2 ≤ 256 * d ^ 2 := by
    calc
      _ ≤ ((n / U) * (d / U)) * (16 * s) ^ 2 := mul_le_mul_of_nonneg_left hRatioSq (by positivity)
      _ ≤ (d * 1) * (16 * s) ^ 2 := by
        have hProd := mul_le_mul hnd hdU (by positivity : 0 ≤ d / U) hd
        exact mul_le_mul_of_nonneg_right hProd (sq_nonneg _)
      _ = _ := by rw [← hsd]; ring
  rw [marksBudget]
  calc
    _ = ((n / U) * s * (U / t) + (n / U) * (d / U) * (U / t) ^ 2) * b := by field_simp
    _ ≤ (16 * d ^ 2 + 256 * d ^ 2) * b := mul_le_mul_of_nonneg_right (add_le_add hfirst hsecond) (by linarith)
    _ = _ := by ring

theorem short_selection_rates {n b U d a c s t : ℝ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hU : 0 < U) (ht : 0 < t) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 ≤ s) (han : a ^ 3 = n) (hcb : c ^ 3 = b)
    (hsd : s ^ 2 = d) (hdu : n ≤ d * U) (hdu' : d * U ≤ 2 * n)
    (hbranch : 1024 * n * b ^ 2 < U ^ 3) (htlo : U / 16 ≤ t) (hthi : t ≤ U) :
    n ^ 2 * b + selectBudget n b d s t + marksBudget n b d s t * (n * U * b)
      ≤ 276 * shortTarget n a c := by
  have hp : d * c ^ 2 ≤ a ^ 2 :=
    short_indirect_depth (lt_of_lt_of_le zero_lt_one hn) hU.le hd han hcb hdu' hbranch
  have hs' : s * c ≤ a := by
    apply le_of_square_le ha
    simpa [mul_pow, hsd] using hp
  have ha1 : 1 ≤ a := le_of_cube_le ha (by simpa [han] using hn)
  have hc1 : 1 ≤ c := le_of_cube_le hc (by simpa [hcb] using hb)
  have hroot : n ^ 2 * s * b ^ 2 ≤ shortTarget n a c := by
    rw [shortTarget, ← hcb]
    calc
      _ = (n ^ 2 * c ^ 5) * (s * c) := by ring
      _ ≤ (n ^ 2 * c ^ 5) * a := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = _ := by ring
  have hpower : n * d ^ 2 * b ^ 3 ≤ shortTarget n a c := by
    have hp' := pow_le_pow_left₀ (by positivity : 0 ≤ d * c ^ 2) hp 2
    rw [shortTarget, ← hcb]
    calc
      _ = (n * c ^ 5) * (d * c ^ 2) ^ 2 := by ring
      _ ≤ (n * c ^ 5) * (a ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = _ := by rw [← han]; ring
  have hinit : n ^ 2 * b ≤ shortTarget n a c := by
    rw [shortTarget, ← hcb]
    calc
      _ ≤ n ^ 2 * c ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1 (by decide)) (sq_nonneg _)
      _ = (n ^ 2 * c ^ 5) * 1 := by ring
      _ ≤ (n ^ 2 * c ^ 5) * a := mul_le_mul_of_nonneg_left ha1 (by positivity)
      _ = _ := by ring
  have hSelect : n * d * s * t * b ^ 2 ≤ 2 * (n ^ 2 * s * b ^ 2) := by
    calc
      _ ≤ n * d * s * U * b ^ 2 := by gcongr
      _ = (n * s * b ^ 2) * (d * U) := by ring
      _ ≤ (n * s * b ^ 2) * (2 * n) := mul_le_mul_of_nonneg_left hdu' (by positivity)
      _ = _ := by ring
  have hRatio : U / t ≤ 16 := (div_le_iff₀ ht).mpr (by linarith)
  have hRatSq : (U / t) ^ 2 ≤ 16 ^ 2 := pow_le_pow_left₀ (by positivity) hRatio 2
  have hinvU : n / U ≤ d := (div_le_iff₀ hU).mpr hdu
  have hTerm : n ^ 2 * d * b ^ 2 / U ≤ n * d ^ 2 * b ^ 3 := by
    calc
      _ = n * d * b ^ 2 * (n / U) := by ring
      _ ≤ n * d * b ^ 2 * d := mul_le_mul_of_nonneg_left hinvU (by positivity)
      _ = n * d ^ 2 * b ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (by positivity)
  have hTests : marksBudget n b d s t * (n * U * b) ≤
      16 * (n ^ 2 * s * b ^ 2) + 256 * (n * d ^ 2 * b ^ 3) := by
    rw [marksBudget]
    calc
      _ = (n ^ 2 * s * b ^ 2) * (U / t) + (n ^ 2 * d * b ^ 2 / U) * (U / t) ^ 2 := by
        field_simp
      _ ≤ (n ^ 2 * s * b ^ 2) * 16 + (n ^ 2 * d * b ^ 2 / U) * 16 ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hRatio (by positivity))
          (mul_le_mul_of_nonneg_left hRatSq (by positivity))
      _ ≤ _ := by
        rw [mul_comm (n ^ 2 * s * b ^ 2), mul_comm (n ^ 2 * d * b ^ 2 / U)]
        apply add_le_add (le_refl _)
        norm_num
        exact hTerm
  unfold selectBudget
  linarith only [hTests, hSelect, hroot, hpower, hinit]

theorem packed_selection_rates {n b U d s t : ℝ}
    (hn : 0 < n) (hb : 1 ≤ b) (hU : 0 < U) (ht : 0 < t) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hsd : s ^ 2 = d) (hdu : d * U ≤ 2 * n) (hbranch : 1024 * n * b < U ^ 2)
    (htlo : U ≤ 16 * s * t) (hthi : s * t ≤ U) :
    n ^ 2 * b + selectBudget n b d s t + marksBudget n b d s t * (U ^ 2 * b)
      ≤ 292 * (n ^ 2 * b ^ 2) := by
  have hdepth := packed_indirect_depth hn hU.le hd hdu hbranch
  have hinit : n ^ 2 * b ≤ n ^ 2 * b ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide : 1 ≤ 2)) (sq_nonneg n)
  have hdepthCost : n * d ^ 2 * b ^ 3 ≤ n ^ 2 * b ^ 2 := by
    calc
      _ = (n * b ^ 2) * (d ^ 2 * b) := by ring
      _ ≤ (n * b ^ 2) * n := mul_le_mul_of_nonneg_left hdepth (by positivity)
      _ = _ := by ring
  have hsel : n * d * s * t * b ^ 2 ≤ 2 * (n ^ 2 * b ^ 2) := by
    calc
      _ = n * d * b ^ 2 * (s * t) := by ring
      _ ≤ n * d * b ^ 2 * U := mul_le_mul_of_nonneg_left hthi (by positivity)
      _ = n * b ^ 2 * (d * U) := by ring
      _ ≤ n * b ^ 2 * (2 * n) := mul_le_mul_of_nonneg_left hdu (by positivity)
      _ = _ := by ring
  have hRatio : U / t ≤ 16 * s := (div_le_iff₀ ht).mpr htlo
  have hRatioSq : (U / t) ^ 2 ≤ (16 * s) ^ 2 := pow_le_pow_left₀ (by positivity) hRatio 2
  have h1 : (n * s * U * b ^ 2) * (16 * s) ≤ 32 * (n ^ 2 * b ^ 2) := by
    calc
      _ = (16 * n * b ^ 2) * (d * U) := by rw [← hsd]; ring
      _ ≤ (16 * n * b ^ 2) * (2 * n) := mul_le_mul_of_nonneg_left hdu (by positivity)
      _ = _ := by ring
  have h2 : (n * d * b ^ 2) * (16 * s) ^ 2 ≤ 256 * (n ^ 2 * b ^ 2) := by
    have hDb : d ^ 2 ≤ n := (show d ^ 2 ≤ d ^ 2 * b by
      simpa using mul_le_mul_of_nonneg_left hb (sq_nonneg d)).trans hdepth
    calc
      _ = (256 * n * b ^ 2) * d ^ 2 := by rw [← hsd]; ring
      _ ≤ (256 * n * b ^ 2) * n := mul_le_mul_of_nonneg_left hDb (by positivity)
      _ = _ := by ring
  have hTests : marksBudget n b d s t * (U ^ 2 * b) ≤ 288 * (n ^ 2 * b ^ 2) := by
    rw [marksBudget]
    calc
      _ = (n * s * U * b ^ 2) * (U / t) + (n * d * b ^ 2) * (U / t) ^ 2 := by field_simp
      _ ≤ (n * s * U * b ^ 2) * (16 * s) + (n * d * b ^ 2) * (16 * s) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hRatio (by positivity))
          (mul_le_mul_of_nonneg_left hRatioSq (by positivity))
      _ ≤ _ := by linarith only [h1, h2]
  unfold selectBudget
  linarith only [hinit, hdepthCost, hsel, hTests]

end ConvexLean.PaperRates
