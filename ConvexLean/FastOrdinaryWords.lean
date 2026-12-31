import ConvexLean.FastOrdinaryRuntime
import ConvexLean.ShortWordBridge

/-! Word bounds for the coordinate comparisons and operation counters. -/

namespace ConvexLean.FastOrdinary

noncomputable section

open StartWindows (wordBits wordBits_pos wordBits_bound)
open GeometricWordSize (Coordinates Operand)

variable {n : ℕ}

def comparisonBits (n degree : ℕ) : ℕ := 2 * ((wordBits n * degree + 2) * 2 ^ 16)

theorem short_integer_comparisons (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hn : 0 < n) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ) ^ degree) (hy : ∀ i, |y i| ≤ (n : ℤ) ^ degree) :
    ∃ d : Coordinates n, d.Realizes P ∧ ∀ a b : Operand n,
      let ra := a.formula.eval d.fraction
      let rb := b.formula.eval d.fraction
      (GeometricWordSize.compareRun d a b).steps ≤ 1179640 ∧
      ((GeometricWordSize.compareRun d a b).out = true ↔ a.formula.value d < b.formula.value d) ∧
      |ra.num * rb.den| ≤ (2 : ℤ) ^ comparisonBits n degree ∧
      |rb.num * ra.den| ≤ (2 : ℤ) ^ comparisonBits n degree := by
  have hN := wordBits_bound n
  have hBits : n ≤ 2 ^ wordBits n := by omega
  obtain ⟨d, hd, hWords⟩ := GeometricWordSize.polynomial_coordinate_words P x y degree (wordBits n) hn hBits hxy hx hy
  refine ⟨d, hd, ?_⟩
  intro a b
  obtain ⟨_, _, ha, hb⟩ := hWords a b
  exact ⟨GeometricWordSize.compareRun_steps d a b, GeometricWordSize.compareRun_spec d a b, ha, hb⟩

theorem short_operation_counter (P : Input n) :
    (run P .shortWords).steps ≤ 2 ^ (5 * wordBits n + 103) := by
  let b := wordBits n
  have hb : 0 < b := wordBits_pos n
  have hn : n + 1 ≤ 2 ^ (b + 1) := by
    have hh := wordBits_bound n
    change 2 * n ≤ 2 ^ b at hh
    have hp : 0 < 2 ^ b := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  have hl : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
  have hnR : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hn
  have hbR : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hl
  have hnPow : ((n + 1 : ℕ) : ℝ) ^ (7 / 3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n + 1 by omega)) (by norm_num)
  have hbPow : (b : ℝ) ^ (5 / 3 : ℝ) ≤ (b : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num)
  have hRate : ShortStarts.paperRate (n + 1) b ≤ (2 : ℝ) ^ (5 * b + 3) := by
    unfold ShortStarts.paperRate
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (b : ℝ) ^ 2 := mul_le_mul hnPow hbPow (by positivity) (by positivity)
      _ ≤ ((2 : ℝ) ^ (b + 1)) ^ 3 * ((2 : ℝ) ^ b) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hnR _) (pow_le_pow_left₀ (by positivity) hbR _)
          (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1 <;> omega
  have hC : (22107600 * selectionFactor + 3500) ≤ (2 : ℝ) ^ 100 := by norm_num [selectionFactor]
  have hBound : ((run P .shortWords).steps : ℝ) ≤ (2 : ℝ) ^ (5 * b + 103) := by
    calc
      _ ≤ (22107600 * selectionFactor + 3500) * ShortStarts.paperRate (n + 1) b := run_short_steps P
      _ ≤ (2 : ℝ) ^ 100 * (2 : ℝ) ^ (5 * b + 3) :=
        mul_le_mul hC hRate (by unfold ShortStarts.paperRate; positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1 <;> omega
  exact_mod_cast hBound

end
end ConvexLean.FastOrdinary
