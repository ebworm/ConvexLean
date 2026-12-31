import ConvexLean.RaisedCorrectionSum

/-! Matched left and right distances, including rounding and forbidden swaps. -/

namespace ConvexLean.DyadicWitnesses

noncomputable section

abbrev Choice (k : ℕ) := Fin (2 ^ k / 16 + 1)

def leftDistance (k : ℕ) (j : Choice k) : ℕ := 2 ^ k + 8 * j.val

def rightDistance (k : ℕ) (j : Choice k) : ℕ :=
  ⌈((2 : ℝ) ^ k) ^ 2 / (leftDistance k j : ℝ)⌉₊

theorem left_injective (k : ℕ) : Function.Injective (leftDistance k) := by
  intro i j he
  apply Fin.ext
  unfold leftDistance at he
  omega

theorem left_bounds (k : ℕ) (j : Choice k) :
    0 < leftDistance k j ∧ (2 : ℝ) ^ k ≤ (leftDistance k j : ℝ) ∧
      (leftDistance k j : ℝ) ≤ 3 * (2 : ℝ) ^ k / 2 := by
  have hJ := Nat.le_of_lt_succ j.isLt
  have hMul : 16 * j.val ≤ 2 ^ k := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < (16 : ℕ))).mp hJ
  have hPos : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
  have hLow : 2 ^ k ≤ leftDistance k j := by unfold leftDistance; omega
  have hTop : 2 * leftDistance k j ≤ 3 * 2 ^ k := by unfold leftDistance; omega
  refine ⟨hPos.trans_le hLow, by exact_mod_cast hLow, ?_⟩
  have hTopR : (2 : ℝ) * leftDistance k j ≤ 3 * (2 : ℝ) ^ k := by exact_mod_cast hTop
  linarith

theorem right_rounding (k : ℕ) (j : Choice k) :
    ((2 : ℝ) ^ k) ^ 2 / (leftDistance k j : ℝ) ≤ (rightDistance k j : ℝ) ∧
      (rightDistance k j : ℝ) < ((2 : ℝ) ^ k) ^ 2 / (leftDistance k j : ℝ) + 1 := by
  unfold rightDistance
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem right_bounds (k : ℕ) (j : Choice k) : 0 < rightDistance k j ∧ rightDistance k j ≤ 2 ^ k := by
  obtain ⟨hd, hLow, hHigh⟩ := left_bounds k j
  have hD : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨hLower, hUpper⟩ := reciprocal_range hD hLow hHigh
  have hR : (0 : ℝ) < (rightDistance k j : ℝ) := by
    have h := (right_rounding k j).1
    linarith
  refine ⟨by exact_mod_cast hR, ?_⟩
  unfold rightDistance
  exact Nat.ceil_le.mpr (by exact_mod_cast hUpper)

theorem left_near (k : ℕ) (j : Choice k) : leftDistance k j ≤ 2 * 2 ^ k := by
  have h := (left_bounds k j).2.2
  have hD : 0 ≤ (2 : ℝ) ^ k := by positivity
  have hl : (leftDistance k j : ℝ) ≤ 2 * (2 : ℝ) ^ k := by linarith
  exact_mod_cast hl

theorem right_near (k : ℕ) (j : Choice k) : rightDistance k j ≤ 2 * 2 ^ k := by
  have h := (right_bounds k j).2
  omega

private theorem left_step {k : ℕ} {i j : Choice k} (h : i < j) :
    (leftDistance k i : ℝ) + 8 ≤ (leftDistance k j : ℝ) := by
  have hN : leftDistance k i + 8 ≤ leftDistance k j := by
    have h' : i.val < j.val := h
    unfold leftDistance
    omega
  exact_mod_cast hN

theorem right_injective (k : ℕ) : Function.Injective (rightDistance k) := by
  intro i j hEq
  have hStrict {i j : Choice k} (h : i < j) : rightDistance k j < rightDistance k i := by
    have hGap := separated_reciprocals (by positivity : (0 : ℝ) < 2 ^ k)
      (left_bounds k i).2.1 (left_bounds k j).2.2 (left_step h)
    have hi := (right_rounding k i).1
    have hj := (right_rounding k j).2
    have hR : (rightDistance k j : ℝ) < (rightDistance k i : ℝ) := by linarith
    exact_mod_cast hR
  rcases lt_trichotomy i j with hl | he | hg
  · exact ((hStrict hl).ne hEq.symm).elim
  · exact he
  · exact ((hStrict hg).ne hEq).elim

private theorem correction_pos {d : ℕ} (hd : 0 < d) : 0 < correction d := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold correction raise powerPart
  positivity

theorem pairing_turn_positive (k : ℕ) (j : Choice k) :
    0 < score (2 ^ k) (leftDistance k j) (correction (leftDistance k j)) +
      score (2 ^ k) (rightDistance k j) (correction (rightDistance k j)) := by
  apply matched_turn_positive (by positivity)
  · exact_mod_cast (left_bounds k j).1
  · exact (right_rounding k j).1
  · exact correction_pos (left_bounds k j).1
  · exact (correction_pos (right_bounds k j).1).le

theorem exchanged_pair_turn_negative {k : ℕ} {i j : Choice k} (h : i < j)
    (hi : correction (leftDistance k i) ≤ 1) (hj : correction (rightDistance k j) ≤ 1) :
    score (2 ^ k) (leftDistance k i) (correction (leftDistance k i)) +
      score (2 ^ k) (rightDistance k j) (correction (rightDistance k j)) < 0 :=
  exchanged_turn_negative (by positivity) (left_bounds k i).2.1 (left_bounds k j).2.2 (left_step h)
    (right_rounding k j).1 (right_rounding k j).2 hi hj

end
end ConvexLean.DyadicWitnesses
