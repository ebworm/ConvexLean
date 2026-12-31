import ConvexLean.RaisedCharges
import ConvexLean.PaperRates

/-! Dyadic summation of the slope corrections in Appendix A.1. -/

namespace ConvexLean.DyadicWitnesses

open scoped BigOperators

noncomputable section

def block (h : ℕ) : Finset ℕ := Finset.Ico (2 ^ h) (2 * 2 ^ h)

def valuationClass (h j : ℕ) : Finset ℕ := (block h).filter fun d => d.factorization 2 = j

private theorem class_card {h j : ℕ} (hj : j ≤ h) : (valuationClass h j).card ≤ 2 ^ (h - j) := by
  let q : ℕ := 2 ^ j
  let b : ℕ := 2 ^ (h - j)
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hPower : 2 ^ h = b * q := by
    dsimp [b, q]
    rw [← Nat.pow_add, Nat.sub_add_cancel hj]
  have hInto (d : ℕ) (hd : d ∈ valuationClass h j) : d / q ∈ Finset.Ico b (2 * b) := by
    have hRange := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
    refine Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hq).mpr ?_, (Nat.div_lt_iff_lt_mul hq).mpr ?_⟩
    · exact hPower ▸ hRange.1
    · rw [Nat.mul_assoc, ← hPower]
      exact hRange.2
  have hDiv (d : ℕ) (hd : d ∈ valuationClass h j) : q ∣ d := by
    obtain ⟨hMem, he⟩ := Finset.mem_filter.mp hd
    have hPos : 0 < d := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le (Finset.mem_Ico.mp hMem).1
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hPos.ne').mpr he.ge
  have hInj : Set.InjOn (fun d => d / q) (valuationClass h j : Set ℕ) := by
    intro d hd e he h
    rw [← Nat.div_mul_cancel (hDiv d hd), ← Nat.div_mul_cancel (hDiv e he)]
    exact congrArg (· * q) h
  have hSize := Finset.card_le_card_of_injOn (fun d => d / q) hInto hInj
  change (valuationClass h j).card ≤ b
  simp only [Nat.card_Ico] at hSize
  omega

private theorem valuation_in_block {h d : ℕ} (hd : d ∈ block h) : d.factorization 2 ≤ h := by
  obtain ⟨hLower, hUpper⟩ := Finset.mem_Ico.mp hd
  have hPos := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hLower
  have hDiv : 2 ^ d.factorization 2 ∣ d := (Nat.prime_two.pow_dvd_iff_le_factorization hPos.ne').mpr le_rfl
  have hLt : 2 ^ d.factorization 2 < 2 ^ (h + 1) := by
    rw [Nat.pow_succ']
    exact (Nat.le_of_dvd hPos hDiv).trans_lt hUpper
  by_contra! hBad
  exact hLt.not_ge (Nat.pow_le_pow_right (by decide) hBad)

theorem correction_sum_block (h : ℕ) :
    (∑ d ∈ block h, correction d) ≤ (2 : ℝ) ^ (h + 1) / 4096 := by
  classical
  have hPartition : (Finset.range (h + 1)).biUnion (valuationClass h) = block h := by
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_range, valuationClass, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hd, _⟩
      exact hd
    · intro hd
      exact ⟨d.factorization 2, Nat.lt_succ_of_le (valuation_in_block hd), hd, rfl⟩
  have hDisj : (↑(Finset.range (h + 1)) : Set ℕ).PairwiseDisjoint (valuationClass h) := by
    intro i _ j _ he
    apply Finset.disjoint_left.mpr
    intro d hi hj
    exact he (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2)
  rw [← hPartition, Finset.sum_biUnion hDisj]
  calc
    _ ≤ ∑ j ∈ Finset.range (h + 1), (2 : ℝ) ^ j / 4096 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      let bound : ℝ := ((2 : ℝ) ^ j) ^ 2 / (4096 * (2 : ℝ) ^ h)
      have hBound : ∀ d ∈ valuationClass h j, correction d ≤ bound := by
        intro d hd
        obtain ⟨hMem, he⟩ := Finset.mem_filter.mp hd
        have hLower : (2 : ℝ) ^ h ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hMem).1
        unfold correction raise powerPart bound
        rw [he, Nat.cast_pow, div_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hLower (by positivity))
      have hCard : ((valuationClass h j).card : ℝ) ≤ (2 : ℝ) ^ (h - j) := by exact_mod_cast class_card hj'
      calc
        _ ≤ ∑ _d ∈ valuationClass h j, bound := Finset.sum_le_sum hBound
        _ = ((valuationClass h j).card : ℝ) * bound := by simp
        _ ≤ (2 : ℝ) ^ (h - j) * bound := mul_le_mul_of_nonneg_right hCard (by unfold bound; positivity)
        _ = _ := by
          have hp : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - j) * (2 : ℝ) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hj']
          unfold bound
          rw [hp]
          field_simp <;> ring
    _ = (∑ j ∈ Finset.range (h + 1), (2 : ℝ) ^ j) / 4096 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (PaperRates.dyadic_sum_le (h + 1))

theorem correction_sum_cap (k : ℕ) :
    (∑ d ∈ Finset.Icc 1 (2 * 2 ^ k), correction d) ≤ (2 : ℝ) ^ k / 512 := by
  classical
  let levels := Finset.range (k + 2)
  have hCover : Finset.Icc 1 (2 * 2 ^ k) ⊆ levels.biUnion block := by
    intro d hd
    obtain ⟨hLow, hHigh⟩ := Finset.mem_Icc.mp hd
    have hdPos : 0 < d := hLow
    have hLt : d < 2 ^ (k + 2) := by
      rw [Nat.pow_succ', Nat.pow_succ']
      have hP : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
      omega
    exact Finset.mem_biUnion.mpr ⟨d.log2, Finset.mem_range.mpr ((Nat.log2_lt hdPos.ne').mpr hLt),
      Finset.mem_Ico.mpr ⟨Nat.log2_self_le hdPos.ne', by rw [← Nat.pow_succ']; exact Nat.lt_log2_self⟩⟩
  have hDisj : (↑levels : Set ℕ).PairwiseDisjoint block := by
    intro i _ j _ hNe
    apply Finset.disjoint_left.mpr
    intro d hi hj
    obtain ⟨hLoI, hHiI⟩ := Finset.mem_Ico.mp hi
    obtain ⟨hLoJ, hHiJ⟩ := Finset.mem_Ico.mp hj
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · have hCross := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hLt)
      rw [Nat.pow_succ'] at hCross
      exact (hHiI.trans_le hCross).not_ge hLoJ
    · have hCross := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hGt)
      rw [Nat.pow_succ'] at hCross
      exact (hHiJ.trans_le hCross).not_ge hLoI
  have hWeighted : (∑ j ∈ levels, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ (k + 2) := by
    exact_mod_cast PaperRates.dyadic_sum_le (k + 2)
  calc
    _ ≤ ∑ d ∈ levels.biUnion block, correction d :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun d _ _ => by unfold correction raise; positivity)
    _ = ∑ i ∈ levels, ∑ d ∈ block i, correction d := Finset.sum_biUnion hDisj
    _ ≤ ∑ i ∈ levels, (2 : ℝ) ^ (i + 1) / 4096 := Finset.sum_le_sum fun i _ => correction_sum_block i
    _ = (2 * ∑ i ∈ levels, (2 : ℝ) ^ i) / 4096 := by
      simp only [pow_succ', div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    _ ≤ (2 * (2 : ℝ) ^ (k + 2)) / 4096 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWeighted (by norm_num)) (by norm_num)
    _ = _ := by rw [pow_add]; ring

theorem unusable_count_cap (k : ℕ) :
    ((notRecords k (2 * 2 ^ k) ∪ largeCorrections (2 * 2 ^ k)).card : ℝ) ≤ (2 : ℝ) ^ k / 256 := by
  linarith only [unusable_count k (2 * 2 ^ k), correction_sum_cap k]

end
end ConvexLean.DyadicWitnesses
