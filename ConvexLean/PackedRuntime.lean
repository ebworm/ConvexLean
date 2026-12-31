import ConvexLean.PackedStartsComplete
import ConvexLean.PaperRates

/-! Attach the two stopping branches of the actual packed dispatcher
to the selection and mark-count bounds of Section 8. -/

noncomputable section

namespace ConvexLean.PackedCounts.PackedStarts

open StartWindows

variable {n : Nat}

def paperRate (n b : Nat) : ℝ := (n : ℝ) ^ 2 * (b : ℝ) ^ 2

private theorem square_word_le_rate (n : Nat) {b : Nat} (hb : 0 < b) :
    (n : ℝ) ^ 2 * b ≤ paperRate n b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  simpa [paperRate] using
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb' (by decide : 1 ≤ 2)) (sq_nonneg (n : ℝ))

private theorem estimate_paid (P : Input n) (hn : 0 < n) (b : Nat) (hb : 0 < b)
    (hlog : 2 * n ≤ 2 ^ b) : (Estimate.estimate P).steps ≤ 4864 * (n ^ 2 * b) := by
  have h := Estimate.estimate_steps_square_log P b hb hlog
  have hSquare : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by
    calc
      _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  calc
    _ ≤ 1216 * ((n + 1) ^ 2 * b) := h
    _ ≤ 1216 * (4 * n ^ 2 * b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b hSquare)
    _ = _ := by ring

private theorem linear_paid {n b : Nat} (hn : 0 < n) (hb : 0 < b) : n ≤ n ^ 2 * b := by
  rw [Nat.pow_succ, Nat.pow_one]
  exact (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_right _ hb)

theorem complete_direct_paper (P : Input n) (select : Bool → WindowSelector n) (S : Bool → Finset ℝ)
    (hx : Function.Injective fun i => (P.pt i).1) (hn : 0 < n) (hU : 0 < (Estimate.estimate P).out)
    (hGlobal : ∀ tag, SelectsGlobal (inRun P tag) (select tag))
    (hDirect : directCase .packed n (wordBits n) (Estimate.estimate P).out) :
    ((complete P select (fun tag => RayRank.sortedMarks (S tag))).steps : ℝ) ≤
      656000000 * paperRate n (wordBits n) := by
  let U := (Estimate.estimate P).out
  let b := wordBits n
  let sorted := fun tag => RayRank.sortedMarks (S tag)
  let plan := startDriver P .packed select sorted
  have hb : 0 < b := wordBits_pos n
  have hCard := prepared_targets_length P select sorted hGlobal
  have hValid := targets_valid_of_global P _ (startDriver_global P .packed select sorted hGlobal)
  have ht := solve_steps P select S hx hU hCard hValid
  have hPlan : plan.steps = (Estimate.estimate P).steps + (16 * n + 48) + 12 := by
    simp only [plan, startDriver, chooseTargets_direct_steps P .packed select sorted _ hDirect]
  have hCount : targetCount plan.out.2 = n := by
    simp [plan, startDriver, chooseTargets, hDirect, targetCount]
  have hUPlan : plan.out.1 = U := rfl
  change (solve P select sorted).steps ≤ plan.steps +
    320000 * (n ^ 2 * b + plan.out.1 ^ 2 * b * (2 * targetCount plan.out.2)) +
    24 * targetCount plan.out.2 + 18 * n + 42 at ht
  rw [hPlan, hCount, hUPlan,
    show 320000 * (n ^ 2 * b + U ^ 2 * b * (2 * n)) =
      320000 * (n ^ 2 * b) + 640000 * (n * U ^ 2 * b) by ring] at ht
  have hE := estimate_paid P hn b hb (wordBits_bound n)
  have hPre := complete_steps P select sorted
  have hlin := linear_paid hn hb
  have hNat : (complete P select sorted).steps ≤
      325200 * (n ^ 2 * b) + 640000 * (n * U ^ 2 * b) := by omega
  have hReal : ((complete P select sorted).steps : ℝ) ≤
      325200 * ((n : ℝ) ^ 2 * b) + 640000 * ((n : ℝ) * U ^ 2 * b) := by exact_mod_cast hNat
  have hBranch : (U : ℝ) ^ 2 ≤ 1024 * n * (b : ℝ) := by exact_mod_cast hDirect
  have hTest := PaperRates.packed_direct (n := (n : ℝ)) (b := (b : ℝ))
    (by positivity) (by positivity) hBranch
  change (n : ℝ) * U ^ 2 * b ≤ 1024 * paperRate n b at hTest
  have hBase := square_word_le_rate n hb
  change ((complete P select sorted).steps : ℝ) ≤ 656000000 * paperRate n b
  linarith only [hReal, hTest, hBase, show 0 ≤ paperRate n b by unfold paperRate; positivity]

theorem complete_indirect_paper (P : Input n) (select : Bool → WindowSelector n) (S : Bool → Finset ℝ)
    (hx : Function.Injective fun i => (P.pt i).1) (hn : 0 < n) (hU : 0 < (Estimate.estimate P).out)
    (hUn : (Estimate.estimate P).out ≤ n)
    (hGlobal : ∀ tag, SelectsGlobal (inRun P tag) (select tag))
    (hIndirect : ¬ directCase .packed n (wordBits n) (Estimate.estimate P).out)
    {last : Nat} {C : ℝ} (hC : 1 ≤ C)
    (hd : 0 < PaperRates.loadParameter n (Estimate.estimate P).out)
    (hLast : (stoppingScale .packed (PaperRates.loadParameter n (Estimate.estimate P).out)
      (Estimate.estimate P).out).out = some last)
    (hStop : allowedLength .packed (PaperRates.loadParameter n (Estimate.estimate P).out)
      (Estimate.estimate P).out (scale last))
    (hNext : ¬ allowedLength .packed (PaperRates.loadParameter n (Estimate.estimate P).out)
      (Estimate.estimate P).out (scale (last + 1)))
    (hSelect :
      let d := PaperRates.loadParameter n (Estimate.estimate P).out
      ((selectBothRuns P select (fun tag => RayRank.sortedMarks (S tag)) d last hd).steps : ℝ) ≤
        C * PaperRates.selectBudget n (wordBits n) d (Real.sqrt d) (scale last))
    (hMarks :
      let d := PaperRates.loadParameter n (Estimate.estimate P).out
      ((selectBothRuns P select (fun tag => RayRank.sortedMarks (S tag)) d last hd).out.length : ℝ) ≤
        C * PaperRates.marksBudget n (wordBits n) d (Real.sqrt d) (scale last)) :
    ((complete P select (fun tag => RayRank.sortedMarks (S tag))).steps : ℝ) ≤
      (187172000 * C) * paperRate n (wordBits n) := by
  let U := (Estimate.estimate P).out
  let b := wordBits n
  let d := PaperRates.loadParameter n U
  let t := scale last
  let sorted := fun tag => RayRank.sortedMarks (S tag)
  let plan := startDriver P .packed select sorted
  let picked := selectBothRuns P select sorted d last hd
  let r := picked.out.length
  have hb : 0 < b := wordBits_pos n
  have hCard := prepared_targets_length P select sorted hGlobal
  have hValid := targets_valid_of_global P _ (startDriver_global P .packed select sorted hGlobal)
  have ht := solve_steps P select S hx hU hCard hValid
  have hPlan : plan.steps ≤ (Estimate.estimate P).steps + picked.steps + 24 * (U.log2 + 1) + 108 := by
    have hh := chooseTargets_indirect_steps P .packed select sorted U hIndirect hd hLast
    change (Estimate.estimate P).steps + (chooseTargets P .packed select sorted U).steps + 12 ≤ _
    change _ ≤ picked.steps + 24 * (U.log2 + 1) + 96 at hh
    omega
  have hR : targetCount plan.out.2 = r := by
    simp [plan, startDriver, chooseTargets, hIndirect, hd, hLast, picked, d, U, r, targetCount]
  have hUPlan : plan.out.1 = U := rfl
  change (solve P select sorted).steps ≤ plan.steps +
    320000 * (n ^ 2 * b + plan.out.1 ^ 2 * b * (2 * targetCount plan.out.2)) +
    24 * targetCount plan.out.2 + 18 * n + 42 at ht
  rw [hR, hUPlan,
    show 320000 * (n ^ 2 * b + U ^ 2 * b * (2 * r)) =
      320000 * (n ^ 2 * b) + 640000 * (U ^ 2 * b * r) by ring] at ht
  have hE := estimate_paid P hn b hb (wordBits_bound n)
  have hPre := complete_steps P select sorted
  have hlin := linear_paid hn hb
  have hLog : U.log2 ≤ n := (Nat.log2_le_self U).trans hUn
  have hExtra : r ≤ U ^ 2 * b * r := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos hU) hb)
  have hNat : (complete P select sorted).steps ≤
      325500 * (n ^ 2 * b) + picked.steps + 641000 * (U ^ 2 * b * r) := by omega
  have hReal : ((complete P select sorted).steps : ℝ) ≤
      325500 * ((n : ℝ) ^ 2 * b) + picked.steps + 641000 * ((U : ℝ) ^ 2 * b * r) := by exact_mod_cast hNat
  let root : ℝ := Real.sqrt d
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  have htR : (0 : ℝ) < t := by
    exact_mod_cast (show 0 < t from (by decide : 0 < 4).trans_le (scale_ge_four last))
  have hdu : (d : ℝ) * U ≤ 2 * n := by exact_mod_cast (PaperRates.loadParameter_bounds hU hUn).2
  have hBranch : 1024 * (n : ℝ) * (b : ℝ) < (U : ℝ) ^ 2 := by
    exact_mod_cast (Nat.lt_of_not_ge hIndirect)
  have hsc : (64 : ℝ) * d * (t : ℝ) ^ 2 ≤ (U : ℝ) ^ 2 := by exact_mod_cast hStop
  have hsc' : (U : ℝ) ^ 2 < (64 : ℝ) * d * (2 * (t : ℝ)) ^ 2 := by
    rw [scale_succ] at hNext
    exact_mod_cast (Nat.lt_of_not_ge hNext)
  have hRoot : root ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hRootPos : 0 ≤ root := Real.sqrt_nonneg _
  obtain ⟨htHi, htLo⟩ := PaperRates.packed_stopping hUR.le htR.le hRootPos hRoot hsc hsc'
  have hRate := PaperRates.packed_selection_rates hnR hbR hUR htR (by positivity : 0 ≤ (d : ℝ))
    hRootPos hRoot hdu hBranch htLo htHi
  change _ ≤ 292 * paperRate n b at hRate
  change (picked.steps : ℝ) ≤ C * PaperRates.selectBudget n b d root t at hSelect
  change (r : ℝ) ≤ C * PaperRates.marksBudget n b d root t at hMarks
  have hSel : (picked.steps : ℝ) ≤ (641000 * C) * PaperRates.selectBudget n b d root t := by
    refine hSelect.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    unfold PaperRates.selectBudget
    positivity
  have hTest : 641000 * ((U : ℝ) ^ 2 * b * r) ≤
      (641000 * C) * (PaperRates.marksBudget n b d root t * ((U : ℝ) ^ 2 * b)) := by
    calc
      _ = (641000 * ((U : ℝ) ^ 2 * b)) * r := by ring
      _ ≤ (641000 * ((U : ℝ) ^ 2 * b)) * (C * PaperRates.marksBudget n b d root t) :=
        mul_le_mul_of_nonneg_left hMarks (by positivity)
      _ = _ := by ring
  have hBase : 325500 * ((n : ℝ) ^ 2 * b) ≤ (641000 * C) * ((n : ℝ) ^ 2 * b) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  change ((complete P select sorted).steps : ℝ) ≤ _
  calc
    _ ≤ 325500 * ((n : ℝ) ^ 2 * b) + picked.steps + 641000 * ((U : ℝ) ^ 2 * b * r) := hReal
    _ ≤ (641000 * C) * ((n : ℝ) ^ 2 * b) + (641000 * C) * PaperRates.selectBudget n b d root t +
        (641000 * C) * (PaperRates.marksBudget n b d root t * ((U : ℝ) ^ 2 * b)) :=
      add_le_add (add_le_add hBase hSel) hTest
    _ = (641000 * C) * ((n : ℝ) ^ 2 * b + PaperRates.selectBudget n b d root t +
        PaperRates.marksBudget n b d root t * ((U : ℝ) ^ 2 * b)) := by ring
    _ ≤ (641000 * C) * (292 * paperRate n b) :=
      mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = _ := by ring

theorem complete_paper (P : Input n) (select : Bool → WindowSelector n) (S : Bool → Finset ℝ)
    (hx : Function.Injective fun i => (P.pt i).1) (hn : 0 < n) (hU : 0 < (Estimate.estimate P).out)
    (hUn : (Estimate.estimate P).out ≤ n)
    (hGlobal : ∀ tag, SelectsGlobal (inRun P tag) (select tag))
    {C : ℝ} (hC : 1 ≤ C)
    (hBudgets :
      let U := (Estimate.estimate P).out
      let b := wordBits n
      let d := PaperRates.loadParameter n U
      ¬ directCase .packed n b U → ∀ last (hd : 0 < d),
      (stoppingScale .packed d U).out = some last →
      let picked := selectBothRuns P select (fun tag => RayRank.sortedMarks (S tag)) d last hd
      (picked.steps : ℝ) ≤ C * PaperRates.selectBudget n b d (Real.sqrt d) (scale last) ∧
      (picked.out.length : ℝ) ≤ C * PaperRates.marksBudget n b d (Real.sqrt d) (scale last)) :
    ((complete P select (fun tag => RayRank.sortedMarks (S tag))).steps : ℝ) ≤
      (656000000 * C) * paperRate n (wordBits n) := by
  let U := (Estimate.estimate P).out
  let b := wordBits n
  let d := PaperRates.loadParameter n U
  have hr : 0 ≤ paperRate n b := by unfold paperRate; positivity
  by_cases h : directCase .packed n b U
  · have hCost := complete_direct_paper P select S hx hn hU hGlobal h
    exact hCost.trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  · have hdu : n ≤ d * U := (PaperRates.loadParameter_bounds hU hUn).1
    have hd : 0 < d := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.zero_mul] at hdu
      omega
    obtain ⟨_, last, hLast, hAllow, _, hNext⟩ :=
      stoppingScale_verified (wordBits_pos n) hd hUn (loadParameter_le hU hn) h
    obtain ⟨hSelect, hMarks⟩ := hBudgets h last hd hLast
    have hCost := complete_indirect_paper P select S hx hn hU hUn hGlobal h hC hd hLast
      hAllow hNext hSelect hMarks
    exact hCost.trans (mul_le_mul_of_nonneg_right (by linarith) hr)

end ConvexLean.PackedCounts.PackedStarts
