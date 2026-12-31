import ConvexLean.ShortStartsComplete
import ConvexLean.PaperRates

/-! Compose the actual short-word dispatcher with the dyadic
selection and mark-count budgets from Section 8. -/

noncomputable section

namespace ConvexLean.ShortStarts

open StartWindows

variable {n : Nat}

def paperRate (n b : Nat) : ℝ := (n : ℝ) ^ (7 / 3 : ℝ) * (b : ℝ) ^ (5 / 3 : ℝ)

private theorem square_word_bound {n b : Nat} (hn : 0 < n) (hb : 0 < b) :
    (n : ℝ) ^ 2 * b ≤ paperRate n b := by
  let a : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  let c : ℝ := (b : ℝ) ^ (1 / 3 : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha : 1 ≤ a := Real.one_le_rpow hn' (by norm_num)
  have hc : 1 ≤ c := Real.one_le_rpow hb' (by norm_num)
  have hcb : c ^ 3 = (b : ℝ) := PaperRates.cubeRoot_spec (by positivity)
  have hR : PaperRates.shortTarget n a c = paperRate n b :=
    PaperRates.shortTarget_as_rpow (by positivity) (by positivity)
  rw [← hR, ← hcb, PaperRates.shortTarget]
  calc
    _ ≤ (n : ℝ) ^ 2 * c ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by decide)) (sq_nonneg _)
    _ = ((n : ℝ) ^ 2 * c ^ 5) * 1 := by ring
    _ ≤ ((n : ℝ) ^ 2 * c ^ 5) * a := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = _ := by ring

private theorem estimate_square_word (P : Input n) (hn : 0 < n) (b : Nat) (hb : 0 < b)
    (hlog : 2 * n ≤ 2 ^ b) : (Estimate.estimate P).steps ≤ 4864 * (n ^ 2 * b) := by
  have hh := Estimate.estimate_steps_square_log P b hb hlog
  have hSquare : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by
    calc
      _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  calc
    _ ≤ 1216 * ((n + 1) ^ 2 * b) := hh
    _ ≤ 1216 * (4 * n ^ 2 * b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b hSquare)
    _ = _ := by ring

private theorem linear_paid_by_sort {n b : Nat} (hn : 0 < n) (hb : 0 < b) :
    n ≤ n ^ 2 * b := by
  rw [Nat.pow_succ, Nat.pow_one]
  exact (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_right _ hb)

theorem complete_direct_paper (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (hx : Function.Injective fun i => (P.pt i).1) (hn : 0 < n) (hU : 0 < (Estimate.estimate P).out)
    (hGlobal : ∀ tag, SelectsGlobal (inRun P tag) (select tag))
    (hdirect : directCase .shortWords n (wordBits n) (Estimate.estimate P).out) :
    ((complete P select sorted).steps : ℝ) ≤ 1000000 * paperRate n (wordBits n) := by
  let U := (Estimate.estimate P).out
  let b := wordBits n
  let plan := startDriver P .shortWords select sorted
  have hb : 0 < b := wordBits_pos n
  have hValid := trials_valid_of_global P _ (startDriver_global P .shortWords select sorted hGlobal)
  have ht := solve_steps P select sorted hx hn hU hValid
  have hPlan : plan.steps = (Estimate.estimate P).steps + (16 * n + 48) + 12 := by
    simp only [plan, startDriver, chooseTargets_direct_steps P .shortWords select sorted _ hdirect]
  have hTrials : (trials plan.out.2).length = n := by
    simp [plan, startDriver, chooseTargets, hdirect, trials]
  have hUPlan : plan.out.1 = U := rfl
  change (solve P select sorted).steps ≤ plan.steps +
    80100 * (n * plan.out.1 * b) * (trials plan.out.2).length + 24 at ht
  rw [hPlan, hTrials, hUPlan,
    show 80100 * (n * U * b) * n = 80100 * (n ^ 2 * U * b) by ring] at ht
  have hEst := estimate_square_word P hn b hb (wordBits_bound n)
  have hPre := complete_steps P select sorted
  have hlin := linear_paid_by_sort hn hb
  have hNat : (complete P select sorted).steps ≤
      5100 * (n ^ 2 * b) + 80100 * (n ^ 2 * U * b) := by omega
  have hReal : ((complete P select sorted).steps : ℝ) ≤
      5100 * ((n : ℝ) ^ 2 * b) + 80100 * ((n : ℝ) ^ 2 * U * b) := by exact_mod_cast hNat
  let a : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  let c : ℝ := (b : ℝ) ^ (1 / 3 : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have huR : (U : ℝ) ^ 3 ≤ 1024 * n * (b : ℝ) ^ 2 := by exact_mod_cast hdirect
  have hTest := PaperRates.short_direct (a := a) (c := c)
    (Real.rpow_nonneg hnR.le _) (Real.rpow_nonneg hbR.le _)
    (PaperRates.cubeRoot_spec hnR.le) (PaperRates.cubeRoot_spec hbR.le) huR
  have hRate : PaperRates.shortTarget n a c = paperRate n b :=
    PaperRates.shortTarget_as_rpow hnR hbR.le
  rw [hRate] at hTest
  have hbase := square_word_bound hn hb
  change _ ≤ 1000000 * paperRate n b
  linarith only [hReal, hTest, hbase, show 0 ≤ (n : ℝ) ^ 2 * b by positivity]

theorem complete_indirect_paper (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (hx : Function.Injective fun i => (P.pt i).1) (hn : 0 < n) (hU : 0 < (Estimate.estimate P).out)
    (hUn : (Estimate.estimate P).out ≤ n)
    (hGlobal : ∀ tag, SelectsGlobal (inRun P tag) (select tag))
    (hindirect : ¬ directCase .shortWords n (wordBits n) (Estimate.estimate P).out)
    {last : Nat} {C : ℝ} (hC : 1 ≤ C)
    (hd : 0 < PaperRates.loadParameter n (Estimate.estimate P).out)
    (hLast : (stoppingScale .shortWords (PaperRates.loadParameter n (Estimate.estimate P).out)
      (Estimate.estimate P).out).out = some last)
    (hStop : 8 * scale last ≤ (Estimate.estimate P).out)
    (hNext : (Estimate.estimate P).out < 8 * (2 * scale last))
    (hSelect :
      let d := PaperRates.loadParameter n (Estimate.estimate P).out
      ((selectBothRuns P select sorted d last hd).steps : ℝ) ≤
        C * PaperRates.selectBudget n (wordBits n) d (Real.sqrt d) (scale last))
    (hMarks :
      let d := PaperRates.loadParameter n (Estimate.estimate P).out
      ((selectBothRuns P select sorted d last hd).out.length : ℝ) ≤
        C * PaperRates.marksBudget n (wordBits n) d (Real.sqrt d) (scale last)) :
    ((complete P select sorted).steps : ℝ) ≤ (22107600 * C) * paperRate n (wordBits n) := by
  let U := (Estimate.estimate P).out
  let b := wordBits n
  let d := PaperRates.loadParameter n U
  let t := scale last
  let plan := startDriver P .shortWords select sorted
  let picked := selectBothRuns P select sorted d last hd
  have hb : 0 < b := wordBits_pos n
  have hValid := trials_valid_of_global P _ (startDriver_global P .shortWords select sorted hGlobal)
  have ht := solve_steps P select sorted hx hn hU hValid
  have hPlan : plan.steps ≤ (Estimate.estimate P).steps + picked.steps + 24 * (U.log2 + 1) + 108 := by
    have hh := chooseTargets_indirect_steps P .shortWords select sorted U hindirect hd hLast
    change (Estimate.estimate P).steps + (chooseTargets P .shortWords select sorted U).steps + 12 ≤ _
    change _ ≤ picked.steps + 24 * (U.log2 + 1) + 96 at hh
    omega
  have hTrials : (trials plan.out.2).length = picked.out.length := by
    simp [plan, startDriver, chooseTargets, hindirect, hd, hLast, picked, d, U, trials]
  have hUPlan : plan.out.1 = U := rfl
  change (solve P select sorted).steps ≤ plan.steps +
    80100 * (n * plan.out.1 * b) * (trials plan.out.2).length + 24 at ht
  rw [hTrials, hUPlan] at ht
  have hEst := estimate_square_word P hn b hb (wordBits_bound n)
  have hPre := complete_steps P select sorted
  have hlin := linear_paid_by_sort hn hb
  have hLog : U.log2 ≤ n := (Nat.log2_le_self U).trans hUn
  have hNat : (complete P select sorted).steps ≤
      5200 * (n ^ 2 * b) + picked.steps + 80100 * (n * U * b) * picked.out.length := by omega
  have hReal : ((complete P select sorted).steps : ℝ) ≤
      5200 * ((n : ℝ) ^ 2 * b) + picked.steps + 80100 * ((n : ℝ) * U * b) * picked.out.length := by
    exact_mod_cast hNat
  let a : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  let c : ℝ := (b : ℝ) ^ (1 / 3 : ℝ)
  let root : ℝ := Real.sqrt d
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t from (by decide : 0 < 4).trans_le (scale_ge_four last))
  have hduN := PaperRates.loadParameter_bounds hU hUn
  have hdu : (n : ℝ) ≤ (d : ℝ) * U := by exact_mod_cast hduN.1
  have hdu' : (d : ℝ) * U ≤ 2 * n := by exact_mod_cast hduN.2
  have hBranch : 1024 * (n : ℝ) * (b : ℝ) ^ 2 < (U : ℝ) ^ 3 := by
    exact_mod_cast (Nat.lt_of_not_ge hindirect)
  have hsc : (8 : ℝ) * t ≤ U := by exact_mod_cast hStop
  have hsc' : (U : ℝ) < 8 * (2 * t) := by exact_mod_cast hNext
  obtain ⟨htlo, hthi⟩ := PaperRates.short_stopping hsc hsc'
  have hRate := PaperRates.short_selection_rates (a := a) (c := c) hnR hbR hUR htR
    (by positivity : 0 ≤ (d : ℝ)) (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    (Real.sqrt_nonneg d) (PaperRates.cubeRoot_spec (by positivity)) (PaperRates.cubeRoot_spec (by positivity))
    (Real.sq_sqrt (by positivity)) hdu hdu' hBranch htlo hthi
  have hR : PaperRates.shortTarget n a c = paperRate n b :=
    PaperRates.shortTarget_as_rpow (by positivity) (by positivity)
  rw [hR] at hRate
  change (picked.steps : ℝ) ≤ C * PaperRates.selectBudget n b d root t at hSelect
  change (picked.out.length : ℝ) ≤ C * PaperRates.marksBudget n b d root t at hMarks
  have hSel : (picked.steps : ℝ) ≤ (80100 * C) * PaperRates.selectBudget n b d root t := by
    refine hSelect.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    unfold PaperRates.selectBudget
    positivity
  have hTest : 80100 * ((n : ℝ) * U * b) * picked.out.length ≤
      (80100 * C) * (PaperRates.marksBudget n b d root t * ((n : ℝ) * U * b)) := by
    calc
      _ ≤ (80100 * ((n : ℝ) * U * b)) * (C * PaperRates.marksBudget n b d root t) :=
        mul_le_mul_of_nonneg_left hMarks (by positivity)
      _ = _ := by ring
  have hBase : 5200 * ((n : ℝ) ^ 2 * b) ≤ (80100 * C) * ((n : ℝ) ^ 2 * b) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc
    _ ≤ 5200 * ((n : ℝ) ^ 2 * b) + picked.steps + 80100 * ((n : ℝ) * U * b) * picked.out.length := hReal
    _ ≤ (80100 * C) * ((n : ℝ) ^ 2 * b) + (80100 * C) * PaperRates.selectBudget n b d root t +
        (80100 * C) * (PaperRates.marksBudget n b d root t * ((n : ℝ) * U * b)) :=
      add_le_add (add_le_add hBase hSel) hTest
    _ = (80100 * C) * ((n : ℝ) ^ 2 * b + PaperRates.selectBudget n b d root t +
        PaperRates.marksBudget n b d root t * ((n : ℝ) * U * b)) := by ring
    _ ≤ (80100 * C) * (276 * paperRate n b) :=
      mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = _ := by ring

theorem complete_paper (P : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (hx : Function.Injective fun i => (P.pt i).1) (hn : 0 < n) (hU : 0 < (Estimate.estimate P).out)
    (hUn : (Estimate.estimate P).out ≤ n)
    (hGlobal : ∀ tag, SelectsGlobal (inRun P tag) (select tag))
    {C : ℝ} (hC : 1 ≤ C)
    (hBudgets :
      let U := (Estimate.estimate P).out
      let b := wordBits n
      let d := PaperRates.loadParameter n U
      ¬ directCase .shortWords n b U → ∀ last (hd : 0 < d),
      (stoppingScale .shortWords d U).out = some last →
      let picked := selectBothRuns P select sorted d last hd
      (picked.steps : ℝ) ≤ C * PaperRates.selectBudget n b d (Real.sqrt d) (scale last) ∧
      (picked.out.length : ℝ) ≤ C * PaperRates.marksBudget n b d (Real.sqrt d) (scale last)) :
    ((complete P select sorted).steps : ℝ) ≤ (22107600 * C) * paperRate n (wordBits n) := by
  let U := (Estimate.estimate P).out
  let b := wordBits n
  let d := PaperRates.loadParameter n U
  by_cases hc : directCase .shortWords n b U
  · have hr := complete_direct_paper P select sorted hx hn hU hGlobal hc
    exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) (by unfold paperRate; positivity))
  · have hdu : n ≤ d * U := (PaperRates.loadParameter_bounds hU hUn).1
    have hd : 0 < d := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at hdu
      omega
    obtain ⟨_, last, hLast, hAllow, _, hNext⟩ :=
      stoppingScale_verified (wordBits_pos n) hd hUn (loadParameter_le hU hn) hc
    have hs : 8 * scale last ≤ U := hAllow
    rw [scale_succ] at hNext
    have hnxt : U < 8 * (2 * scale last) := Nat.lt_of_not_ge hNext
    obtain ⟨hSelect, hMarks⟩ := hBudgets hc last hd hLast
    exact complete_indirect_paper P select sorted hx hn hU hUn hGlobal hc hC hd hLast hs hnxt hSelect hMarks

end ConvexLean.ShortStarts
