import ConvexLean.FastOrdinary
import ConvexLean.FastStartCosts
import ConvexLean.PackedRuntime
import ConvexLean.ShortRuntime

/-! Full resource bounds, with the measured selector and coordinate preparation. -/

noncomputable section

namespace ConvexLean.FastOrdinary

open StartWindows
open CrossingBound (pairSlopes)

variable {n : ℕ}

def selectionFactor : ℝ := 300000000000000000000

private theorem selector_budgets (P : Input n) (method : TestMethod)
    (hx : Function.Injective fun v => (P.pt v).1) (hn : 0 < n) {U : ℕ} (hU : 0 < U) (hUn : U ≤ n)
    (hIndirect : ¬ directCase method n (wordBits n) U)
    {last : ℕ} (hd : 0 < PaperRates.loadParameter n U)
    (hLast : (stoppingScale method (PaperRates.loadParameter n U) U).out = some last) :
    let d := PaperRates.loadParameter n U
    let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag))
    let result := selectBothRuns P (fun tag => intervalSelector (inRun P tag)) sorted d last hd
    (result.steps : ℝ) ≤ selectionFactor * PaperRates.selectBudget n (wordBits n) d (Real.sqrt d) (scale last) ∧
    (result.out.length : ℝ) ≤ selectionFactor * PaperRates.marksBudget n (wordBits n) d (Real.sqrt d) (scale last) := by
  let d := PaperRates.loadParameter n U
  have hdn := loadParameter_le hU hn
  obtain ⟨_, k, hk, _, hkLe, _⟩ := stoppingScale_verified (wordBits_pos n) hd hUn hdn hIndirect
  have he : k = last := Option.some.inj (hk.symm.trans hLast)
  subst k
  obtain ⟨hMarks, hSteps⟩ := fastSelectBothRuns_rates P hx hd hdn
    (PaperRates.loadParameter_bounds hU hUn).2 hUn hkLe
  refine ⟨hSteps, hMarks.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num [selectionFactor])
    (by unfold PaperRates.marksBudget; positivity)

private theorem setup_le_packed (n b : Nat) (hb : 0 < b) :
    ((n : ℝ) + 1) ^ 2 * b ≤ PackedCounts.PackedStarts.paperRate (n + 1) b := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hSq : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith only [hbR, sq_nonneg ((b : ℝ) - 1)]
  simpa [PackedCounts.PackedStarts.paperRate] using
    mul_le_mul_of_nonneg_left hSq (sq_nonneg ((n : ℝ) + 1))

private theorem setup_le_short (n b : Nat) (hb : 0 < b) :
    ((n : ℝ) + 1) ^ 2 * b ≤ ShortStarts.paperRate (n + 1) b := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hnPow := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (2 : ℝ) ≤ 7 / 3)
  have hbPow := Real.rpow_le_rpow_of_exponent_le hbR (by norm_num : (1 : ℝ) ≤ 5 / 3)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at hnPow
  rw [Real.rpow_one] at hbPow
  simpa [ShortStarts.paperRate] using mul_le_mul hnPow hbPow (by positivity : 0 ≤ (b : ℝ))
    (Real.rpow_nonneg (by positivity) _)

private theorem small_cost (n b : Nat) (hb : 0 < b) :
    ((32 * n + 36 : Nat) : ℝ) ≤ 36 * (((n : ℝ) + 1) ^ 2 * b) := by
  have h : n + 1 ≤ (n + 1) ^ 2 * b := by
    rw [pow_two]
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ hb)
  have hN : 32 * n + 36 ≤ 36 * ((n + 1) ^ 2 * b) := by omega
  exact_mod_cast hN

theorem ranked_packed_steps (P : Input n) (hx : Function.Injective fun v => (P.pt v).1) :
    let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag))
    ((testWithTables P .packed sorted).steps : ℝ) ≤
      (656000000 * selectionFactor) * PackedCounts.PackedStarts.paperRate (n + 1) (wordBits n) := by
  let S := fun tag => pairSlopes (inRun P tag)
  let sorted := fun tag => RayRank.sortedMarks (S tag)
  let select := fun tag => intervalSelector (inRun P tag)
  let b := wordBits n
  have hb := wordBits_pos n
  change ((PackedCounts.PackedStarts.complete P select sorted).steps : ℝ) ≤ _
  cases he : (OrdinaryPrecheck.run P).out with
  | solved vs =>
    have hN : (PackedCounts.PackedStarts.complete P select sorted).steps ≤ 32 * n + 36 := by
      have hPre := OrdinaryPrecheck.run_steps P
      simp only [PackedCounts.PackedStarts.complete, he]
      omega
    have hR : ((PackedCounts.PackedStarts.complete P select sorted).steps : ℝ) ≤ ((32 * n + 36 : Nat) : ℝ) := by
      exact_mod_cast hN
    have hBase := mul_le_mul_of_nonneg_left (setup_le_packed n b hb) (by norm_num : (0 : ℝ) ≤ 36)
    exact hR.trans ((small_cost n b hb).trans (hBase.trans (mul_le_mul_of_nonneg_right
      (by norm_num [selectionFactor]) (by unfold PackedCounts.PackedStarts.paperRate; positivity))))
  | hasTriangle vs =>
    obtain ⟨s, hSize, hs, hBest⟩ := OrdinaryPrecheck.triangle_outcome_maximum P he
    obtain ⟨hSmall, _, hUSize⟩ := Estimate.estimate_bounds P hx hSize hs hBest
    have hU : 0 < (Estimate.estimate P).out := by omega
    have hUn : (Estimate.estimate P).out ≤ n := hUSize.trans (by simpa using s.card_le_univ)
    have hn := hU.trans_le hUn
    have hGlobal (tag : Bool) : SelectsGlobal (inRun P tag) (select tag) :=
      fastWindowSelector_selectsGlobal _ (by simpa only [inRun_x] using hx)
    have hRate := PackedCounts.PackedStarts.complete_paper P select S hx hn hU hUn hGlobal
      (by norm_num [selectionFactor] : 1 ≤ selectionFactor)
      (fun hIndirect last hd hLast => selector_budgets P .packed hx hn hU hUn hIndirect hd hLast)
    apply hRate.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num [selectionFactor])
    unfold PackedCounts.PackedStarts.paperRate
    push_cast
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)) (le_add_of_nonneg_right zero_le_one) 2) (by positivity)

theorem ranked_short_steps (P : Input n) (hx : Function.Injective fun v => (P.pt v).1) :
    let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag))
    ((testWithTables P .shortWords sorted).steps : ℝ) ≤
      (22107600 * selectionFactor) * ShortStarts.paperRate (n + 1) (wordBits n) := by
  let S := fun tag => pairSlopes (inRun P tag)
  let sorted := fun tag => RayRank.sortedMarks (S tag)
  let select := fun tag => intervalSelector (inRun P tag)
  let b := wordBits n
  have hb := wordBits_pos n
  change ((ShortStarts.complete P select sorted).steps : ℝ) ≤ _
  cases he : (OrdinaryPrecheck.run P).out with
  | solved vs =>
    have hN : (ShortStarts.complete P select sorted).steps ≤ 32 * n + 36 := by
      have hPre := OrdinaryPrecheck.run_steps P
      simp only [ShortStarts.complete, he]
      omega
    have hR : ((ShortStarts.complete P select sorted).steps : ℝ) ≤ ((32 * n + 36 : Nat) : ℝ) := by
      exact_mod_cast hN
    have hBase := mul_le_mul_of_nonneg_left (setup_le_short n b hb) (by norm_num : (0 : ℝ) ≤ 36)
    exact hR.trans ((small_cost n b hb).trans (hBase.trans (mul_le_mul_of_nonneg_right
      (by norm_num [selectionFactor]) (by unfold ShortStarts.paperRate; positivity))))
  | hasTriangle vs =>
    obtain ⟨s, hSize, hs, hBest⟩ := OrdinaryPrecheck.triangle_outcome_maximum P he
    obtain ⟨hSmall, _, hUSize⟩ := Estimate.estimate_bounds P hx hSize hs hBest
    have hU : 0 < (Estimate.estimate P).out := by omega
    have hUn : (Estimate.estimate P).out ≤ n := hUSize.trans (by simpa using s.card_le_univ)
    have hn := hU.trans_le hUn
    have hGlobal (tag : Bool) : SelectsGlobal (inRun P tag) (select tag) :=
      fastWindowSelector_selectsGlobal _ (by simpa only [inRun_x] using hx)
    have hRate := ShortStarts.complete_paper P select sorted hx hn hU hUn hGlobal
      (by norm_num [selectionFactor] : 1 ≤ selectionFactor)
      (fun hIndirect last hd hLast => selector_budgets P .shortWords hx hn hU hUn hIndirect hd hLast)
    apply hRate.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num [selectionFactor])
    unfold ShortStarts.paperRate
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) (by norm_num)

theorem run_packed_steps (P : Input n) :
    ((run P .packed).steps : ℝ) ≤ (656000000 * selectionFactor + 3500) *
      PackedCounts.PackedStarts.paperRate (n + 1) (wordBits n) := by
  let Q := (RankInput.run (CoordinateCost.run P).out (prepared_x_injective P)).out
  let T := testWithTables Q.input .packed (fun tag => RayRank.sortedMarks (pairSlopes (inRun Q.input tag)))
  have hSetup : ((run P .packed).steps : ℝ) ≤ 3500 * (((n : ℝ) + 1) ^ 2 * (wordBits n : ℝ)) + T.steps := by
    exact_mod_cast run_steps P .packed
  have hMain := ranked_packed_steps Q.input Q.input_x_injective
  change (T.steps : ℝ) ≤ _ at hMain
  have hBase := setup_le_packed n (wordBits n) (wordBits_pos n)
  linarith only [hSetup, hMain, hBase]

theorem run_short_steps (P : Input n) :
    ((run P .shortWords).steps : ℝ) ≤ (22107600 * selectionFactor + 3500) *
      ShortStarts.paperRate (n + 1) (wordBits n) := by
  let Q := (RankInput.run (CoordinateCost.run P).out (prepared_x_injective P)).out
  let T := testWithTables Q.input .shortWords (fun tag => RayRank.sortedMarks (pairSlopes (inRun Q.input tag)))
  have hSetup : ((run P .shortWords).steps : ℝ) ≤ 3500 * (((n : ℝ) + 1) ^ 2 * (wordBits n : ℝ)) + T.steps := by
    exact_mod_cast run_steps P .shortWords
  have hMain := ranked_short_steps Q.input Q.input_x_injective
  change (T.steps : ℝ) ≤ _ at hMain
  have hBase := setup_le_short n (wordBits n) (wordBits_pos n)
  linarith only [hSetup, hMain, hBase]

end ConvexLean.FastOrdinary
