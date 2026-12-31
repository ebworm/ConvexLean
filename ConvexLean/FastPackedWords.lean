import ConvexLean.FastOrdinaryRuntime
import ConvexLean.PackedWordSize

/-! The packed radix bound for the actual marks selected by either branch. -/

namespace ConvexLean.FastOrdinary

noncomputable section

open StartWindows
open CrossingBound (pairSlopes)
open PackedCounts.PackedStarts (targetCount targetMarks targetMarks_length_le)

variable {n : ℕ}

theorem selected_batch_product (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (hU : 0 < (Estimate.estimate P).out) (hUn : (Estimate.estimate P).out ≤ n) :
    let U := (Estimate.estimate P).out
    let b := wordBits n
    let targets := (startDriver P .packed (fun tag => intervalSelector (inRun P tag))
      (fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag)))).out.2
    U ^ 2 * b * targetCount targets ≤ 5840000000000 * (n ^ 2 * b ^ 2) := by
  let U := (Estimate.estimate P).out
  let b := wordBits n
  let d := PaperRates.loadParameter n U
  let select := fun tag => intervalSelector (inRun P tag)
  let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag))
  let targets := (chooseTargets P .packed select sorted U).out
  have hn := hU.trans_le hUn
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (wordBits_pos n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  suffices h : (U : ℝ) ^ 2 * b * targetCount targets ≤ 5840000000000 * ((n : ℝ) ^ 2 * (b : ℝ) ^ 2) by
    exact_mod_cast h
  by_cases hDir : directCase .packed n b U
  · change directCase .packed n (wordBits n) U at hDir
    have hL : targetCount targets = n := by simp [targets, chooseTargets, hDir, targetCount]
    rw [hL]
    have hBranch : (U : ℝ) ^ 2 ≤ 1024 * (n : ℝ) * b := by exact_mod_cast hDir
    have h := PaperRates.packed_direct hnR.le (zero_le_one.trans hbR) hBranch
    calc
      _ = (n : ℝ) * U ^ 2 * b := by ring
      _ ≤ 1024 * ((n : ℝ) ^ 2 * (b : ℝ) ^ 2) := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · change ¬ directCase .packed n (wordBits n) U at hDir
    have hLoad := PaperRates.loadParameter_bounds hU hUn
    have hd : 0 < d := by
      have hCover : n ≤ d * U := hLoad.1
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at hCover
      omega
    have hdn := loadParameter_le hU hn
    obtain ⟨_, last, hLast, hAllow, htMax, hNext⟩ :=
      stoppingScale_verified (wordBits_pos n) hd hUn hdn hDir
    let t := scale last
    let root : ℝ := Real.sqrt d
    let picked := selectBothRuns P select sorted d last hd
    have hL : targetCount targets = picked.out.length := by
      have hLast' : (stoppingScale .packed (PaperRates.loadParameter n U) U).out = some last := hLast
      simp [targets, chooseTargets, hDir, d, hd, hLast', picked, targetCount]
    obtain ⟨hMarks, _⟩ := fastSelectBothRuns_rates P hx hd hdn hLoad.2 hUn htMax
    change (picked.out.length : ℝ) ≤ 20000000000 * PaperRates.marksBudget n b d root t at hMarks
    have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t from (by decide : 0 < 4).trans_le (scale_ge_four last))
    have hs : 0 ≤ root := Real.sqrt_nonneg _
    have hs2 : root ^ 2 = d := Real.sq_sqrt (by positivity)
    have hAllowN : 64 * d * t ^ 2 ≤ U ^ 2 := hAllow
    have hNextN : U ^ 2 < 64 * d * (2 * t) ^ 2 := by
      rw [scale_succ] at hNext
      exact Nat.lt_of_not_ge hNext
    have hAllowR : 64 * (d : ℝ) * (t : ℝ) ^ 2 ≤ (U : ℝ) ^ 2 := by exact_mod_cast hAllowN
    have hNextR : (U : ℝ) ^ 2 < 64 * (d : ℝ) * (2 * (t : ℝ)) ^ 2 := by exact_mod_cast hNextN
    obtain ⟨hStopLe, hStopGe⟩ := PaperRates.packed_stopping hUR.le htR.le hs hs2 hAllowR hNextR
    have hBranch : 1024 * (n : ℝ) * b < (U : ℝ) ^ 2 := by exact_mod_cast (Nat.lt_of_not_ge hDir)
    have hduR : (d : ℝ) * U ≤ 2 * n := by exact_mod_cast hLoad.2
    have hBound := PaperRates.packed_selection_rates hnR hbR hUR htR (by positivity : 0 ≤ (d : ℝ))
      hs hs2 hduR hBranch hStopGe hStopLe
    have hRest : 0 ≤ (n : ℝ) ^ 2 * b + PaperRates.selectBudget n b d root t := by
      unfold PaperRates.selectBudget
      positivity
    have hTerm : PaperRates.marksBudget n b d root t * ((U : ℝ) ^ 2 * b) ≤
        292 * ((n : ℝ) ^ 2 * (b : ℝ) ^ 2) := by linarith only [hBound, hRest]
    rw [hL]
    calc
      _ ≤ ((U : ℝ) ^ 2 * b) * (20000000000 * PaperRates.marksBudget n b d root t) :=
        mul_le_mul_of_nonneg_left hMarks (by positivity)
      _ = 20000000000 * (PaperRates.marksBudget n b d root t * ((U : ℝ) ^ 2 * b)) := by ring
      _ ≤ 20000000000 * (292 * ((n : ℝ) ^ 2 * (b : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hTerm (by positivity)
      _ = _ := by ring

theorem packed_selected_radix_bits (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (hU : 0 < (Estimate.estimate P).out) (hUn : (Estimate.estimate P).out ≤ n) (tag : Bool) :
    let U := (Estimate.estimate P).out
    let b := wordBits n
    let targets := (startDriver P .packed (fun tag => intervalSelector (inRun P tag))
      (fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag)))).out.2
    let r := (targetMarks targets tag).length
    (16 * (U + 1) * b) * (4 * U + 1) * (2 * r - 1) ≤ 2990080000000000 * (n ^ 2 * b ^ 2) := by
  dsimp only
  let U := (Estimate.estimate P).out
  let b := wordBits n
  let targets := (startDriver P .packed (fun tag => intervalSelector (inRun P tag))
    (fun tag => RayRank.sortedMarks (pairSlopes (inRun P tag)))).out.2
  let r := (targetMarks targets tag).length
  have hCount : r ≤ targetCount targets := targetMarks_length_le targets tag
  have hU2 : (U + 1) ^ 2 ≤ 4 * U ^ 2 := by
    calc
      _ ≤ (2 * U) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  change (16 * (U + 1) * b) * (4 * U + 1) * (2 * r - 1) ≤ _
  calc
    _ ≤ 128 * (((U + 1) ^ 2 * b) * r) := PackedCounts.packedBits_le r U b
    _ ≤ 128 * ((4 * U ^ 2 * b) * targetCount targets) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hU2) hCount)
    _ = 512 * (U ^ 2 * b * targetCount targets) := by ring
    _ ≤ 512 * (5840000000000 * (n ^ 2 * b ^ 2)) :=
      Nat.mul_le_mul_left _ (selected_batch_product P hx hU hUn)
    _ = _ := by ring

end
end ConvexLean.FastOrdinary
