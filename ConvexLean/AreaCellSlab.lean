import ConvexLean.AreaCellBands

/-! Intersect one interval of the affine envelopes and return the exact
convex cell fragment with at most four corners. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

private def orderedInterval (lo hi : ℝ) : Option (ℝ × ℝ) :=
  if lo ≤ hi then some (lo, hi) else none

def intervalHolds : Option (ℝ × ℝ) → ℝ → Prop
  | none, _ => False
  | some (lo, hi), x => lo ≤ x ∧ x ≤ hi

private theorem orderedInterval_holds (lo hi x : ℝ) :
    intervalHolds (orderedInterval lo hi) x ↔ lo ≤ x ∧ x ≤ hi := by
  by_cases h : lo ≤ hi
  · simp [orderedInterval, h, intervalHolds]
  · simp only [orderedInterval, ite_eq_right h, intervalHolds, false_iff]
    exact fun hh => h (hh.1.trans hh.2)

private theorem orderedInterval_order {lo hi l r : ℝ} (h : orderedInterval lo hi = some (l, r)) : l ≤ r := by
  unfold orderedInterval at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    assumption
  · cases h

def clipBandInterval (lo hi : ℝ) (lower upper : AffineLine) : Option (ℝ × ℝ) :=
  let slope := lower.slope - upper.slope
  let height := upper.intercept - lower.intercept
  if 0 < slope then orderedInterval lo (min hi (height / slope))
  else if slope < 0 then orderedInterval (max lo (height / slope)) hi
  else if 0 ≤ height then orderedInterval lo hi else none

theorem clipBandInterval_holds (lo hi : ℝ) (lower upper : AffineLine) (x : ℝ) :
    intervalHolds (clipBandInterval lo hi lower upper) x ↔
      lo ≤ x ∧ x ≤ hi ∧ lower.eval x ≤ upper.eval x := by
  let slope := lower.slope - upper.slope
  let height := upper.intercept - lower.intercept
  have hAffine : lower.eval x ≤ upper.eval x ↔ slope * x ≤ height := by
    unfold AffineLine.eval slope height
    constructor <;> intro h <;> nlinarith only [h]
  rw [hAffine]
  change intervalHolds (if 0 < slope then orderedInterval lo (min hi (height / slope))
    else if slope < 0 then orderedInterval (max lo (height / slope)) hi
    else if 0 ≤ height then orderedInterval lo hi else none) x ↔ _
  by_cases hp : 0 < slope
  · rw [ite_eq_left hp, orderedInterval_holds, le_min_iff, le_div_iff₀ hp, mul_comm x slope]
  by_cases hn : slope < 0
  · simp only [ite_eq_right hp, ite_eq_left hn, orderedInterval_holds, max_le_iff, div_le_iff_of_neg' hn]
    tauto
  have hZero : slope = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  by_cases hh : 0 ≤ height
  · simp only [ite_eq_right hp, ite_eq_right hn, ite_eq_left hh, orderedInterval_holds]
    simp [hZero, hh]
  · simp only [ite_eq_right hp, ite_eq_right hn, ite_eq_right hh, intervalHolds]
    simp [hZero, hh]

private def bandCorners (lo hi : ℝ) (lower upper : AffineLine) : List Point :=
  [(lo, lower.eval lo), (hi, lower.eval hi), (hi, upper.eval hi), (lo, upper.eval lo)]

def boundedBand (lo hi : ℝ) (lower upper : AffineLine) : Set Point :=
  {q | lo ≤ q.1 ∧ q.1 ≤ hi ∧ lower.eval q.1 ≤ q.2 ∧ q.2 ≤ upper.eval q.1}

private theorem AffineLine.eval_combo (line : AffineLine) {a b : ℝ} (h : a + b = 1) (x y : ℝ) :
    line.eval (a * x + b * y) = a * line.eval x + b * line.eval y := by
  unfold AffineLine.eval
  linear_combination -line.intercept * h

private theorem boundedBand_convex (lo hi : ℝ) (lower upper : AffineLine) :
    Convex ℝ (boundedBand lo hi lower upper) := by
  rintro p ⟨hpLo, hpHi, hpBottom, hpTop⟩ q ⟨hqLo, hqHi, hqBottom, hqTop⟩ a b ha hb hSum
  change lo ≤ a * p.1 + b * q.1 ∧ a * p.1 + b * q.1 ≤ hi ∧
    lower.eval (a * p.1 + b * q.1) ≤ a * p.2 + b * q.2 ∧
    a * p.2 + b * q.2 ≤ upper.eval (a * p.1 + b * q.1)
  rw [lower.eval_combo hSum, upper.eval_combo hSum]
  refine ⟨?_, ?_, add_le_add (mul_le_mul_of_nonneg_left hpBottom ha) (mul_le_mul_of_nonneg_left hqBottom hb),
    add_le_add (mul_le_mul_of_nonneg_left hpTop ha) (mul_le_mul_of_nonneg_left hqTop hb)⟩
  · calc
      lo = a * lo + b * lo := by rw [← add_mul, hSum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hpLo ha) (mul_le_mul_of_nonneg_left hqLo hb)
  · calc
      a * p.1 + b * q.1 ≤ a * hi + b * hi :=
        add_le_add (mul_le_mul_of_nonneg_left hpHi ha) (mul_le_mul_of_nonneg_left hqHi hb)
      _ = hi := by rw [← add_mul, hSum, one_mul]

private theorem bandCorners_hull (lo hi : ℝ) (lower upper : AffineLine)
    (hInterval : lo ≤ hi) (hLeft : lower.eval lo ≤ upper.eval lo) (hRight : lower.eval hi ≤ upper.eval hi) :
    convexHull ℝ {q | q ∈ bandCorners lo hi lower upper} = boundedBand lo hi lower upper := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (boundedBand_convex lo hi lower upper)
    intro q hq
    change q ∈ bandCorners lo hi lower upper at hq
    simp only [bandCorners, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, hInterval, le_rfl, hLeft⟩
    · exact ⟨hInterval, le_rfl, le_rfl, hRight⟩
    · exact ⟨hInterval, le_rfl, hRight, le_rfl⟩
    · exact ⟨le_rfl, hInterval, hLeft, le_rfl⟩
  · intro q hq
    let S : Set Point := {z | z ∈ bandCorners lo hi lower upper}
    have hx : q.1 ∈ segment ℝ lo hi := by
      rw [segment_eq_Icc hInterval]
      exact ⟨hq.1, hq.2.1⟩
    obtain ⟨a, b, ha, hb, hSum, hX⟩ := hx
    change a * lo + b * hi = q.1 at hX
    have hSide (line : AffineLine) (hL : (lo, line.eval lo) ∈ S) (hR : (hi, line.eval hi) ∈ S) :
        (q.1, line.eval q.1) ∈ convexHull ℝ S := by
      apply segment_subset_convexHull hL hR
      refine ⟨a, b, ha, hb, hSum, Prod.ext hX ?_⟩
      change a * line.eval lo + b * line.eval hi = line.eval q.1
      rw [← line.eval_combo hSum, hX]
    have hB := hSide lower (by simp [S, bandCorners]) (by simp [S, bandCorners])
    have hT := hSide upper (by simp [S, bandCorners]) (by simp [S, bandCorners])
    have hy : q.2 ∈ segment ℝ (lower.eval q.1) (upper.eval q.1) := by
      rw [segment_eq_Icc (hq.2.2.1.trans hq.2.2.2)]
      exact hq.2.2
    obtain ⟨s, t, hs, ht, hSumY, hY⟩ := hy
    refine (convex_convexHull ℝ S).segment_subset hB hT ⟨s, t, hs, ht, hSumY, Prod.ext ?_ hY⟩
    change s * q.1 + t * q.1 = q.1
    rw [← add_mul, hSumY, one_mul]

def prepareBandSlab (lo hi : ℝ) (lower upper : AffineLine) : Counted (List Point) :=
  ⟨(clipBandInterval lo hi lower upper).elim [] (fun bounds => bandCorners bounds.1 bounds.2 lower upper), 56⟩

theorem prepareBandSlab_size (lo hi : ℝ) (lower upper : AffineLine) :
    (prepareBandSlab lo hi lower upper).out.length ≤ 4 := by
  unfold prepareBandSlab
  cases clipBandInterval lo hi lower upper <;> simp [bandCorners]

theorem prepareBandSlab_correct (lo hi : ℝ) (lower upper : AffineLine) :
    convexHull ℝ {q | q ∈ (prepareBandSlab lo hi lower upper).out} = boundedBand lo hi lower upper := by
  cases h : clipBandInterval lo hi lower upper with
  | none =>
    have he : {q | q ∈ (prepareBandSlab lo hi lower upper).out} = (∅ : Set Point) := by
      ext q
      simp [prepareBandSlab, h]
    rw [he, convexHull_empty]
    refine Set.eq_empty_iff_forall_notMem.mpr (fun q hq => ?_) |>.symm
    have hn := (clipBandInterval_holds lo hi lower upper q.1).mpr ⟨hq.1, hq.2.1, hq.2.2.1.trans hq.2.2.2⟩
    rwa [h] at hn
  | some bounds =>
    obtain ⟨l, r⟩ := bounds
    have hLR : l ≤ r := by
      simp only [clipBandInterval] at h
      split at h
      · exact orderedInterval_order h
      · split at h
        · exact orderedInterval_order h
        · split at h
          · exact orderedInterval_order h
          · cases h
    have hAt (x : ℝ) : l ≤ x ∧ x ≤ r ↔ lo ≤ x ∧ x ≤ hi ∧ lower.eval x ≤ upper.eval x := by
      simpa only [h, intervalHolds] using clipBandInterval_holds lo hi lower upper x
    obtain ⟨_, _, hLeft⟩ := (hAt l).mp ⟨le_rfl, hLR⟩
    obtain ⟨_, _, hRight⟩ := (hAt r).mp ⟨hLR, le_rfl⟩
    simp only [prepareBandSlab, h, Option.elim_some]
    rw [bandCorners_hull l r lower upper hLR hLeft hRight]
    ext q
    constructor
    · rintro ⟨hl, hr, hLower, hUpper⟩
      obtain ⟨hLo, hHi, _⟩ := (hAt q.1).mp ⟨hl, hr⟩
      exact ⟨hLo, hHi, hLower, hUpper⟩
    · rintro ⟨hLo, hHi, hLower, hUpper⟩
      obtain ⟨hl, hr⟩ := (hAt q.1).mpr ⟨hLo, hHi, hLower.trans hUpper⟩
      exact ⟨hl, hr, hLower, hUpper⟩

end ConvexLean.AreaEnvelope
