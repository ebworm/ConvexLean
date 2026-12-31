import ConvexLean.AreaUpperCull

/-! Between its seam contacts, a strictly supported child cell lies
entirely on one side. The result also applies to intervals spanning
changes of the affine seam line. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem strictSupportRegion_convex (S : Set Lift) (u : Lift) : Convex ℝ {q | StrictSupport S u q} := by
  intro q hq r hr a b ha hb hab w hw hNe
  have hA := hq w hw hNe
  have hB := hr w hw hNe
  change value q w < value q u at hA
  change value r w < value r u at hB
  have hQuery (z : Lift) : value (a • q + b • r) z = a * value q z + b * value r z := by
    unfold value
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination -z.2 * hab
  rw [hQuery, hQuery]
  rcases ha.lt_or_eq with ha | ha
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hA ha) (mul_le_mul_of_nonneg_left hB.le hb)
  · have hb' : 0 < b := by linarith only [hab, ha]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hA.le (le_of_eq ha)) (mul_lt_mul_of_pos_left hB hb')

private theorem convex_seam_sign { region : Set Point } (hConvex : Convex ℝ region)
    (seam : ℝ → ℝ) (hContinuous : Continuous seam)
    (hNoTie : ∀ q ∈ region, q.1 ≠ seam q.2) (a b : Point) (ha : a ∈ region) (hb : b ∈ region)
    (hLeft : a.1 < seam a.2) : b.1 < seam b.2 := by
  by_contra! hRight
  have hHigh := hRight.lt_of_ne (hNoTie b hb).symm
  let point (t : ℝ) : Point := (1 - t) • a + t • b
  let diff (t : ℝ) := (point t).1 - seam (point t).2
  have hPoint : Continuous point := by unfold point; fun_prop
  have hDiff : Continuous diff := hPoint.fst.sub (hContinuous.comp hPoint.snd)
  have hZero : diff 0 < 0 := by simpa [diff, point, sub_lt_zero] using hLeft
  have hOne : 0 < diff 1 := by simpa [diff, point, sub_pos] using hHigh
  have hMid : (0 : ℝ) ∈ Set.Icc (diff 0) (diff 1) := ⟨hZero.le, hOne.le⟩
  obtain ⟨t, ht, hEq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hDiff.continuousOn hMid
  have hIn : point t ∈ region := hConvex ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  exact hNoTie (point t) hIn (sub_eq_zero.mp hEq)

theorem strictSupport_sameSeamSide (S : Set Lift) (u : Lift) (strip : Set Point) (hStrip : Convex ℝ strip)
    (seam : ℝ → ℝ) (hContinuous : Continuous seam)
    (hNoTie : ∀ q ∈ strip, StrictSupport S u q → q.1 ≠ seam q.2)
    (a b : Point) (ha : a ∈ strip) (hb : b ∈ strip) (hA : StrictSupport S u a) (hB : StrictSupport S u b) :
    a.1 < seam a.2 ↔ b.1 < seam b.2 := by
  let region := strip ∩ {q | StrictSupport S u q}
  have hConvex : Convex ℝ region := hStrip.inter (strictSupportRegion_convex S u)
  have hDifferent (q : Point) (hq : q ∈ region) := hNoTie q hq.1 hq.2
  exact ⟨convex_seam_sign hConvex seam hContinuous hDifferent a b ⟨ha, hA⟩ ⟨hb, hB⟩,
    convex_seam_sign hConvex seam hContinuous hDifferent b a ⟨hb, hB⟩ ⟨ha, hA⟩⟩

end ConvexLean.AreaEnvelope
