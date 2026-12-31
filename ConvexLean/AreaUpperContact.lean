import ConvexLean.AreaUpperHullPlanarity

/-! Leaving a strict optimizer cell on a generic segment crosses the tie
line of an upper exposed neighbor before reaching the outside endpoint. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private def contactGap (q : Point) (u w : Lift) : ℝ := value q w - value q u

private def contactBlend (base stop : Point) (t : ℝ) : Point :=
  ((1 - t) * base.1 + t * stop.1, (1 - t) * base.2 + t * stop.2)

private theorem contactGap_blend (base stop : Point) (u w : Lift) (t : ℝ) :
    contactGap (contactBlend base stop t) u w = (1 - t) * contactGap base u w + t * contactGap stop u w := by
  unfold contactGap contactBlend value
  dsimp only
  ring

theorem genericSegment_upperNeighbor (S : Finset Lift) (u : Lift) (base stop : Point)
    (hBase : ∀ w ∈ S, w ≠ u → value base w < value base u)
    (hGeneric : ∀ a ∈ S, ∀ b ∈ S, a ≠ u → b ≠ u → a ≠ b →
      (value base a - value base u) * (value stop b - value stop u) ≠
        (value base b - value base u) * (value stop a - value stop u))
    (hOutside : ∃ w ∈ S, value stop u < value stop w) :
    ∃ v ∈ S, UpperHullEdge (S : Set Lift) u v ∧ value stop u < value stop v := by
  let bad := S.filter (fun w => 0 < contactGap stop u w)
  let rise (w : Lift) := contactGap stop u w - contactGap base u w
  let t (w : Lift) := - contactGap base u w / rise w
  have hBad : bad.Nonempty := by
    obtain ⟨w, hw, hLt⟩ := hOutside
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, sub_pos.mpr hLt⟩⟩
  have hStart (w : Lift) (hw : w ∈ bad) : w ∈ S ∧ w ≠ u ∧ contactGap base u w < 0 ∧ 0 < contactGap stop u w := by
    obtain ⟨hwS, hwPos⟩ := Finset.mem_filter.mp hw
    have hNe : w ≠ u := by
      intro he
      simp [he, contactGap] at hwPos
    exact ⟨hwS, hNe, sub_neg.mpr (hBase w hwS hNe), hwPos⟩
  have hRise (w : Lift) (hw : w ∈ bad) : 0 < rise w :=
    sub_pos.mpr ((hStart w hw).2.2.1.trans (hStart w hw).2.2.2)
  have hCross (w : Lift) (hw : w ∈ bad) : t w * rise w = - contactGap base u w :=
    div_mul_cancel₀ _ (hRise w hw).ne'
  obtain ⟨v, hv, hMin⟩ := bad.exists_min_image t hBad
  have hInside : t v < 1 := by
    change - contactGap base u v / rise v < 1
    apply (div_lt_one (hRise v hv)).mpr
    have hPos := (hStart v hv).2.2.2
    unfold rise
    linarith
  have hPositive : 0 < t v := div_pos (neg_pos.mpr (hStart v hv).2.2.1) (hRise v hv)
  have hDistinct (w : Lift) (hw : w ∈ bad) (hNe : w ≠ v) : t v < t w := by
    apply lt_of_le_of_ne (hMin w hw)
    intro he
    have hProd := (div_eq_div_iff (hRise v hv).ne' (hRise w hw).ne').mp he
    have hCrossEq : contactGap base u v * contactGap stop u w = contactGap base u w * contactGap stop u v := by
      unfold rise at hProd
      linear_combination -hProd
    exact hGeneric v (hStart v hv).1 w (hStart w hw).1 (hStart v hv).2.1 (hStart w hw).2.1 (Ne.symm hNe) hCrossEq
  let query := contactBlend base stop (t v)
  have hTie : contactGap query u v = 0 := by
    rw [contactGap_blend]
    have he := hCross v hv
    unfold rise at he
    linear_combination he
  have hStrict (w : Lift) (hw : w ∈ S) (hwu : w ≠ u) (hwv : w ≠ v) : contactGap query u w < 0 := by
    rw [contactGap_blend]
    by_cases hPos : 0 < contactGap stop u w
    · have hMember : w ∈ bad := Finset.mem_filter.mpr ⟨hw, hPos⟩
      have hEarlier := mul_lt_mul_of_pos_right (hDistinct w hMember hwv) (hRise w hMember)
      rw [hCross w hMember] at hEarlier
      unfold rise at hEarlier
      nlinarith only [hEarlier]
    · exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (sub_pos.mpr hInside) (sub_neg.mpr (hBase w hw hwu)))
        (mul_nonpos_of_nonneg_of_nonpos hPositive.le (le_of_not_gt hPos))
  have hAtV : value query v = value query u := sub_eq_zero.mp hTie
  refine ⟨v, (hStart v hv).1, ⟨query, ?_⟩, sub_pos.mp (hStart v hv).2.2.2⟩
  intro w hw
  by_cases hwu : w = u
  · rw [hwu]
    simp
  by_cases hwv : w = v
  · rw [hwv]
    simp [hAtV]
  have hLt : value query w < value query u := sub_neg.mp (hStrict w hw hwu hwv)
  simp [hLt.le, hLt.ne, hwu, hwv]

end ConvexLean.AreaEnvelope
