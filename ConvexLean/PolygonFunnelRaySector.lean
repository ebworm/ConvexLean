import ConvexLean.PolygonFunnelRayChildEdits

/-! Inside one open horizontal half-plane, a window hits the open side
exactly when its slope lies between the endpoint slopes. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

private theorem orientation_slope_factor (v a x : Point)
    (hRay : a.1 ≠ v.1) (hX : x.1 ≠ a.1) :
    orient v a x = ((a.1-v.1)*(x.1-a.1))*(slope a x-slope v a) := by
  have hR := sub_ne_zero.mpr hRay
  have hD := sub_ne_zero.mpr hX
  unfold orient slope
  field_simp [hR,hD]
  ring

private theorem side_x_affine (p q : Point) (r : ℝ) : (sideParameterPoint p q r).1 =
    (1-r)*p.1+r*q.1 := rfl

private theorem same_sector_at_side_point {v a p q : Point} {r : ℝ} (hR : r ∈ Set.Ioo (0 : ℝ) 1)
    (hP : 0 < (a.1-v.1)*(p.1-a.1)) (hQ : 0 < (a.1-v.1)*(q.1-a.1)) :
    0 < (a.1-v.1)*((sideParameterPoint p q r).1-a.1) := by
  rw [side_x_affine]
  rw [show (a.1-v.1)*((1-r)*p.1+r*q.1-a.1) =
    (1-r)*((a.1-v.1)*(p.1-a.1))+r*((a.1-v.1)*(q.1-a.1)) by ring]
  exact add_pos (mul_pos (sub_pos.mpr hR.2) hP) (mul_pos hR.1 hQ)

private theorem other_side_of_sector {v a p q : Point}
    (hP : 0 < (a.1-v.1)*(p.1-a.1)) (hQ : 0 < (a.1-v.1)*(q.1-a.1)) :
    a.1 ≠ v.1 ∧ p.1 ≠ a.1 ∧ q.1 ≠ a.1 := by
  refine ⟨?_,?_,?_⟩
  · intro h
    simp [h] at hP
  · intro h
    simp [h] at hP
  · intro h
    simp [h] at hQ

/-- A fixed blocker sees the side through a single open horizontal
sector. With counterclockwise sweep order, its outgoing ray intersects
the open side exactly when the slopes strictly bracket the ray slope. -/
theorem raySideIntersection_exists_iff_slopes {v a p q : Point}
    (hP : 0 < (a.1-v.1)*(p.1-a.1)) (hQ : 0 < (a.1-v.1)*(q.1-a.1))
    (hIncreasing : slope a p < slope a q) :
    (∃ t s, (raySideIntersection v a p q).out = some (t,s)) ↔
      slope a p < slope v a ∧ slope v a < slope a q := by
  obtain ⟨hA,hPX,hQX⟩ := other_side_of_sector hP hQ
  have orientP := orientation_slope_factor v a p hA hPX
  have orientQ := orientation_slope_factor v a q hA hQX
  constructor
  · rintro ⟨t,s,hRun⟩
    obtain ⟨ht,_,hHit,_⟩ := (raySideIntersection_exact hA).mp hRun
    have hZero : (1-t)*orient v a p+t*orient v a q = 0 := by
      rw [← orientation_combination v a p q (show (1-t)+t = 1 by ring)]
      change orient v a (sideParameterPoint p q t) = 0
      rw [hHit]
      change (a.1-v.1)*(a.2+s*(a.2-v.2)-v.2)-(a.2-v.2)*(a.1+s*(a.1-v.1)-v.1) = 0
      ring
    constructor
    · by_contra! hBad
      have hStart : 0 ≤ orient v a p := by rw [orientP]; exact mul_nonneg hP.le (sub_nonneg.mpr hBad)
      have hFinish : 0 < orient v a q := by
        rw [orientQ]
        exact mul_pos hQ (sub_pos.mpr (hBad.trans_lt hIncreasing))
      exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hStart)
        (mul_pos ht.1 hFinish)).ne' hZero
    · by_contra! hBad
      have hStart : orient v a p < 0 := by
        rw [orientP]
        exact mul_neg_of_pos_of_neg hP (sub_neg.mpr (hIncreasing.trans_le hBad))
      have hFinish : orient v a q ≤ 0 := by rw [orientQ]; exact mul_nonpos_of_nonneg_of_nonpos hQ.le (sub_nonpos.mpr hBad)
      exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) hStart)
        (mul_nonpos_of_nonneg_of_nonpos ht.1.le hFinish)).ne hZero
  · rintro ⟨hLower,hUpper⟩
    have hStart : orient v a p < 0 := by rw [orientP]; exact mul_neg_of_pos_of_neg hP (sub_neg.mpr hLower)
    have hFinish : 0 < orient v a q := by rw [orientQ]; exact mul_pos hQ (sub_pos.mpr hUpper)
    let t := orient v a p/(orient v a p-orient v a q)
    have hGap : orient v a p-orient v a q < 0 := by linarith
    have hT : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos_of_neg_of_neg hStart hGap,(div_lt_iff_of_neg hGap).mpr (by linarith)⟩
    let s := ((sideParameterPoint p q t).1-a.1)/(a.1-v.1)
    have hSign := same_sector_at_side_point hT hP hQ
    have hS : 0 < s := by
      change 0 < ((sideParameterPoint p q t).1-a.1)/(a.1-v.1)
      rcases mul_pos_iff.mp hSign with ⟨hA,hX⟩ | ⟨hA,hX⟩
      · exact div_pos hX hA
      · exact div_pos_of_neg_of_neg hX hA
    have hCross := mul_neg_of_neg_of_pos hStart hFinish
    refine ⟨t,s,?_⟩
    simp only [raySideIntersection,ite_eq_left hCross]
    change (if 0 < s then (⟨some (t,s),48⟩ : Cost.Counted (Option (ℝ × ℝ)))
      else ⟨none,48⟩).out = some (t,s)
    rw [ite_eq_left hS]

end

end ConvexLean.PolygonVisibility.ParentJournal
