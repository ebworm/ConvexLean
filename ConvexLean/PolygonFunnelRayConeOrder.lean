import ConvexLean.PolygonFunnelRayCone
import ConvexLean.PolygonFunnelRayChildEdits

/-! Within either horizontal half-plane, the first ray after the
starting direction is enough to decide whether that half-plane has a hit. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

def rayDet (u v : Point) : ℝ := u.1*v.2-u.2*v.1

def raySlope (v : Point) : ℝ := v.2/v.1

private theorem rayDet_slope_factor {u v : Point} (hu : u.1 ≠ 0) (hv : v.1 ≠ 0) :
    rayDet u v = (u.1*v.1)*(raySlope v-raySlope u) := by
  unfold rayDet raySlope
  field_simp [hu,hv]

private theorem rayDet_pos_same {u v : Point} (h : 0 < u.1*v.1) :
    0 < rayDet u v ↔ raySlope u < raySlope v := by
  have hu : u.1 ≠ 0 := by intro he; simp [he] at h
  have hv : v.1 ≠ 0 := by intro he; simp [he] at h
  rw [rayDet_slope_factor hu hv,mul_pos_iff]
  simp [h,h.not_gt,sub_pos]

private theorem rayDet_pos_opposite {u v : Point} (h : u.1*v.1 < 0) :
    0 < rayDet u v ↔ raySlope v < raySlope u := by
  have hu : u.1 ≠ 0 := by intro he; simp [he] at h
  have hv : v.1 ≠ 0 := by intro he; simp [he] at h
  rw [rayDet_slope_factor hu hv,mul_pos_iff]
  simp [h,h.not_gt,sub_neg]

private theorem horizontal_sign_agrees {u v : ℝ} (h : 0 < u*v) (z : ℝ) :
    (0 < z*u ↔ 0 < z*v) ∧ (z*u < 0 ↔ z*v < 0) := by
  rcases mul_pos_iff.mp h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · simp [mul_pos_iff,mul_neg_iff,hu,hv,hu.not_gt,hv.not_gt]
  · simp [mul_pos_iff,mul_neg_iff,hu,hv,hu.not_gt,hv.not_gt]

private theorem same_horizontal_sign_from_opposites {u p q : ℝ} (hP : p*u < 0) (hQ : u*q < 0) :
    0 < p*q := by
  rcases mul_neg_iff.mp hP with ⟨hp,hu⟩ | ⟨hp,hu⟩ <;> rcases mul_neg_iff.mp hQ with ⟨hu',hq⟩ | ⟨hu',hq⟩
  · exact (hu.not_gt hu').elim
  · exact mul_pos hp hq
  · exact mul_pos_of_neg_of_neg hp hq
  · exact (hu.not_gt hu').elim

/-- If a ray is moved earlier within a single half-plane, and it stays
after the start direction, it remains in the open side's angular cone. -/
theorem earlier_sector_ray_preserves_cone {p q u v : Point}
    (hSide : 0 < rayDet p q) (hKnownP : 0 < rayDet p u) (hKnownQ : 0 < rayDet u q)
    (hSame : 0 < u.1*v.1) (hLower : 0 < p.1*v.1 → raySlope p < raySlope v)
    (hEarlier : raySlope v ≤ raySlope u) :
    0 < rayDet p v ∧ 0 < rayDet v q := by
  have hu : u.1 ≠ 0 := by intro he; simp [he] at hSame
  have hv : v.1 ≠ 0 := by intro he; simp [he] at hSame
  have hP : 0 < rayDet p v := by
    by_cases hp : p.1 = 0
    · simp only [rayDet,hp,zero_mul,zero_sub,neg_pos] at hKnownP ⊢
      exact ((horizontal_sign_agrees hSame p.2).2).mp hKnownP
    · by_cases hPos : 0 < p.1*v.1
      · exact (rayDet_pos_same hPos).mpr (hLower hPos)
      · have hNeg : p.1*v.1 < 0 := lt_of_le_of_ne (le_of_not_gt hPos) (mul_ne_zero hp hv)
        have hNeg' := ((horizontal_sign_agrees hSame p.1).2).mpr hNeg
        exact (rayDet_pos_opposite hNeg).mpr (hEarlier.trans_lt ((rayDet_pos_opposite hNeg').mp hKnownP))
  refine ⟨hP,?_⟩
  by_cases hq : q.1 = 0
  · simp only [rayDet,hq,mul_zero,sub_zero] at hKnownQ ⊢
    rw [mul_comm] at hKnownQ ⊢
    exact ((horizontal_sign_agrees hSame q.2).1).mp hKnownQ
  by_cases hPos : 0 < u.1*q.1
  · have hPos' : 0 < v.1*q.1 := by
      rw [mul_comm] at hPos ⊢
      exact ((horizontal_sign_agrees hSame q.1).1).mp hPos
    exact (rayDet_pos_same hPos').mpr (hEarlier.trans_lt ((rayDet_pos_same hPos).mp hKnownQ))
  · have hNeg : u.1*q.1 < 0 := lt_of_le_of_ne (le_of_not_gt hPos) (mul_ne_zero hu hq)
    have hNeg' : v.1*q.1 < 0 := by
      rw [mul_comm] at hNeg ⊢
      exact ((horizontal_sign_agrees hSame q.1).2).mp hNeg
    have hQBefore := (rayDet_pos_opposite hNeg).mp hKnownQ
    apply (rayDet_pos_opposite hNeg').mpr
    by_cases hp : p.1 = 0
    · simp only [rayDet,hp,zero_mul,zero_sub] at hSide hKnownP
      have hMixed := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p.2) hNeg.le
      exact (by nlinarith only [mul_pos hSide hKnownP,hMixed] : False).elim
    · by_cases hPPos : 0 < p.1*u.1
      · have hPPos' := ((horizontal_sign_agrees hSame p.1).1).mp hPPos
        have hPQ : p.1*q.1 < 0 := by
          rcases mul_pos_iff.mp hPPos with ⟨hp',hu'⟩ | ⟨hp',hu'⟩ <;>
            rcases mul_neg_iff.mp hNeg with ⟨hu'',hq'⟩ | ⟨hu'',hq'⟩
          · exact mul_neg_of_pos_of_neg hp' hq'
          · exact (hu'.not_gt hu'').elim
          · exact (hu''.not_gt hu').elim
          · exact mul_neg_of_neg_of_pos hp' hq'
        exact ((rayDet_pos_opposite hPQ).mp hSide).trans (hLower hPPos')
      · have hPNeg : p.1*u.1 < 0 := lt_of_le_of_ne (le_of_not_gt hPPos) (mul_ne_zero hp hu)
        have hBeforeP := (rayDet_pos_opposite hPNeg).mp hKnownP
        have hBeforeQ := (rayDet_pos_same (same_horizontal_sign_from_opposites hPNeg hNeg)).mp hSide
        exact (lt_irrefl _ (hQBefore.trans (hBeforeP.trans hBeforeQ))).elim

variable {n : ℕ} {P : Input n}

private theorem rayDeltas_match_orientation (a v p q : Point) :
    rayDet (p-a) (q-a) = orient a p q ∧
    rayDet (p-a) (a-v) = -orient v a p ∧ rayDet (a-v) (q-a) = orient v a q := by
  refine ⟨rfl,?_,?_⟩
  · change (p.1-a.1)*(a.2-v.2)-(p.2-a.2)*(a.1-v.1) = -orient v a p
    unfold orient
    ring
  · change (a.1-v.1)*(q.2-a.2)-(a.2-v.2)*(q.1-a.1) = orient v a q
    unfold orient
    ring

/-- Within one indexed half-plane, moving a candidate earlier while
remaining after the side's starting direction preserves a real ray hit. -/
theorem earlier_sector_intersection {a u v p q : Point} (hSide : 0 < orient a p q)
    (hSame : 0 < (a.1-u.1)*(a.1-v.1)) (hLower : 0 < (p.1-a.1)*(a.1-v.1) → slope a p < slope v a)
    (hEarlier : slope v a ≤ slope u a) {t s : ℝ}
    (hKnown : (raySideIntersection u a p q).out = some (t,s)) :
    ∃ t' s', (raySideIntersection v a p q).out = some (t',s') ∧ t' ≤ t := by
  have hu : a.1 ≠ u.1 := by intro he; simp [he] at hSame
  have hv : a.1 ≠ v.1 := by intro he; simp [he] at hSame
  obtain ⟨hOldP,hOldQ⟩ := (raySideIntersection_exists_iff_cone hu hSide).mp ⟨t,s,hKnown⟩
  obtain ⟨hSide',hPu,hUq⟩ := rayDeltas_match_orientation a u p q
  have hStep := earlier_sector_ray_preserves_cone (p := p-a) (q := q-a) (u := a-u) (v := a-v)
    (hSide'.symm ▸ hSide) (hPu.symm ▸ neg_pos.mpr hOldP) (hUq.symm ▸ hOldQ) hSame hLower hEarlier
  obtain ⟨_,hPv,hVq⟩ := rayDeltas_match_orientation a v p q
  have hNewCone : orient v a p < 0 ∧ 0 < orient v a q := by
    rw [hPv,hVq,neg_pos] at hStep
    exact hStep
  obtain ⟨t',s',hNew⟩ := (raySideIntersection_exists_iff_cone hv hSide).mpr hNewCone
  refine ⟨t',s',hNew,?_⟩
  obtain ⟨_,hNewPos,hNewRay,_⟩ := (raySideIntersection_exact hv).mp hNew
  obtain ⟨_,hOldPos,hOldRay,_⟩ := (raySideIntersection_exact hu).mp hKnown
  by_contra! hLater
  have hOrientation := (raySideIntersection_order hSide hOldPos hNewPos hOldRay hNewRay).mp hLater
  have hDet : 0 < rayDet (a-u) (a-v) := by
    change 0 < (a.1-u.1)*(a.2-v.2)-(a.2-u.2)*(a.1-v.1)
    unfold orient at hOrientation
    nlinarith only [hOrientation]
  exact hEarlier.not_gt ((rayDet_pos_same hSame).mp hDet)

end

end ConvexLean.PolygonVisibility.ParentJournal
