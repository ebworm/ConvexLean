import ConvexLean.PolygonFunnelKineticLocal
import ConvexLean.Cost

/-! Exact intersection and order of outward window rays along a boundary side. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

def sideParameterPoint (p q : Point) (t : ℝ) : Point := (1-t) • p+t • q

/-- Return the open-side parameter and positive ray parameter of a
proper intersection. The cost counts real arithmetic and comparisons. -/
def raySideIntersection (v a p q : Point) : Counted (Option (ℝ × ℝ)) :=
  let atStart := orient v a p
  let atFinish := orient v a q
  if atStart*atFinish < 0 then
    let t := atStart/(atStart-atFinish)
    let x := sideParameterPoint p q t
    let s := (x.1-a.1)/(a.1-v.1)
    if 0 < s then ⟨some (t,s),48⟩ else ⟨none,48⟩
  else ⟨none,24⟩

private theorem parameter_orientation (v a p q : Point) (t : ℝ) :
    orient v a (sideParameterPoint p q t) = (1-t)*orient v a p+t*orient v a q :=
  orientation_combination v a p q (by ring)

private theorem straddle_of_parameter_zero {u w t : ℝ} (hT : t ∈ Set.Ioo (0 : ℝ) 1)
    (hOff : ¬ (u = 0 ∧ w = 0)) (hZero : (1-t)*u+t*w = 0) : u*w < 0 := by
  have hU : u ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add,mul_eq_zero] at hZero
    exact hOff ⟨he,hZero.resolve_left hT.1.ne'⟩
  have hFirst : 0 < 1-t := sub_pos.mpr hT.2
  rcases lt_or_gt_of_ne hU with hU | hU
  · apply mul_neg_of_neg_of_pos hU
    by_contra! hW
    linarith only [hZero,mul_neg_of_pos_of_neg hFirst hU,mul_nonpos_of_nonneg_of_nonpos hT.1.le hW]
  · apply mul_neg_of_pos_of_neg hU
    by_contra! hW
    linarith only [hZero,mul_pos hFirst hU,mul_nonneg hT.1.le hW]

private theorem crossingParameter {u w : ℝ} (hCross : u*w < 0) :
    u/(u-w) ∈ Set.Ioo (0 : ℝ) 1 ∧ u-w ≠ 0 := by
  rcases mul_neg_iff.mp hCross with ⟨hU,hW⟩ | ⟨hU,hW⟩
  · have hGap : 0 < u-w := by linarith
    exact ⟨⟨div_pos hU hGap,(div_lt_iff₀ hGap).mpr (by linarith)⟩,hGap.ne'⟩
  · have hGap : u-w < 0 := by linarith
    exact ⟨⟨div_pos_of_neg_of_neg hU hGap,(div_lt_iff_of_neg hGap).mpr (by linarith)⟩,hGap.ne⟩

private theorem ray_of_line {v a x : Point} (hX : a.1 ≠ v.1) (hLine : orient v a x = 0) :
    x = outwardRay v a ((x.1-a.1)/(a.1-v.1)) := by
  have hDenom := sub_ne_zero.mpr hX
  apply Prod.ext
  · change x.1 = a.1+(x.1-a.1)/(a.1-v.1)*(a.1-v.1)
    rw [div_mul_cancel₀ _ hDenom]
    ring
  · change x.2 = a.2+(x.1-a.1)/(a.1-v.1)*(a.2-v.2)
    field_simp [hDenom]
    unfold orient at hLine
    linear_combination hLine

/-- The computed pair describes precisely the noncollinear intersection
strictly inside the side and beyond the endpoint of the directed edge. -/
theorem raySideIntersection_exact {v a p q : Point} (hX : a.1 ≠ v.1) {t s : ℝ} :
    (raySideIntersection v a p q).out = some (t,s) ↔
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < s ∧ sideParameterPoint p q t = outwardRay v a s ∧
        ¬ (orient v a p = 0 ∧ orient v a q = 0) := by
  let u := orient v a p
  let w := orient v a q
  constructor
  · simp only [raySideIntersection]
    split_ifs with hCross hPositive
    · intro hEq
      dsimp only at hEq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
      have ⟨hT,hGap⟩ := crossingParameter hCross
      refine ⟨hT,hPositive,ray_of_line hX ?_,?_⟩
      · rw [parameter_orientation]
        change (1-u/(u-w))*u+(u/(u-w))*w = 0
        calc
          _ = u-(u/(u-w))*(u-w) := by ring
          _ = 0 := by rw [div_mul_cancel₀ _ (show u-w ≠ 0 from hGap),sub_self]
      · rintro ⟨hU,hW⟩
        simp [hU,hW] at hCross
    all_goals simp
  · rintro ⟨hT,hS,hPoint,hOff⟩
    have hLine : orient v a (sideParameterPoint p q t) = 0 := by
      rw [hPoint]
      change (a.1-v.1)*(a.2+s*(a.2-v.2)-v.2)-(a.2-v.2)*(a.1+s*(a.1-v.1)-v.1) = 0
      ring
    rw [parameter_orientation] at hLine
    change (1-t)*u+t*w = 0 at hLine
    have hCross : u*w < 0 := straddle_of_parameter_zero hT hOff hLine
    have hGap := (crossingParameter hCross).2
    have hParam : u/(u-w) = t := (div_eq_iff hGap).mpr (by linarith only [hLine])
    have hRay : ((sideParameterPoint p q t).1-a.1)/(a.1-v.1) = s := by
      rw [hPoint]
      apply (div_eq_iff (sub_ne_zero.mpr hX)).mpr
      change a.1+s*(a.1-v.1)-a.1 = _
      ring
    have hCross' : orient v a p*orient v a q < 0 := hCross
    have hParam' : orient v a p/(orient v a p-orient v a q) = t := hParam
    simp only [raySideIntersection,ite_eq_left hCross',hParam',hRay,ite_eq_left hS]

theorem raySideIntersection_steps (v a p q : Point) :
    (raySideIntersection v a p q).steps ≤ 48 := by
  simp only [raySideIntersection]
  split_ifs <;> simp

/-- Along one oriented side the order of two positive outgoing rays at
their common blocker is exactly their intersection-parameter order. -/
theorem raySideIntersection_order {a v₁ v₂ p q : Point} {t₁ t₂ s₁ s₂ : ℝ}
    (hSide : 0 < orient a p q) (hS₁ : 0 < s₁) (hS₂ : 0 < s₂)
    (hFirst : sideParameterPoint p q t₁ = outwardRay v₁ a s₁)
    (hSecond : sideParameterPoint p q t₂ = outwardRay v₂ a s₂) :
    t₁ < t₂ ↔ 0 < orient a v₁ v₂ := by
  have hOrder : (t₂-t₁)*orient a p q = (s₁*s₂)*orient a v₁ v₂ := by
    calc
      _ = orient a (sideParameterPoint p q t₁) (sideParameterPoint p q t₂) := by
        unfold sideParameterPoint orient
        change (t₂-t₁)*((p.1-a.1)*(q.2-a.2)-(p.2-a.2)*(q.1-a.1)) =
          ((1-t₁)*p.1+t₁*q.1-a.1)*((1-t₂)*p.2+t₂*q.2-a.2) -
          ((1-t₁)*p.2+t₁*q.2-a.2)*((1-t₂)*p.1+t₂*q.1-a.1)
        ring
      _ = _ := by
        rw [hFirst,hSecond]
        unfold outwardRay orient
        change (a.1+s₁*(a.1-v₁.1)-a.1)*(a.2+s₂*(a.2-v₂.2)-a.2) -
          (a.2+s₁*(a.2-v₁.2)-a.2)*(a.1+s₂*(a.1-v₂.1)-a.1) = _
        ring
  constructor
  · intro h
    have hPos := mul_pos (sub_pos.mpr h) hSide
    rw [hOrder] at hPos
    exact pos_of_mul_pos_right hPos (mul_nonneg hS₁.le hS₂.le)
  · intro h
    have hPos := mul_pos (mul_pos hS₁ hS₂) h
    rw [← hOrder] at hPos
    exact sub_pos.mp (pos_of_mul_pos_left hPos hSide.le)

end

end ConvexLean.PolygonVisibility.ParentJournal
