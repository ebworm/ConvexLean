import ConvexLean.PolygonHalfEdgeCorner

namespace ConvexLean.PolygonVisibility.HalfEdge

noncomputable section

def polarFrom (p a : Point) : Nat ×ₗ ℝ := toLex ((if p.1 < a.1 then 0 else 1),slope p a)

def cyclicBetween {α : Type} [LT α] (first test last : α) : Prop :=
  (first < test ∧ test < last) ∨ (last < first ∧ (first < test ∨ test < last))

private theorem orient_radial_factor (p a b : Point) (ha : a.1 ≠ p.1) (hb : b.1 ≠ p.1) :
    orient p a b = ((a.1-p.1)*(b.1-p.1))*(slope p b-slope p a) := by
  have hA := slope_mul_dx (a := p) (b := a) ha
  have hB := slope_mul_dx (a := p) (b := b) hb
  unfold orient
  linear_combination (b.1-p.1)*hA-(a.1-p.1)*hB

theorem orient_positive_slope_order (p a b : Point) (ha : a.1 ≠ p.1) (hb : b.1 ≠ p.1) :
    0 < orient p a b ↔
      if (p.1 < a.1 ↔ p.1 < b.1) then slope p a < slope p b else slope p b < slope p a := by
  rw [orient_radial_factor p a b ha hb]
  by_cases hA : p.1 < a.1 <;> by_cases hB : p.1 < b.1
  · have hPos := mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)
    rw [mul_pos_iff_of_pos_left hPos,sub_pos]
    simp [hA,hB]
  · have hB' := lt_of_le_of_ne (le_of_not_gt hB) hb
    have hNeg := mul_neg_of_pos_of_neg (sub_pos.mpr hA) (sub_neg.mpr hB')
    simp [mul_pos_iff,hNeg,hNeg.not_gt,hA,hB,sub_neg]
  · have hA' := lt_of_le_of_ne (le_of_not_gt hA) ha
    have hNeg := mul_neg_of_neg_of_pos (sub_neg.mpr hA') (sub_pos.mpr hB)
    simp [mul_pos_iff,hNeg,hNeg.not_gt,hA,hB,sub_neg]
  · have hA' := lt_of_le_of_ne (le_of_not_gt hA) ha
    have hB' := lt_of_le_of_ne (le_of_not_gt hB) hb
    have hPos := mul_pos_of_neg_of_neg (sub_neg.mpr hA') (sub_neg.mpr hB')
    rw [mul_pos_iff_of_pos_left hPos,sub_pos]
    simp [hA,hB]

theorem slope_ne_of_orient_nonzero {p a b : Point} (ha : a.1 ≠ p.1) (hb : b.1 ≠ p.1)
    (h : orient p a b ≠ 0) : slope p a ≠ slope p b := by
  intro hs
  exact h (by rw [orient_radial_factor p a b ha hb,hs,sub_self,mul_zero])

/-- The angular interval starts at the outgoing edge and ends at the
    reverse of the incoming edge. It may wrap around the sorted rows. -/
theorem cyclicBetween_iff_strictCorner (a p b x : Point)
    (ha : a.1 ≠ p.1) (hb : b.1 ≠ p.1) (hx : x.1 ≠ p.1)
    (hab : slope p a ≠ slope p b) :
    cyclicBetween (polarFrom p b) (polarFrom p x) (polarFrom p a) ↔ strictCorner a p b x := by
  simp only [strictCorner,orient_cycle a p b,orient_cycle a p x,
    orient_positive_slope_order p b a hb ha,orient_positive_slope_order p x a hx ha,orient_positive_slope_order p b x hb hx]
  by_cases hA : p.1 < a.1 <;> by_cases hB : p.1 < b.1 <;> by_cases hX : p.1 < x.1 <;>
    simp only [cyclicBetween,polarFrom,Prod.Lex.toLex_lt_toLex,hA,hB,hX,ite_true,ite_false,
      true_iff,false_iff,not_true_eq_false,zero_lt_one,Nat.lt_irrefl,one_ne_zero,zero_ne_one,
      false_and,true_and,false_or,or_false,and_true] <;>
    grind [lt_or_gt_of_ne]

end
end ConvexLean.PolygonVisibility.HalfEdge
