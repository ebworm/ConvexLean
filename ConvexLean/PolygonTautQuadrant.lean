import ConvexLean.PolygonRadial

/-! Which positive combinations enter the intersection of two open half-planes. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

def crossesOpenQuadrant (a b c d : ℝ) : Prop :=
  (a < 0 ∧ d < 0 ∧ b*c < a*d) ∨ (b < 0 ∧ c < 0 ∧ a*d < b*c)

private theorem one_orientation_mixes {a b c d : ℝ} (ha : a < 0) (hd : d < 0)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    b*c < a*d ↔ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r+s = 1 ∧ r*a+s*b < 0 ∧ r*c+s*d < 0 := by
  have hL : 0 < b-a := sub_pos.mpr (ha.trans_le hb)
  have hU : 0 < c-d := sub_pos.mpr (hd.trans_le hc)
  constructor
  · intro hDet
    have hOrder : b/(b-a) < -d/(c-d) := by
      apply (div_lt_div_iff₀ hL hU).mpr
      nlinarith only [hDet]
    obtain ⟨r,hrL,hrU⟩ := exists_between hOrder
    have hLo : 0 ≤ b/(b-a) := div_nonneg hb hL.le
    have hHi : -d/(c-d) ≤ 1 := (div_le_iff₀ hU).mpr (by linarith)
    have hrPos := hLo.trans_lt hrL
    have hrOne := hrU.trans_le hHi
    have h1 := (div_lt_iff₀ hL).mp hrL
    have h2 := (lt_div_iff₀ hU).mp hrU
    exact ⟨r,1-r,hrPos,sub_pos.mpr hrOne,by ring,by nlinarith only [h1],by nlinarith only [h2]⟩
  · rintro ⟨r,s,_,_,hs,h1,h2⟩
    rw [show s = 1-r by linarith] at h1 h2
    have hLo : b/(b-a) < r := (div_lt_iff₀ hL).mpr (by nlinarith only [h1])
    have hHi : r < -d/(c-d) := (lt_div_iff₀ hU).mpr (by nlinarith only [h2])
    have hProd := (div_lt_div_iff₀ hL hU).mp (hLo.trans hHi)
    nlinarith only [hProd]

theorem crossesOpenQuadrant_iff {a b c d : ℝ} (hLeft : 0 ≤ a ∨ 0 ≤ c) (hRight : 0 ≤ b ∨ 0 ≤ d) :
    crossesOpenQuadrant a b c d ↔ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r+s = 1 ∧ r*a+s*b < 0 ∧ r*c+s*d < 0 := by
  constructor
  · rintro (⟨ha,hd,h⟩ | ⟨hb,hc,h⟩)
    · exact (one_orientation_mixes ha hd (hRight.resolve_right hd.not_ge) (hLeft.resolve_left ha.not_ge)).mp h
    · obtain ⟨s,r,hs,hr,hSum,hX,hY⟩ :=
        (one_orientation_mixes hb hc (hLeft.resolve_right hc.not_ge) (hRight.resolve_left hb.not_ge)).mp h
      exact ⟨r,s,hr,hs,by linarith,by linarith,by linarith⟩
  · rintro ⟨r,s,hr,hs,hSum,hX,hY⟩
    have neg_from_mix {x y : ℝ} (hMix : r*x+s*y < 0) : x < 0 ∨ y < 0 := by
      by_contra! h
      exact hMix.not_ge (add_nonneg (mul_nonneg hr.le h.1) (mul_nonneg hs.le h.2))
    rcases neg_from_mix hX with ha | hb
    · have hc := hLeft.resolve_left ha.not_ge
      have hd := (neg_from_mix hY).resolve_left hc.not_gt
      have hb := hRight.resolve_right hd.not_ge
      exact Or.inl ⟨ha,hd,(one_orientation_mixes ha hd hb hc).mpr ⟨r,s,hr,hs,hSum,hX,hY⟩⟩
    · have hd := hRight.resolve_left hb.not_ge
      have hc := (neg_from_mix hY).resolve_right hd.not_gt
      have ha := hLeft.resolve_right hc.not_ge
      exact Or.inr ⟨hb,hc,(one_orientation_mixes hb hc ha hd).mpr
        ⟨s,r,hs,hr,by linarith,by linarith,by linarith⟩⟩

theorem crossesOpenQuadrant_scale (a b c d : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    crossesOpenQuadrant (u*a) (v*b) (u*c) (v*d) ↔ crossesOpenQuadrant a b c d := by
  have hPos := mul_pos hu hv
  have hSign (s x : ℝ) (hs : 0 < s) : s*x < 0 ↔ x < 0 := by
    rw [← not_le, mul_nonneg_iff_of_pos_left hs, not_le]
  have hCompare (x y : ℝ) : (u*v)*x < (u*v)*y ↔ x < y := by
    refine ⟨?_,fun h => mul_lt_mul_of_pos_left h hPos⟩
    intro h
    by_contra! hOpposite
    exact h.not_ge (mul_le_mul_of_nonneg_left hOpposite hPos.le)
  have hFirst : (v*b)*(u*c) < (u*a)*(v*d) ↔ b*c < a*d := by
    rw [show (v*b)*(u*c) = (u*v)*(b*c) by ring,show (u*a)*(v*d) = (u*v)*(a*d) by ring,
      hCompare]
  have hSecond : (u*a)*(v*d) < (v*b)*(u*c) ↔ a*d < b*c := by
    rw [show (u*a)*(v*d) = (u*v)*(a*d) by ring,show (v*b)*(u*c) = (u*v)*(b*c) by ring,
      hCompare]
  simp only [crossesOpenQuadrant,hSign _ _ hu,hSign _ _ hv,hFirst,hSecond]

end ConvexLean.PolygonVisibility.ParentJournal
