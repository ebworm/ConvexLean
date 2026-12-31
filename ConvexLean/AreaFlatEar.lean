import ConvexLean.AreaConformFan

/-! A zero-angle residual fan edge leaves its center on the ear diagonal. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle)

theorem center_on_flat_diagonal {p a b c : Point} (hAB : 0 < orient p a b) (hBC : 0 < orient p b c)
    (hFlat : orient p a c = 0) : p ∈ openSegment ℝ a c := by
  have hLine : ∃ k : ℝ, c = p + k • (a - p) := by
    by_cases hx : a.1 - p.1 = 0
    · have hy : a.2 - p.2 ≠ 0 := by
        intro hy
        unfold orient at hAB
        rw [hx, hy, zero_mul, zero_mul, sub_self] at hAB
        exact lt_irrefl 0 hAB
      let k := (c.2 - p.2) / (a.2 - p.2)
      have hCX : c.1 - p.1 = 0 := by
        unfold orient at hFlat
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at hFlat
        exact (mul_eq_zero.mp hFlat).resolve_left hy
      have hCY : k * (a.2 - p.2) = c.2 - p.2 := div_mul_cancel₀ _ hy
      refine ⟨k, Prod.ext ?_ ?_⟩
      · change c.1 = p.1 + k * (a.1 - p.1)
        rw [hx, mul_zero, add_zero]
        exact sub_eq_zero.mp hCX
      · change c.2 = p.2 + k * (a.2 - p.2)
        rw [hCY]
        ring
    · let k := (c.1 - p.1) / (a.1 - p.1)
      have hCX : k * (a.1 - p.1) = c.1 - p.1 := div_mul_cancel₀ _ hx
      have hCY : k * (a.2 - p.2) = c.2 - p.2 := by
        unfold k
        rw [div_mul_eq_mul_div, div_eq_iff hx]
        unfold orient at hFlat
        linarith only [hFlat]
      refine ⟨k, Prod.ext ?_ ?_⟩
      · change c.1 = p.1 + k * (a.1 - p.1)
        rw [hCX]
        ring
      · change c.2 = p.2 + k * (a.2 - p.2)
        rw [hCY]
        ring
  obtain ⟨k, hk⟩ := hLine
  have hTurn : orient p b c = -(k * orient p a b) := by
    rw [hk]
    unfold orient
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hNeg : k < 0 := by
    by_contra! h
    have hp := mul_nonneg h hAB.le
    linarith only [hp, hBC, hTurn]
  have hd : 0 < 1 - k := by linarith
  refine ⟨-k / (1 - k), 1 / (1 - k), div_pos (neg_pos.mpr hNeg) hd, div_pos one_pos hd, ?_, ?_⟩
  · field_simp <;> ring
  · rw [hk]
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring

theorem replace_flat_radial_ear {p a b c : Point} (hAB : 0 < orient p a b) (hBC : 0 < orient p b c)
    (hFlat : orient p a c = 0) (hCorner : 0 < orient a b c) :
    triangle p a b ∪ triangle p b c = triangle a b c := by
  have hp := center_on_flat_diagonal hAB hBC hFlat
  have hBCA : 0 < orient b c a := by rw [← orient_cycle a b c]; exact hCorner
  rw [openSegment_symm] at hp
  calc
    _ = triangle b p a ∪ triangle b c p := by rw [Projection.triangle_rotate b p a, Projection.triangle_rotate p b c]
    _ = triangle b c a := (Set.union_comm _ _).trans (triangle_side_split hBCA hp).symm
    _ = _ := (Projection.triangle_rotate a b c).symm

private theorem radial_halfplane_identity (p a b c d : Point) :
    dot d (b - p) * orient p a c =
      dot d (c - p) * orient p a b + dot d (a - p) * orient p b c := by
  unfold dot orient
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

theorem halfplane_skip_nonnegative {p a b c d : Point}
    (hAB : 0 < orient p a b) (hBC : 0 < orient p b c)
    (ha : 0 ≤ dot d (a - p)) (hb : 0 < dot d (b - p)) (hc : 0 ≤ dot d (c - p)) : 0 ≤ orient p a c := by
  apply nonneg_of_mul_nonneg_right ?_ hb
  rw [radial_halfplane_identity]
  exact add_nonneg (mul_nonneg hc hAB.le) (mul_nonneg ha hBC.le)

theorem halfplane_skip_positive {p a b c d : Point}
    (hAB : 0 < orient p a b) (hBC : 0 < orient p b c)
    (ha : 0 ≤ dot d (a - p)) (hb : 0 < dot d (b - p)) (hc : 0 ≤ dot d (c - p))
    (hStrict : 0 < dot d (a - p) ∨ 0 < dot d (c - p)) : 0 < orient p a c := by
  apply pos_of_mul_pos_right ?_ hb.le
  rw [radial_halfplane_identity]
  rcases hStrict with hA | hC
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hc hAB.le) (mul_pos hA hBC)
  · exact add_pos_of_pos_of_nonneg (mul_pos hC hAB) (mul_nonneg ha hBC.le)

end ConvexLean.AreaPointLocation
