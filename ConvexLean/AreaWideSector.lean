import ConvexLean.AreaFanTriangle

/-! Geometric tests for two consecutive radial sectors. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle mem_interior_triangle_iff)

noncomputable section

private def rayPoint (p q : Point) (t : ℝ) : Point := p + t • (q - p)

private theorem orient_rayPoint (p a q : Point) (t : ℝ) :
    orient p a (rayPoint p q t) = t * orient p a q := by
  unfold orient rayPoint
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem orient_opposite (p a q : Point) : orient p a (rayPoint p q (-1)) = -orient p a q := by
  rw [orient_rayPoint, neg_mul, one_mul]

def InSector (p a b q : Point) : Prop :=
  0 < orient p a q ∧ orient p b q < 0

theorem intersect_radial_interiors {p a b c d q : Point}
    (hAB : 0 < orient p a b) (hCD : 0 < orient p c d)
    (h₁ : InSector p a b q) (h₂ : InSector p c d q) :
    ∃ x, x ∈ interior (triangle p a b) ∧ x ∈ interior (triangle p c d) := by
  let side (u v : Point) (t : ℝ) := orient u v (rayPoint p q t)
  have hCont (u v : Point) : Continuous (side u v) := by
    unfold side orient rayPoint
    fun_prop
  let good := {t : ℝ | 0 < side a b t} ∩ {t : ℝ | 0 < side c d t}
  have hOpen : IsOpen good := (isOpen_lt continuous_const (hCont a b)).inter (isOpen_lt continuous_const (hCont c d))
  have hSideZero (u v : Point) : side u v 0 = orient p u v := by
    simp only [side, rayPoint, zero_smul, add_zero]
    exact (orient_cycle p u v).symm
  have hZero : (0 : ℝ) ∈ good := by
    change 0 < side a b 0 ∧ 0 < side c d 0
    simpa only [hSideZero] using And.intro hAB hCD
  have hLim : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨t, ht, htPos⟩ := mem_closure_iff_nhds.mp hLim _ (hOpen.mem_nhds hZero)
  change 0 < t at htPos
  change 0 < side a b t ∧ 0 < side c d t at ht
  refine ⟨rayPoint p q t, ?_, ?_⟩
  · apply (mem_interior_triangle_iff hAB).mpr
    refine ⟨?_, ht.1, ?_⟩
    · rw [orient_rayPoint]; exact mul_pos htPos h₁.1
    · rw [orient_swap, orient_rayPoint]; exact neg_pos.mpr (mul_neg_of_pos_of_neg htPos h₁.2)
  · apply (mem_interior_triangle_iff hCD).mpr
    refine ⟨?_, ht.2, ?_⟩
    · rw [orient_rayPoint]; exact mul_pos htPos h₂.1
    · rw [orient_swap, orient_rayPoint]; exact neg_pos.mpr (mul_neg_of_pos_of_neg htPos h₂.2)

private theorem wide_balance (p a b c q : Point) :
    orient p b c * orient p a q + orient p c a * orient p b q + orient p a b * orient p c q = 0 := by
  unfold orient
  ring

private theorem wide_covers_of_middle_negative {p a b c q : Point}
    (hAB : 0 < orient p a b) (hBC : 0 < orient p b c) (hCA : 0 < orient p c a)
    (hA : orient p a q ≠ 0) (hB : orient p b q < 0) (hC : orient p c q ≠ 0) :
    InSector p a b q ∨ InSector p b c (rayPoint p q (-1)) := by
  rcases lt_or_gt_of_ne hA with hA' | hA'
  · rcases lt_or_gt_of_ne hC with hC' | hC'
    · have ha := mul_neg_of_pos_of_neg hBC hA'
      have hb := mul_neg_of_pos_of_neg hCA hB
      have hc := mul_neg_of_pos_of_neg hAB hC'
      linarith only [wide_balance p a b c q, ha, hb, hc]
    · right
      unfold InSector
      rw [orient_opposite, orient_opposite]
      exact ⟨neg_pos.mpr hB, neg_neg_of_pos hC'⟩
  · exact Or.inl ⟨hA', hB⟩

theorem wide_covers_one_direction {p a b c q : Point}
    (hAB : 0 < orient p a b) (hBC : 0 < orient p b c) (hWide : orient p a c < 0)
    (hA : orient p a q ≠ 0) (hB : orient p b q ≠ 0) (hC : orient p c q ≠ 0) :
    (InSector p a b q ∨ InSector p b c q) ∨
    (InSector p a b (rayPoint p q (-1)) ∨ InSector p b c (rayPoint p q (-1))) := by
  have hCA : 0 < orient p c a := by rw [orient_swap_last]; exact neg_pos.mpr hWide
  rcases lt_or_gt_of_ne hB with hB' | hB'
  · exact (wide_covers_of_middle_negative hAB hBC hCA hA hB' hC).elim
      (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inr h))
  · let r := rayPoint p q (-1)
    have hOpp (x : Point) : orient p x r = -orient p x q := orient_opposite p x q
    have hInverse : rayPoint p r (-1) = q := by
      unfold r rayPoint
      ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
    rcases wide_covers_of_middle_negative hAB hBC hCA
      (by rw [hOpp]; exact neg_ne_zero.mpr hA) (by rw [hOpp]; exact neg_neg_of_pos hB')
      (by rw [hOpp]; exact neg_ne_zero.mpr hC) with hRight | hLeft
    · exact Or.inr (Or.inl hRight)
    · rw [hInverse] at hLeft
      exact Or.inl (Or.inr hLeft)

private def sectorProbe (p a b : Point) (t : ℝ) : Point := a + t • (b - p)

private theorem sectorProbe_orient (p a b z : Point) (t : ℝ) :
    orient p z (sectorProbe p a b t) = orient p z a + t * orient p z b := by
  unfold orient sectorProbe
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem probe_forbidden_finite {p a b z : Point} (hAB : 0 < orient p a b) (hz : z ≠ p) :
    {t : ℝ | orient p z (sectorProbe p a b t) = 0}.Finite := by
  by_cases hB : orient p z b = 0
  · have hA : orient p z a ≠ 0 := by
      intro hA
      have hx : (a.1 - p.1) * orient p z b - (b.1 - p.1) * orient p z a =
          (z.1 - p.1) * orient p a b := by unfold orient; ring
      have hy : (a.2 - p.2) * orient p z b - (b.2 - p.2) * orient p z a =
          (z.2 - p.2) * orient p a b := by unfold orient; ring
      simp only [hA, hB, mul_zero, sub_zero] at hx hy
      apply hz
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_right hAB.ne'))
        (sub_eq_zero.mp ((mul_eq_zero.mp hy.symm).resolve_right hAB.ne'))
    apply Set.finite_empty.subset
    intro t ht
    change orient p z (sectorProbe p a b t) = 0 at ht
    rw [sectorProbe_orient, hB, mul_zero, add_zero] at ht
    exact (hA ht).elim
  · refine (Set.finite_singleton (-orient p z a / orient p z b)).subset ?_
    intro t ht
    change orient p z (sectorProbe p a b t) = 0 at ht
    rw [sectorProbe_orient] at ht
    exact Set.mem_singleton_iff.mpr ((eq_div_iff hB).mpr (by linarith only [ht]))

theorem wide_probe_opposites {p a b c d e f : Point}
    (hAB : 0 < orient p a b) (hWide : orient p a c < 0) (hd : d ≠ p) (he : e ≠ p) (hf : f ≠ p) :
    ∃ q, InSector p a b q ∧ InSector p b c (rayPoint p q (-1)) ∧
      orient p d q ≠ 0 ∧ orient p e q ≠ 0 ∧ orient p f q ≠ 0 := by
  let after (u : Point) (t : ℝ) := orient p u (rayPoint p (sectorProbe p a b t) (-1))
  have hCont (u : Point) : Continuous (after u) := by
    unfold after orient rayPoint sectorProbe
    fun_prop
  let good := {t : ℝ | 0 < after b t} ∩ {t : ℝ | after c t < 0}
  have hOpen : IsOpen good := (isOpen_lt continuous_const (hCont b)).inter (isOpen_lt (hCont c) continuous_const)
  have hGood : (0 : ℝ) ∈ good := by
    change 0 < after b 0 ∧ after c 0 < 0
    simp only [after, sectorProbe, zero_smul, add_zero, orient_opposite,
      orient_swap_last p b a, orient_swap_last p c a, neg_neg]
    exact ⟨hAB, hWide⟩
  obtain ⟨radius, hRadius, hBall⟩ := Metric.isOpen_iff.mp hOpen 0 hGood
  let bad := {t : ℝ | orient p d (sectorProbe p a b t) = 0} ∪
    {t : ℝ | orient p e (sectorProbe p a b t) = 0} ∪ {t : ℝ | orient p f (sectorProbe p a b t) = 0}
  have hFinite : bad.Finite := ((probe_forbidden_finite hAB hd).union (probe_forbidden_finite hAB he)).union
    (probe_forbidden_finite hAB hf)
  obtain ⟨t, ht, hNot⟩ := (Set.Ioo_infinite hRadius).exists_notMem_finite hFinite
  have hg : t ∈ good := hBall (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2)
  have hAfter : InSector p b c (rayPoint p (sectorProbe p a b t) (-1)) := hg
  have self (u : Point) : orient p u u = 0 := by unfold orient; ring
  have hBefore : InSector p a b (sectorProbe p a b t) := by
    unfold InSector
    rw [sectorProbe_orient, sectorProbe_orient, self, self, zero_add, mul_zero, add_zero,
      orient_swap_last p b a]
    exact ⟨mul_pos ht.1 hAB, neg_neg_of_pos hAB⟩
  exact ⟨sectorProbe p a b t, hBefore, hAfter, (fun h => hNot (Or.inl (Or.inl h))),
    (fun h => hNot (Or.inl (Or.inr h))), (fun h => hNot (Or.inr h))⟩

theorem wide_sectors_overlap {p a b c d e f : Point} (hAB : 0 < orient p a b) (hBC : 0 < orient p b c)
    (hDE : 0 < orient p d e) (hEF : 0 < orient p e f)
    (hABC : orient p a c < 0) (hDEF : orient p d f < 0) :
    ∃ x, x ∈ (interior (triangle p a b) ∪ interior (triangle p b c)) ∧
      x ∈ (interior (triangle p d e) ∪ interior (triangle p e f)) := by
  have hd : d ≠ p := fun h => by subst d; simp [orient] at hDE
  have he : e ≠ p := fun h => by subst e; simp [orient] at hEF
  have hf : f ≠ p := fun h => by subst f; simp [orient] at hDEF
  obtain ⟨q, hPos, hNeg, hD, hE, hF⟩ := wide_probe_opposites hAB hABC hd he hf
  rcases wide_covers_one_direction hDE hEF hDEF hD hE hF with (hq | hq) | (hr | hr)
  · obtain ⟨x, hx, hy⟩ := intersect_radial_interiors hAB hDE hPos hq
    exact ⟨x, Or.inl hx, Or.inl hy⟩
  · obtain ⟨x, hx, hy⟩ := intersect_radial_interiors hAB hEF hPos hq
    exact ⟨x, Or.inl hx, Or.inr hy⟩
  · obtain ⟨x, hx, hy⟩ := intersect_radial_interiors hBC hDE hNeg hr
    exact ⟨x, Or.inr hx, Or.inl hy⟩
  · obtain ⟨x, hx, hy⟩ := intersect_radial_interiors hBC hEF hNeg hr
    exact ⟨x, Or.inr hx, Or.inr hy⟩

end
end ConvexLean.AreaPointLocation
