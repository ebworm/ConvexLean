import ConvexLean.PolygonMonotoneSlab

/-! The two consecutive sides of a sweep slab stay consecutive throughout the slab. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

def spansColumn (P : Input n) (next : Fin n → Fin n) (x : ℝ) (e : Fin n) : Prop :=
  min (P.pt e).1 (P.pt (next e)).1 < x ∧ x < max (P.pt e).1 (P.pt (next e)).1

private theorem height_swap {p q : Point} (hNe : q.1 ≠ p.1) (x : ℝ) : height q p x = height p q x := by
  unfold height
  rw [← slope_symm p q]
  linear_combination -(slope_mul_dx hNe)

private theorem height_point_on_side {p q : Point} (hNe : q.1 ≠ p.1) {x : ℝ}
    (hMin : min p.1 q.1 < x) (hMax : x < max p.1 q.1) :
    (x,height p q x) ∈ segment ℝ p q := by
  rcases lt_or_gt_of_ne hNe with h | h
  · rw [min_eq_right h.le] at hMin
    rw [max_eq_left h.le] at hMax
    rw [segment_symm, ← height_swap hNe]
    exact vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) h hMin.le hMax.le
  · rw [min_eq_left h.le] at hMin
    rw [max_eq_right h.le] at hMax
    exact vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) h hMin.le hMax.le

theorem side_height_of_point {p q z : Point} (hNe : q.1 ≠ p.1) (hz : z ∈ segment ℝ p q) :
    z.2 = height p q z.1 := by
  have hLine := segment_collinear hz
  rw [orient_eq_height hNe] at hLine
  exact sub_eq_zero.mp ((mul_eq_zero.mp hLine).resolve_left (sub_ne_zero.mpr hNe))

theorem side_height_on_column (B : S.CyclicBoundary) (hX : Function.Injective fun i => (P.pt i).1)
    {e : Fin n} {x : ℝ} (he : spansColumn P B.next x e) :
    (x,lowerHeight P B.next e x) ∈ segment ℝ (P.pt e) (P.pt (B.next e)) :=
  height_point_on_side (fun h => S.distinctEndpoints _ (B.outgoing e) (hX h).symm) he.1 he.2

theorem spans_of_side_point (B : S.CyclicBoundary) {e : Fin n} {z : Point}
    (hGeneric : ∀ v, z.1 ≠ (P.pt v).1) (hz : z ∈ segment ℝ (P.pt e) (P.pt (B.next e))) :
    spansColumn P B.next z.1 e := by
  let p := P.pt e
  let q := P.pt (B.next e)
  obtain ⟨r,s,hr,hs,hSum,he⟩ := hz
  have hx : r*p.1+s*q.1=z.1 := congrArg Prod.fst he
  have hMinEq : r * min p.1 q.1 + s * min p.1 q.1 = min p.1 q.1 := by rw [← add_mul,hSum,one_mul]
  have hMaxEq : r * max p.1 q.1 + s * max p.1 q.1 = max p.1 q.1 := by rw [← add_mul,hSum,one_mul]
  have hLo : min p.1 q.1 ≤ z.1 := hMinEq ▸ hx ▸ add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hr) (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)
  have hHi : z.1 ≤ max p.1 q.1 := hMaxEq ▸ hx ▸ add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hr) (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
  have hMinNe : min p.1 q.1 ≠ z.1 := by
    rcases le_total p.1 q.1 with h | h
    · rw [min_eq_left h]
      exact (hGeneric e).symm
    · rw [min_eq_right h]
      exact (hGeneric (B.next e)).symm
  have hMaxNe : z.1 ≠ max p.1 q.1 := by
    rcases le_total p.1 q.1 with h | h
    · rw [max_eq_right h]
      exact hGeneric (B.next e)
    · rw [max_eq_left h]
      exact hGeneric e
  exact ⟨lt_of_le_of_ne hLo hMinNe, lt_of_le_of_ne hHi hMaxNe⟩

theorem spans_across_slab {next : Fin n → Fin n} {lo hi x y : ℝ}
    (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo lo hi) (hx : x ∈ Set.Ioo lo hi) (hy : y ∈ Set.Ioo lo hi)
    (e : Fin n) : spansColumn P next x e ↔ spansColumn P next y e := by
  have stable (x y : ℝ) (hx : x ∈ Set.Ioo lo hi) (hy : y ∈ Set.Ioo lo hi) (h : spansColumn P next x e) :
      spansColumn P next y e := by
    have hLe (i : Fin n) (hix : (P.pt i).1 < x) : (P.pt i).1 ≤ lo :=
      le_of_not_gt fun hLo => hNo i ⟨hLo,hix.trans hx.2⟩
    have hGe (i : Fin n) (hix : x < (P.pt i).1) : hi ≤ (P.pt i).1 :=
      le_of_not_gt fun hHi => hNo i ⟨hx.1.trans hix,hHi⟩
    have ⟨hMin,hMax⟩ := h
    exact ⟨(min_lt_iff.mp hMin).elim
      (fun h => (min_le_left _ _).trans_lt ((hLe _ h).trans_lt hy.1))
      (fun h => (min_le_right _ _).trans_lt ((hLe _ h).trans_lt hy.1)),
      (lt_max_iff.mp hMax).elim
        (fun h => (hy.2.trans_le (hGe _ h)).trans_le (le_max_left _ _))
        (fun h => (hy.2.trans_le (hGe _ h)).trans_le (le_max_right _ _))⟩
  exact ⟨stable x y hx hy, stable y x hy hx⟩

theorem side_order_fixed (B : S.CyclicBoundary) (hX : Function.Injective fun i => (P.pt i).1)
    {lo hi x y : ℝ} (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo lo hi)
    (hx : x ∈ Set.Ioo lo hi) (hy : y ∈ Set.Ioo lo hi)
    {e f : Fin n} (he : spansColumn P B.next x e) (hf : spansColumn P B.next x f)
    (hOrder : lowerHeight P B.next e x < lowerHeight P B.next f x) :
    lowerHeight P B.next e y < lowerHeight P B.next f y := by
  let d (u : ℝ) := lowerHeight P B.next e u - lowerHeight P B.next f u
  have hCont : Continuous d := by unfold d lowerHeight height; fun_prop
  have hxD : d x < 0 := sub_neg.mpr hOrder
  by_contra! hReverse
  have hyD : 0 ≤ d y := sub_nonneg.mpr hReverse
  have hZero : ∃ z ∈ Set.Ioo lo hi, d z = 0 := by
    rcases le_total x y with hXY | hYX
    · obtain ⟨z,hz,hzD⟩ := intermediate_value_Icc hXY hCont.continuousOn
        (show 0 ∈ Set.Icc (d x) (d y) from ⟨hxD.le, hyD⟩)
      exact ⟨z, ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩, hzD⟩
    · obtain ⟨z,hz,hzD⟩ := intermediate_value_Icc hYX hCont.neg.continuousOn
        (show 0 ∈ Set.Icc (-d y) (-d x) from ⟨neg_nonpos.mpr hyD, neg_nonneg.mpr hxD.le⟩)
      exact ⟨z, ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩, neg_eq_zero.mp hzD⟩
  obtain ⟨z, hz, hzD⟩ := hZero
  let w : Point := (z, lowerHeight P B.next e z)
  have hNotVertex (v : Fin n) : w ≠ P.pt v := by
    intro h
    have hV : z = (P.pt v).1 := congrArg Prod.fst h
    exact hNo v (hV ▸ hz)
  have hEZ := (spans_across_slab hNo hx hz e).mp he
  have hFZ := (spans_across_slab hNo hx hz f).mp hf
  have hE : w ∈ segment ℝ (P.pt e) (P.pt (B.next e)) := height_point_on_side
    (fun h => S.distinctEndpoints _ (B.outgoing e) (hX h).symm) hEZ.1 hEZ.2
  have hF : w ∈ segment ℝ (P.pt f) (P.pt (B.next f)) := by
    change (z, lowerHeight P B.next e z) ∈ _
    rw [sub_eq_zero.mp hzD]
    exact height_point_on_side (fun h => S.distinctEndpoints _ (B.outgoing f) (hX h).symm) hFZ.1 hFZ.2
  have hEq := congrArg Prod.fst (S.uniqueSide _ (B.outgoing e) _ (B.outgoing f) w hNotVertex hE hF)
  change e = f at hEq
  subst f
  exact (lt_irrefl _) hOrder

theorem side_heights_distinct (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {e f : Fin n} (hNe : e ≠ f) {x : ℝ}
    (he : spansColumn P B.next x e) (hf : spansColumn P B.next x f) :
    lowerHeight P B.next e x ≠ lowerHeight P B.next f x := by
  intro hEq
  let z : Point := (x, lowerHeight P B.next e x)
  have hE : z ∈ segment ℝ (P.pt e) (P.pt (B.next e)) := height_point_on_side
    (fun h => S.distinctEndpoints _ (B.outgoing e) (hX h).symm) he.1 he.2
  have hF : z ∈ segment ℝ (P.pt f) (P.pt (B.next f)) := by
    change (x, lowerHeight P B.next e x) ∈ _
    rw [hEq]
    exact height_point_on_side (fun h => S.distinctEndpoints _ (B.outgoing f) (hX h).symm) hf.1 hf.2
  have hNonvertex (v : Fin n) (hv : z = P.pt v) : False := by
    have hOn : P.pt v ∈ segment ℝ (P.pt e) (P.pt (B.next e)) := hv ▸ hE
    have hvX : x = (P.pt v).1 := congrArg Prod.fst hv
    have hX1 : x ≠ (P.pt e).1 := by
      rcases le_total (P.pt e).1 (P.pt (B.next e)).1 with h | h
      · exact (show (P.pt e).1 < x by simpa only [min_eq_left h] using he.1).ne.symm
      · exact (show x < (P.pt e).1 by simpa only [max_eq_left h] using he.2).ne
    have hX2 : x ≠ (P.pt (B.next e)).1 := by
      rcases le_total (P.pt e).1 (P.pt (B.next e)).1 with h | h
      · exact (show x < (P.pt (B.next e)).1 by simpa only [max_eq_right h] using he.2).ne
      · exact (show (P.pt (B.next e)).1 < x by simpa only [min_eq_right h] using he.1).ne.symm
    rcases vertex_or_endpoint hGP (S.distinctEndpoints _ (B.outgoing e)) (segment_collinear hOn) with rfl | rfl
    · exact hX1 hvX
    · exact hX2 hvX
  exact hNe (congrArg Prod.fst (S.uniqueSide _ (B.outgoing e) _ (B.outgoing f) z hNonvertex hE hF))

theorem side_order_after_endpoint (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {e f : Fin n} {a b : ℝ} (hAB : a ≤ b)
    (hE : ∀ x ∈ Set.Ioc a b, spansColumn P B.next x e) (hF : ∀ x ∈ Set.Ioc a b, spansColumn P B.next x f)
    (hLo : lowerHeight P B.next e a < lowerHeight P B.next f a) :
    lowerHeight P B.next e b < lowerHeight P B.next f b := by
  have hNe : e ≠ f := fun h => (lt_irrefl _) (h ▸ hLo)
  by_contra! hHi
  let d (x : ℝ) := lowerHeight P B.next e x - lowerHeight P B.next f x
  have hc : Continuous d := by unfold d lowerHeight height; fun_prop
  obtain ⟨t, ht, hZero⟩ := intermediate_value_Icc hAB hc.continuousOn
    (show 0 ∈ Set.Icc (d a) (d b) from ⟨sub_nonpos.mpr hLo.le, sub_nonneg.mpr hHi⟩)
  have hAt : t ∈ Set.Ioc a b := by
    refine ⟨lt_of_le_of_ne ht.1 (fun h => ?_), ht.2⟩
    subst t
    exact hLo.ne (sub_eq_zero.mp hZero)
  exact side_heights_distinct B hGP hX hNe (hE t hAt) (hF t hAt) (sub_eq_zero.mp hZero)

theorem helperBand_of_consecutive_sides (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hX : Function.Injective fun i => (P.pt i).1) {lo hi sample : ℝ}
    (hSample : sample ∈ Set.Ioo lo hi) (hNo : ∀ i, ¬ (P.pt i).1 ∈ Set.Ioo lo hi)
    {e f : Fin n} (hLower : (P.pt e).1 < (P.pt (B.next e)).1)
    (he : spansColumn P B.next sample e) (hf : spansColumn P B.next sample f)
    (hOrder : lowerHeight P B.next e sample < lowerHeight P B.next f sample)
    (hConsecutive : ∀ u, spansColumn P B.next sample u →
      ¬ (lowerHeight P B.next e sample < lowerHeight P B.next u sample ∧
        lowerHeight P B.next u sample < lowerHeight P B.next f sample)) :
    helperBand lo hi (P.pt e) (P.pt (B.next e)) (P.pt f) (P.pt (B.next f)) ⊆ R := by
  apply helperBand_subset_region hLeft (B.outgoing e) (hSample.1.trans hSample.2)
  · intro x hx
    have h := (spans_across_slab hNo hSample hx e).mp he
    simpa only [spansColumn, min_eq_left hLower.le, max_eq_right hLower.le] using h
  · intro x hx
    have h := (spans_across_slab hNo hSample hx f).mp hf
    exact S.onFrontier _ (B.outgoing f) (height_point_on_side
      (fun h => S.distinctEndpoints _ (B.outgoing f) (hX h).symm) h.1 h.2)
  · exact fun x hx => side_order_fixed B hX hNo hSample hx he hf hOrder
  · intro x hx y hyLow hyHigh hFront
    obtain ⟨edge, heSide, hOn⟩ := S.cover (x,y) hFront
    let u := edge.1
    have hEdge : edge = (u,B.next u) := by
      rcases B.incident u edge heSide (Or.inl rfl) with h | h
      · exact (S.distinctEndpoints _ (B.incoming u) (congrArg Prod.fst h).symm).elim
      · exact h
    rw [hEdge] at hOn
    have hu := spans_of_side_point B (fun v h => hNo v (h ▸ hx)) hOn
    have hY : y = lowerHeight P B.next u x := side_height_of_point
      (fun h => S.distinctEndpoints _ (B.outgoing u) (hX h).symm) hOn
    rw [hY] at hyLow hyHigh
    have he' := (spans_across_slab hNo hSample hx e).mp he
    have hf' := (spans_across_slab hNo hSample hx f).mp hf
    exact hConsecutive u ((spans_across_slab hNo hSample hx u).mpr hu)
      ⟨side_order_fixed B hX hNo hx hSample he' hu hyLow, side_order_fixed B hX hNo hx hSample hu hf' hyHigh⟩

end
end ConvexLean.PolygonVisibility.MonotoneStatus
