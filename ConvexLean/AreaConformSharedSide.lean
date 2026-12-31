import ConvexLean.AreaConformNeighbor

/-! Two triangles sharing part of a side fill a neighborhood of every point in the shared part. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle mem_triangle_iff)

private theorem parallel_scale {a b d e : Point} (hab : a ≠ b) (hde : d ≠ e)
    (hParallel : (b.1 - a.1) * (e.2 - d.2) - (b.2 - a.2) * (e.1 - d.1) = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ e - d = k • (b - a) := by
  by_cases hx : b.1 - a.1 = 0
  · have hy : b.2 - a.2 ≠ 0 := fun h => hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp h).symm)
    have ex : e.1 - d.1 = 0 := by
      rw [hx, zero_mul, zero_sub, neg_eq_zero] at hParallel
      exact (mul_eq_zero.mp hParallel).resolve_left hy
    let k := (e.2 - d.2) / (b.2 - a.2)
    have hY : k * (b.2 - a.2) = e.2 - d.2 := div_mul_cancel₀ _ hy
    have ek : e.2 - d.2 ≠ 0 := fun h => hde (Prod.ext (sub_eq_zero.mp ex).symm (sub_eq_zero.mp h).symm)
    refine ⟨k, div_ne_zero ek hy, Prod.ext ?_ hY.symm⟩
    change e.1 - d.1 = k * (b.1 - a.1)
    rw [ex, hx, mul_zero]
  · let k := (e.1 - d.1) / (b.1 - a.1)
    have hX : k * (b.1 - a.1) = e.1 - d.1 := div_mul_cancel₀ _ hx
    have hY : e.2 - d.2 = k * (b.2 - a.2) := by
      unfold k
      field_simp [hx]
      nlinarith only [hParallel]
    have ek : e.1 - d.1 ≠ 0 := by
      intro h
      have he : k = 0 := by unfold k; rw [h, zero_div]
      rw [he, zero_mul] at hY
      exact hde (Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp hY).symm)
    exact ⟨k, div_ne_zero ek hx, Prod.ext hX.symm hY⟩

private theorem orient_scaled_of_shared {a b d e q : Point} {k : ℝ} (hScale : e - d = k • (b - a))
    (hAB : orient a b q = 0) (hDE : orient d e q = 0) (z : Point) : orient d e z = k * orient a b z := by
  have hX : e.1 - d.1 = k * (b.1 - a.1) := congrArg Prod.fst hScale
  have hY : e.2 - d.2 = k * (b.2 - a.2) := congrArg Prod.snd hScale
  unfold orient at hAB hDE ⊢
  linear_combination hDE - k * hAB + (z.2 - q.2) * hX - (z.1 - q.1) * hY

private theorem orient_isOpen (a b : Point) : IsOpen {z | 0 < orient a b z} := by
  have hCont : Continuous (orient a b) := by unfold orient; fun_prop
  exact isOpen_lt continuous_const hCont

theorem shared_open_sides_interior {T U : Triangle} {q : Point}
    (hSep : Disjoint (interior T.closed) (interior U.closed))
    (hT : q ∈ openSegment ℝ T.a T.b) (hU : q ∈ openSegment ℝ U.a U.b) :
    q ∈ interior (T.closed ∪ U.closed) := by
  have hParallel := separated_open_sides_parallel T.positive U.positive hSep hT hU
  obtain ⟨k, hk, hScale⟩ := parallel_scale T.ne_ab U.ne_ab hParallel
  have hNegative : k < 0 := by
    rcases lt_or_gt_of_ne hk with h | h
    · exact h
    · obtain ⟨z, hzT, hzU⟩ := same_direction_sides_overlap T.positive U.positive h hScale hT hU
      exact (Set.disjoint_left.mp hSep hzT hzU).elim
  obtain ⟨hAB, hBC, hCA⟩ := open_side_signs T.positive hT
  obtain ⟨hDE, hEF, hFD⟩ := open_side_signs U.positive hU
  let G := ({z : Point | 0 < orient T.b T.c z} ∩ {z : Point | 0 < orient T.c T.a z}) ∩
    ({z : Point | 0 < orient U.b U.c z} ∩ {z : Point | 0 < orient U.c U.a z})
  have hG : IsOpen G := ((orient_isOpen _ _).inter (orient_isOpen _ _)).inter ((orient_isOpen _ _).inter (orient_isOpen _ _))
  apply interior_maximal _ hG (show q ∈ G from ⟨⟨hBC, hCA⟩, hEF, hFD⟩)
  rintro z ⟨⟨hzBC, hzCA⟩, hzEF, hzFD⟩
  rcases le_total 0 (orient T.a T.b z) with h | h
  · exact Or.inl ((mem_triangle_iff T.positive).mpr ⟨h, hzBC.le, hzCA.le⟩)
  · have hOther : 0 ≤ orient U.a U.b z := by
      rw [orient_scaled_of_shared hScale hAB hDE]
      exact mul_nonneg_of_nonpos_of_nonpos hNegative.le h
    exact Or.inr ((mem_triangle_iff U.positive).mpr ⟨hOther, hzEF.le, hzFD.le⟩)

theorem third_triangle_avoids_shared_open_sides {T U V : Triangle} {q : Point}
    (hTU : Disjoint (interior T.closed) (interior U.closed))
    (hVT : Disjoint (interior V.closed) (interior T.closed))
    (hVU : Disjoint (interior V.closed) (interior U.closed))
    (hT : q ∈ openSegment ℝ T.a T.b) (hU : q ∈ openSegment ℝ U.a U.b) : q ∉ V.closed := by
  intro hq
  have hBoth := shared_open_sides_interior hTU hT hU
  obtain ⟨x, hx, hxV⟩ := mem_closure_iff_nhds.mp (Triangle.mem_closure_interior hq) _ (isOpen_interior.mem_nhds hBoth)
  rcases interior_subset hx with hxT | hxU
  · exact Set.disjoint_left.mp (Triangle.interior_disjoint_closed hVT) hxV hxT
  · exact Set.disjoint_left.mp (Triangle.interior_disjoint_closed hVU) hxV hxU

end ConvexLean.AreaPointLocation
