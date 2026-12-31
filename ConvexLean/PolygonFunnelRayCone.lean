import ConvexLean.PolygonFunnelRayGenuine

/-! The proper intersections in a counterclockwise sweep are the
outgoing rays whose supporting lines bracket the side strictly. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

theorem ray_side_orientation_factors {v a p q : Point} {t s : ℝ}
    (hRay : sideParameterPoint p q t = outwardRay v a s) :
    s*orient v a p = -t*orient a p q ∧ s*orient v a q = (1-t)*orient a p q := by
  have hEval (b : Point) : orient a b (outwardRay v a s) = -s*orient v a b := by
    unfold outwardRay orient
    change (b.1-a.1)*(a.2+s*(a.2-v.2)-a.2)-(b.2-a.2)*(a.1+s*(a.1-v.1)-a.1) = _
    ring
  have hP : orient a p (sideParameterPoint p q t) = t*orient a p q := by
    unfold sideParameterPoint
    rw [orientation_combination _ _ _ _ (by ring),show orient a p p = 0 by unfold orient; ring]
    ring
  have hQ : orient a q (sideParameterPoint p q t) = -(1-t)*orient a p q := by
    unfold sideParameterPoint
    rw [orientation_combination _ _ _ _ (by ring),show orient a q q = 0 by unfold orient; ring,
      orient_swap_last a q p]
    ring
  rw [hRay,hEval] at hP hQ
  constructor <;> linarith only [hP,hQ]

theorem point_on_ray_of_orientation_zero {v a x : Point} (hX : a.1 ≠ v.1)
    (hLine : orient v a x = 0) : x = outwardRay v a ((x.1-a.1)/(a.1-v.1)) := by
  have hDenom := sub_ne_zero.mpr hX
  apply Prod.ext
  · change x.1 = a.1+(x.1-a.1)/(a.1-v.1)*(a.1-v.1)
    rw [div_mul_cancel₀ _ hDenom]
    ring
  · change x.2 = a.2+(x.1-a.1)/(a.1-v.1)*(a.2-v.2)
    field_simp [hDenom]
    unfold orient at hLine
    linear_combination hLine

theorem raySideIntersection_exists_iff_cone {v a p q : Point} (hX : a.1 ≠ v.1)
    (hSide : 0 < orient a p q) :
    (∃ t s, (raySideIntersection v a p q).out = some (t,s)) ↔ orient v a p < 0 ∧ 0 < orient v a q := by
  constructor
  · rintro ⟨t,s,hRun⟩
    obtain ⟨hT,hS,hRay,_⟩ := (raySideIntersection_exact hX).mp hRun
    obtain ⟨hP,hQ⟩ := ray_side_orientation_factors hRay
    have hP' : s*orient v a p < 0 := by rw [hP]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hT.1) hSide
    have hQ' : 0 < s*orient v a q := by rw [hQ]; exact mul_pos (sub_pos.mpr hT.2) hSide
    exact ⟨neg_of_mul_neg_right hP' hS.le,pos_of_mul_pos_right hQ' hS.le⟩
  · rintro ⟨hP,hQ⟩
    let t := orient v a p/(orient v a p-orient v a q)
    let s := ((sideParameterPoint p q t).1-a.1)/(a.1-v.1)
    have hGap : orient v a p-orient v a q < 0 := by linarith
    have hT : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos_of_neg_of_neg hP hGap,(div_lt_iff_of_neg hGap).mpr (by linarith)⟩
    have hRay : sideParameterPoint p q t = outwardRay v a s := by
      apply point_on_ray_of_orientation_zero hX
      unfold sideParameterPoint
      rw [orientation_combination _ _ _ _ (by ring)]
      calc
        _ = orient v a p-t*(orient v a p-orient v a q) := by ring
        _ = 0 := by dsimp only [t]; rw [div_mul_cancel₀ _ hGap.ne,sub_self]
    have hP' := (ray_side_orientation_factors hRay).1
    have hNeg : s*orient v a p < 0 := by rw [hP']; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hT.1) hSide
    have hS : 0 < s := (mul_neg_iff.mp hNeg).resolve_right (fun h => hP.not_gt h.2) |>.1
    exact ⟨t,s,(raySideIntersection_exact hX).mpr ⟨hT,hS,hRay,fun h => hP.ne h.1⟩⟩

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- A proper hit that the blocker sees is oriented counterclockwise
along the polygon's directed boundary side. -/
theorem reached_ray_hit_has_positive_side_turn (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    {v a : Fin n} {e : Fin n × Fin n} (he : e ∈ S.sides) (hX : (P.pt a).1 ≠ (P.pt v).1) {t s : ℝ}
    (hHit : (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (t,s))
    (hSeen : Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) t)) :
    0 < orient (P.pt a) (P.pt e.1) (P.pt e.2) := by
  let p := P.pt e.1
  let q := P.pt e.2
  let x := sideParameterPoint p q t
  obtain ⟨hT,hS,hRay,hOff⟩ := (raySideIntersection_exact hX).mp hHit
  have hOn : x ∈ openSegment ℝ p q := ⟨1-t,t,sub_pos.mpr hT.2,hT.1,by ring,rfl⟩
  have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hOn)
  have hNonnegative : 0 ≤ orient p q (P.pt a) := by
    by_contra! hBad
    obtain ⟨ε,hε,hLocal⟩ := hLeft e he x hOn
    have hNear : x ∈ closure (openSegment ℝ x (P.pt a)) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
    obtain ⟨y,hy,hInside⟩ := mem_closure_iff_nhds.mp hNear _ (Metric.ball_mem_nhds x hε)
    have hReverse : Sees R x (P.pt a) := by rwa [Sees,segment_symm]
    have hIn : y ∈ R := hReverse (openSegment_subset_segment ℝ _ _ hInside)
    have hOutside : orient p q y < 0 := by
      obtain ⟨r,u,_,hu,hSum,rfl⟩ := hInside
      rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,zero_add]
      exact mul_neg_of_pos_of_neg hu hBad
    exact (hLocal y hy).2 hOutside hIn
  rw [← orient_cycle] at hNonnegative
  refine lt_of_le_of_ne hNonnegative ?_
  intro hFlat
  obtain ⟨hFirst,hLast⟩ := ray_side_orientation_factors hRay
  rw [← hFlat,mul_zero] at hFirst hLast
  exact hOff ⟨(mul_eq_zero.mp hFirst).resolve_left hS.ne',(mul_eq_zero.mp hLast).resolve_left hS.ne'⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
