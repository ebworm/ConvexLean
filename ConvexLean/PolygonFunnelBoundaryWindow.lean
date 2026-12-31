import ConvexLean.PolygonFunnelMapWindow

/-! A positive visible parent ray can meet a nonvertex boundary point
only at its maximal endpoint. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem boundary_contact_segment_collinear (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {x y z : Point}
    (hy : y ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) (hOn : y ∈ openSegment ℝ x z)
    (hVisible : Sees R x z) :
    orient (P.pt e.1) (P.pt e.2) x = 0 ∧ orient (P.pt e.1) (P.pt e.2) z = 0 := by
  let a := P.pt e.1
  let b := P.pt e.2
  have hOnLine := segment_collinear (openSegment_subset_segment ℝ _ _ hy)
  obtain ⟨ε,hε,hSide⟩ := hLeft e he y hy
  have hNonnegative (w : Point) (hw : w ∈ segment ℝ x z) : 0 ≤ orient a b w := by
    by_contra! hNeg
    have hClosure : y ∈ closure (openSegment ℝ y w) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
    obtain ⟨u,hu,hInside⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds y hε)
    have hU : u ∈ R := hVisible ((convex_segment x z).segment_subset
      (openSegment_subset_segment ℝ _ _ hOn) hw (openSegment_subset_segment ℝ _ _ hInside))
    have hBelow : orient a b u < 0 := by
      obtain ⟨r,s,_,hs,hSum,rfl⟩ := hInside
      rw [orientation_combination _ _ _ _ hSum,hOnLine,mul_zero,zero_add]
      exact mul_neg_of_pos_of_neg hs hNeg
    exact (hSide u hu).2 hBelow hU
  have hX := hNonnegative x (left_mem_segment ℝ _ _)
  have hZ := hNonnegative z (right_mem_segment ℝ _ _)
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := hOn
  rw [orientation_combination _ _ _ _ hSum] at hOnLine
  have hAddX := mul_nonneg hr.le hX
  have hAddZ := mul_nonneg hs.le hZ
  have hZeroX : r*orient a b x = 0 := by linarith only [hOnLine,hAddX,hAddZ]
  have hZeroZ : s*orient a b z = 0 := by linarith only [hOnLine,hAddX,hAddZ]
  exact ⟨(mul_eq_zero.mp hZeroX).resolve_left hr.ne',(mul_eq_zero.mp hZeroZ).resolve_left hs.ne'⟩

private theorem earlier_ray_interior {a b : Point} {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    outwardRay a b s ∈ openSegment ℝ b (outwardRay a b t) := by
  have ht := hs.trans hst
  let k := s/t
  have hk : 0 < k := div_pos hs ht
  have hk' : 0 < 1-k := sub_pos.mpr ((div_lt_one ht).mpr hst)
  have hKT : k*t=s := div_mul_cancel₀ _ ht.ne'
  refine ⟨1-k,k,hk',hk,by ring,?_⟩
  unfold outwardRay
  rw [smul_add,smul_smul,hKT,← add_assoc,← add_smul,sub_add_cancel,one_smul]

private theorem outward_ray_not_on_base {a b : Point} (hNe : a ≠ b) {s : ℝ} (hs : 0 < s) :
    outwardRay a b s ∉ segment ℝ a b := by
  rintro ⟨u,v,hu,_,hSum,hEq⟩
  have hVec : (s+u) • (b-a) = 0 := by
    apply Prod.ext
    · have hX := congrArg Prod.fst hEq
      change u*a.1+v*b.1 = b.1+s*(b.1-a.1) at hX
      change (s+u)*(b.1-a.1) = 0
      linear_combination -hX+b.1*hSum
    · have hY := congrArg Prod.snd hEq
      change u*a.2+v*b.2 = b.2+s*(b.2-a.2) at hY
      change (s+u)*(b.2-a.2) = 0
      linear_combination -hY+b.2*hSum
  exact smul_ne_zero (add_pos_of_pos_of_nonneg hs hu).ne' (sub_ne_zero.mpr hNe.symm) hVec

/-- At nonvertex boundary contact, the first exterior point lies
immediately beyond the visible outward extension. -/
theorem boundary_nonvertex_ray_is_maximal (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) {a b : Fin n} (hNe : a ≠ b) {s : ℝ} (hs : 0 < s)
    (hBoundary : outwardRay (P.pt a) (P.pt b) s ∈ frontier R)
    (hNonvertex : outwardRay (P.pt a) (P.pt b) s ∉ Set.range P.pt) :
    ∀ t ∈ VisibleRayTimes R (P.pt a) (P.pt b), t ≤ s := by
  let y := outwardRay (P.pt a) (P.pt b) s
  intro t ht
  by_contra! hTS
  obtain ⟨e,he,hy⟩ := S.cover y hBoundary
  have hOpen : y ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) :=
    mem_openSegment_of_ne_left_right (fun h => hNonvertex ⟨e.1,h⟩)
      (fun h => hNonvertex ⟨e.2,h⟩) hy
  obtain ⟨hB,hZ⟩ := boundary_contact_segment_collinear S hLeft he hOpen (earlier_ray_interior hs hTS) ht.2
  have hZEq : outwardRay (P.pt a) (P.pt b) t = (1+t) • P.pt b + (-t) • P.pt a := by
    unfold outwardRay
    rw [smul_sub,add_smul,one_smul,neg_smul,sub_eq_add_neg]
    abel
  rw [hZEq,orientation_combination _ _ _ _ (by ring : 1+t+ -t=1),hB,mul_zero,zero_add] at hZ
  have hA := (mul_eq_zero.mp hZ).resolve_left (neg_ne_zero.mpr (hs.trans hTS).ne')
  rcases vertex_or_endpoint hGP (S.distinctEndpoints e he) hA with ha | ha <;>
    rcases vertex_or_endpoint hGP (S.distinctEndpoints e he) hB with hb | hb
  · exact hNe (ha.trans hb.symm)
  · rw [← ha,← hb] at hy
    exact outward_ray_not_on_base (P.distinct.ne hNe) hs hy
  · rw [← ha,← hb,segment_symm] at hy
    exact outward_ray_not_on_base (P.distinct.ne hNe) hs hy
  · exact hNe (ha.trans hb.symm)

end

end ConvexLean.PolygonVisibility.ParentJournal
