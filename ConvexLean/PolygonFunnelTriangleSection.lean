import ConvexLean.PolygonFunnelCapTangency

/-! The intersection of a line with a triangle is the segment between its
contacts on two different sides. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

/-- Opposite strict orientation signs give an open contact with a line. -/
theorem line_zero_of_opposite_orientations {p q a b : Point}
    (ha : orient p q a < 0) (hb : 0 < orient p q b) :
    ∃ z ∈ openSegment ℝ a b, orient p q z = 0 := by
  let A := orient p q a
  let B := orient p q b
  have hD : 0 < B-A := sub_pos.mpr (ha.trans hb)
  let s := B/(B-A)
  let t := -A/(B-A)
  have hs : 0 < s := div_pos hb hD
  have ht : 0 < t := div_pos (neg_pos.mpr ha) hD
  have hSum : s+t=1 := by
    unfold s t
    rw [← add_div,← sub_eq_add_neg,div_self hD.ne']
  refine ⟨s • a+t • b,⟨s,t,hs,ht,hSum,rfl⟩,?_⟩
  rw [orientation_combination _ _ _ _ hSum]
  change s*A+t*B = 0
  unfold s t
  ring

/-- The line section of a triangle is bounded by the contacts on the two
sides opposite the shared third vertex. -/
theorem triangle_line_section {a b c y z x p q : Point} (hTriangle : 0 < orient a b c)
    (hx : x ∈ Projection.triangle a b c) (hy : y ∈ openSegment ℝ a c)
    (hz : z ∈ openSegment ℝ b c)
    (hX : orient p q x = 0) (hY : orient p q y = 0) (hZ : orient p q z = 0)
    (hC : orient p q c ≠ 0) : x ∈ segment ℝ y z := by
  let A := orient p q a
  let B := orient p q b
  let C := orient p q c
  let α := orient b c x/orient a b c
  let β := orient c a x/orient a b c
  let γ := orient a b x/orient a b c
  obtain ⟨hAB,hBC,hCA⟩ := (Projection.mem_triangle_iff hTriangle).mp hx
  have hα : 0 ≤ α := div_nonneg hBC hTriangle.le
  have hβ : 0 ≤ β := div_nonneg hCA hTriangle.le
  obtain ⟨hSum,hPoint⟩ := Projection.triangle_coordinates (z := x) hTriangle
  change α+β+γ = 1 at hSum
  change α • a+β • b+γ • c = x at hPoint
  have hLineX : α*A+β*B+γ*C = 0 := by
    have hEq : orient p q (α • a+β • b+γ • c) = α*A+β*B+γ*C := by
      unfold A B C orient
      change (q.1-p.1)*(α*a.2+β*b.2+γ*c.2-p.2)-
        (q.2-p.2)*(α*a.1+β*b.1+γ*c.1-p.1) = _
      linear_combination ((q.1-p.1)*p.2-(q.2-p.2)*p.1)*hSum
    exact hEq.symm.trans (hPoint.symm ▸ hX)
  obtain ⟨s,t,hs,_,hst,hYe⟩ := hy
  obtain ⟨u,v,hu,_,huv,hZe⟩ := hz
  have hLineY : s*A+t*C = 0 := by rw [← hYe,orientation_combination _ _ _ _ hst] at hY; exact hY
  have hLineZ : u*B+v*C = 0 := by rw [← hZe,orientation_combination _ _ _ _ huv] at hZ; exact hZ
  let r := α/s
  let w := β/u
  have hr : 0 ≤ r := div_nonneg hα hs.le
  have hw : 0 ≤ w := div_nonneg hβ hu.le
  have hRA : r*s=α := div_mul_cancel₀ _ hs.ne'
  have hWB : w*u=β := div_mul_cancel₀ _ hu.ne'
  have hGamma : r*t+w*v=γ := by
    have hEq : (r*t+w*v-γ)*C = 0 := by
      linear_combination r*hLineY+w*hLineZ-hLineX-A*hRA-B*hWB
    exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hC)
  have hTotal : r+w=1 := by
    linear_combination -r*hst-w*huv+hRA+hWB+hGamma+hSum
  refine ⟨r,w,hr,hw,hTotal,?_⟩
  rw [← hYe,← hZe,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,hRA,hWB]
  calc
    α • a+(r*t) • c+(β • b+(w*v) • c) = α • a+β • b+((r*t) • c+(w*v) • c) := by abel
    _ = x := by rw [← add_smul,hGamma,hPoint]

end

end ConvexLean.PolygonVisibility.ParentJournal
