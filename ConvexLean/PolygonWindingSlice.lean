import ConvexLean.PolygonWinding

/-! Vertical slices near an exposed vertex of a directed polygonal cycle. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped BigOperators Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem secant_height_reverse {a b : Point} (h : b.1 ≠ a.1) (x : ℝ) :
    height b a x = height a b x := by
  have hSlope := slope_mul_dx h
  unfold height
  rw [← slope_symm a b]
  linear_combination -hSlope

private theorem edgeWeight_explicit (a b z : Point) : edgeWeight a b z =
    if z.2 < height a b z.1 then (if a.1 ≤ z.1 then (1 : ℤ) else 0) -
      (if b.1 ≤ z.1 then 1 else 0) else 0 := rfl

theorem Trace.winding_nonzero_left_slice (K : Trace n) {u v w : Fin n}
    (hin : (u,v) ∈ K.edges) (hout : (v,w) ∈ K.edges)
    (hOnly : ∀ e ∈ K.edges, e.1 = v ∨ e.2 = v → e = (u,v) ∨ e = (v,w))
    {z : Point} (hv : (P.pt v).1 < z.1)
    (hFar : ∀ e ∈ K.edges, ∀ a, (a = e.1 ∨ a = e.2) → a ≠ v → z.1 < (P.pt a).1)
    (hBetween : (height (P.pt u) (P.pt v) z.1 < z.2 ∧ z.2 < height (P.pt v) (P.pt w) z.1) ∨
      (height (P.pt v) (P.pt w) z.1 < z.2 ∧ z.2 < height (P.pt u) (P.pt v) z.1)) :
    K.winding P z ≠ 0 := by
  let first : Fin n × Fin n := (u,v)
  let last : Fin n × Fin n := (v,w)
  let rem := (K.edges.erase first).erase last
  let weight (e : Fin n × Fin n) := edgeWeight (P.pt e.1) (P.pt e.2) z
  have he : last ≠ first := fun h => K.distinct first hin (Prod.mk.inj h).1.symm
  have hLast : last ∈ K.edges.erase first := Finset.mem_erase.mpr ⟨he,hout⟩
  have hRem : (∑ e ∈ rem, weight e) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    obtain ⟨hn₁,hTemp⟩ := Finset.mem_erase.mp he
    obtain ⟨hn₂,hMem⟩ := Finset.mem_erase.mp hTemp
    have hNe : ¬ (e.1 = v ∨ e.2 = v) := fun h => (hOnly e hMem h).elim hn₂ hn₁
    have h₁ := hFar e hMem e.1 (Or.inl rfl) (fun h => hNe (Or.inl h))
    have h₂ := hFar e hMem e.2 (Or.inr rfl) (fun h => hNe (Or.inr h))
    simp [weight,edgeWeight_explicit,not_le.mpr h₁,not_le.mpr h₂]
  have hU := hFar first hin u (Or.inl rfl) (K.distinct first hin)
  have hW := hFar last hout w (Or.inr rfl) (Ne.symm (K.distinct last hout))
  change (∑ e ∈ K.edges,weight e) ≠ 0
  rw [← Finset.sum_erase_add _ weight hin, ← Finset.sum_erase_add _ weight hLast]
  change (∑ e ∈ rem,weight e)+weight last+weight first ≠ 0
  rw [hRem]
  rcases hBetween with ⟨hL,hR⟩ | ⟨hL,hR⟩
  · simp [weight,first,last,edgeWeight_explicit,not_le.mpr hW,hv.le,not_lt_of_gt hL,hR]
  · simp [weight,first,last,edgeWeight_explicit,not_le.mpr hU,hv.le,not_lt_of_gt hL,hR]

/-- Between the two incident heights of a uniquely extreme vertex, a near vertical slice lies in the region. -/
theorem Trace.left_slice_inside (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    (hIncluded : K.support P ⊆ R) (hExterior : IsPreconnected Rᶜ)
    (hFarLeft : ∃ z ∉ R, ∀ p, z.1 < (P.pt p).1)
    {u v w : Fin n} (hin : (u,v) ∈ K.edges) (hout : (v,w) ∈ K.edges)
    (hOnly : ∀ e ∈ K.edges, e.1 = v ∨ e.2 = v → e = (u,v) ∨ e = (v,w))
    {x : ℝ} (hv : (P.pt v).1 < x)
    (hFar : ∀ e ∈ K.edges, ∀ a, (a = e.1 ∨ a = e.2) → a ≠ v → x < (P.pt a).1) :
    Sees R (x,height (P.pt u) (P.pt v) x) (x,height (P.pt v) (P.pt w) x) := by
  let a := P.pt u
  let b := P.pt v
  let c := P.pt w
  have hu : x < a.1 := hFar _ hin u (Or.inl rfl) (K.distinct _ hin)
  have hw : x < c.1 := hFar _ hout w (Or.inr rfl) (Ne.symm (K.distinct _ hout))
  have hFirst : (x,height a b x) ∈ R := by
    apply hIncluded
    refine ⟨(u,v),hin,?_⟩
    rw [segment_symm,secant_height_reverse (hv.trans hu).ne']
    exact vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (hv.trans hu) hv.le hu.le
  have hLast : (x,height b c x) ∈ R := hIncluded ⟨(v,w),hout,
    vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (hv.trans hw) hv.le hw.le⟩
  intro y hy
  by_cases hFirstEq : y = (x,height a b x)
  · exact hFirstEq.symm ▸ hFirst
  by_cases hLastEq : y = (x,height b c x)
  · exact hLastEq.symm ▸ hLast
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := mem_openSegment_of_ne_left_right (Ne.symm hFirstEq) (Ne.symm hLastEq) hy
  let z : Point := r • (x,height a b x) + s • (x,height b c x)
  have hZX : z.1 = x := by
    change r*x+s*x = x
    rw [← add_mul,hSum,one_mul]
  have hZY : z.2 = r*height a b x + s*height b c x := rfl
  have hDifferent : height a b x ≠ height b c x := by
    intro he
    apply hFirstEq
    exact Prod.ext hZX (by rw [hZY,← he,← add_mul,hSum,one_mul])
  have hBetween : (height a b z.1 < z.2 ∧ z.2 < height b c z.1) ∨
      (height b c z.1 < z.2 ∧ z.2 < height a b z.1) := by
    rw [hZX,hZY]
    rcases lt_or_gt_of_ne hDifferent with h | h
    · refine Or.inl ⟨?_,?_⟩
      · have he := mul_pos hs (sub_pos.mpr h)
        nlinarith only [he,hSum,show r * height a b x + s * height a b x = height a b x by
          rw [← add_mul,hSum,one_mul]]
      · have he := mul_pos hr (sub_pos.mpr h)
        nlinarith only [he,hSum,show r * height b c x + s * height b c x = height b c x by
          rw [← add_mul,hSum,one_mul]]
    · refine Or.inr ⟨?_,?_⟩
      · have he := mul_pos hr (sub_pos.mpr h)
        nlinarith only [he,hSum,show r * height b c x + s * height b c x = height b c x by
          rw [← add_mul,hSum,one_mul]]
      · have he := mul_pos hs (sub_pos.mpr h)
        nlinarith only [he,hSum,show r * height a b x + s * height a b x = height a b x by
          rw [← add_mul,hSum,one_mul]]
  have hNZ := K.winding_nonzero_left_slice hin hout hOnly (hZX.symm ▸ hv)
    (fun e he t ht hn => hZX.symm ▸ hFar e he t ht hn) hBetween
  by_contra hOut
  exact hNZ (K.winding_zero_exterior hX hIncluded hExterior hFarLeft hOut)

end
end ConvexLean.PolygonVisibility.PolygonWinding
