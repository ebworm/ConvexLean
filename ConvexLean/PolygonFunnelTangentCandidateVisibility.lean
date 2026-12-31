import ConvexLean.PolygonFunnelTriangleSection

/-! A supporting tangent into the next triangle is visible once its
candidate lies outside the opposite convex arm cap. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem open_prefix_of_contact {a z b x : Point}
    (hZ : z ∈ openSegment ℝ a b) (hx : x ∈ openSegment ℝ a z) :
    x ∈ openSegment ℝ a b := by
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hZ
  obtain ⟨u,v,hu,hv,hSum',rfl⟩ := hx
  refine ⟨u+v*s,v*t,add_pos hu (mul_pos hv hs),mul_pos hv ht,?_,?_⟩
  · linear_combination v*hSum+hSum'
  · rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul]

private theorem supported_edge_disjoint_open_chord (K : Trace n) (hGP : Projection.GeneralPosition P)
    {a b : Fin n} (hAB : a ≠ b) (hTarget : P.pt b ∉ K.support P)
    {e : Fin n × Fin n} (he : e ∈ K.edges)
    (hLeft : orient (P.pt a) (P.pt b) (P.pt e.1) ≤ 0)
    (hRight : orient (P.pt a) (P.pt b) (P.pt e.2) ≤ 0)
    {w : Point} (hw : w ∈ openSegment ℝ (P.pt a) (P.pt b)) :
    w ∉ segment ℝ (P.pt e.1) (P.pt e.2) := by
  intro hOn
  have hDistinct := VisibilityTest.openSegment_nonvertex hGP hAB hw
  have hOpen := mem_openSegment_of_ne_left_right (hDistinct e.1).symm (hDistinct e.2).symm hOn
  have hf : e.1 ≠ b := fun h => hTarget ⟨e,he,by rw [← h]; exact left_mem_segment ℝ _ _⟩
  have hs : e.2 ≠ b := fun h => hTarget ⟨e,he,by rw [← h]; exact right_mem_segment ℝ _ _⟩
  have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hw)
  obtain ⟨s,t,hsPos,htPos,hSum,rfl⟩ := hOpen
  rw [orientation_combination _ _ _ _ hSum] at hZero
  have hA : orient (P.pt a) (P.pt b) (P.pt e.1) = 0 := by
    by_contra hNe
    linarith only [hZero,mul_neg_of_pos_of_neg hsPos (lt_of_le_of_ne hLeft hNe),
      mul_nonpos_of_nonneg_of_nonpos htPos.le hRight]
  have hB : orient (P.pt a) (P.pt b) (P.pt e.2) = 0 := by
    by_contra hNe
    linarith only [hZero,mul_nonpos_of_nonneg_of_nonpos hsPos.le hLeft,
      mul_neg_of_pos_of_neg htPos (lt_of_le_of_ne hRight hNe)]
  exact K.distinct e he (((vertex_or_endpoint hGP hAB hA).resolve_right hf).trans
    ((vertex_or_endpoint hGP hAB hB).resolve_right hs).symm)

/-- The candidate line meets the opposite terminal chord behind the
candidate, so the opposite convex cap cannot block the forward leg. -/
theorem Trace.tangent_candidate_visible (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hIncluded : K.support P ⊆ R) (hClosed : IsClosed R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {c p q v t : Fin n} (hDistinct : v ≠ t) (hTarget : P.pt t ∉ K.support P)
    (hTriangle : 0 < orient (P.pt c) (P.pt p) (P.pt q))
    (hCandidate : P.pt v ∈ Projection.triangle (P.pt c) (P.pt p) (P.pt q))
    {leftCap rightCap : Set Point} (hRightConvex : Convex ℝ rightCap)
    (hRightTerminal : segment ℝ (P.pt c) (P.pt q) ⊆ rightCap) (hOutsideRight : P.pt v ∉ rightCap)
    (hLeftSupport : ∀ w ∈ leftCap, orient (P.pt v) (P.pt t) w ≤ 0)
    (hEdges : ∀ e ∈ K.edges, e ≠ (p,q) →
      segment ℝ (P.pt e.1) (P.pt e.2) ⊆ leftCap ∨ segment ℝ (P.pt e.1) (P.pt e.2) ⊆ rightCap)
    (hCusp : orient (P.pt v) (P.pt t) (P.pt c) < 0)
    (hTerminal : 0 < orient (P.pt v) (P.pt t) (P.pt q))
    (hNear : 0 < orient (P.pt p) (P.pt q) (P.pt v))
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt v) (P.pt t))
    (hPortal : z ∈ openSegment ℝ (P.pt p) (P.pt q))
    {value : ℤ} (hValue : K.LeftEdgeWindingAt P (p,q) z value) (hNonzero : value ≠ 0)
    {cell : Set Point} (hConvex : Convex ℝ cell) (hCell : cell ⊆ R) (hZ : z ∈ cell) (hT : P.pt t ∈ cell) :
    Sees R (P.pt v) (P.pt t) := by
  let V := P.pt v
  let T := P.pt t
  let Pp := P.pt p
  let Q := P.pt q
  obtain ⟨y,hy,hLineY⟩ := line_zero_of_opposite_orientations hCusp hTerminal
  have hLineZ := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  have hV : orient V T V = 0 := by simp [orient]
  have hvSeg := triangle_line_section hTriangle hCandidate hy hPortal hV hLineY hLineZ hTerminal.ne'
  have hyCap := hRightTerminal (openSegment_subset_segment ℝ _ _ hy)
  have hvY : y ≠ V := by
    intro h
    apply hOutsideRight
    change V ∈ rightCap
    exact h ▸ hyCap
  have hvZ : z ≠ V := VisibilityTest.openSegment_nonvertex hGP hDistinct hz v
  have hvOpen := mem_openSegment_of_ne_left_right hvY hvZ hvSeg
  have hOppositeClear := convex_cap_cannot_block_after hRightConvex hyCap hOutsideRight hvOpen
  have hPortalLine := segment_collinear (openSegment_subset_segment ℝ _ _ hPortal)
  have hSign (w : Point) (hw : w ∈ openSegment ℝ V z) : 0 < orient Pp Q w := by
    obtain ⟨s,r,hs,_,hSum,rfl⟩ := hw
    rw [orientation_combination _ _ _ _ hSum,hPortalLine,mul_zero,add_zero]
    exact mul_pos hs hNear
  have hOff : openSegment ℝ V z ⊆ (K.support P)ᶜ := by
    intro w hw hIn
    obtain ⟨e,he,hOn⟩ := hIn
    by_cases hEq : e = (p,q)
    · subst e
      exact (hSign w hw).ne' (segment_collinear hOn)
    rcases hEdges e he hEq with hL | hR
    · exact supported_edge_disjoint_open_chord K hGP hDistinct hTarget he
        (hLeftSupport _ (hL (left_mem_segment ℝ _ _))) (hLeftSupport _ (hL (right_mem_segment ℝ _ _)))
        (open_prefix_of_contact hz hw) hOn
    · exact hOppositeClear hw (hR hOn)
  obtain ⟨r,hr,hCap⟩ := hValue
  have hClosure : z ∈ closure (openSegment ℝ V z) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ V z)
  obtain ⟨x,hx,hSample⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds z hr)
  have hWound : K.winding P x ≠ 0 := (hCap x hx (hSign x hSample)).trans_ne hNonzero
  exact K.sight_through_portal hX hIncluded hClosed hExterior hFar hz hSample hWound hOff hConvex hCell hZ hT

end

end ConvexLean.PolygonVisibility.PolygonWinding
