import ConvexLean.PolygonFunnelFilledTrace

/-! A chord that weakly supports each arm edge and reaches the next triangle
through the open portal has a visible near leg. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem on_open_prefix {a z t w : Point}
    (hz : z ∈ openSegment ℝ a t) (hw : w ∈ openSegment ℝ a z) :
    w ∈ openSegment ℝ a t := by
  obtain ⟨u,v,hu,hv,hSum,rfl⟩ := hz
  obtain ⟨s,r,hs,hr,hSum',rfl⟩ := hw
  refine ⟨s+r*u,r*v,add_pos hs (mul_pos hr hu),mul_pos hr hv,?_,?_⟩
  · linear_combination r*hSum+hSum'
  · rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul]

private theorem not_both_on_support {a t : Fin n} (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hDistinct : a ≠ t)
    (hTarget : P.pt t ∉ K.support P) {e : Fin n × Fin n} (he : e ∈ K.edges) :
    (¬ (orient (P.pt a) (P.pt t) (P.pt e.1) = 0 ∧ orient (P.pt a) (P.pt t) (P.pt e.2) = 0)) ∧
    (¬ (orient (P.pt e.1) (P.pt e.2) (P.pt a) = 0 ∧ orient (P.pt e.1) (P.pt e.2) (P.pt t) = 0)) := by
  have hf : e.1 ≠ t := fun h => hTarget ⟨e,he,by rw [← h]; exact left_mem_segment ℝ _ _⟩
  have hs : e.2 ≠ t := fun h => hTarget ⟨e,he,by rw [← h]; exact right_mem_segment ℝ _ _⟩
  refine ⟨?_,?_⟩
  · intro hZero
    have hA := (vertex_or_endpoint hGP hDistinct hZero.1).resolve_right hf
    have hB := (vertex_or_endpoint hGP hDistinct hZero.2).resolve_right hs
    exact K.distinct e he (hA.trans hB.symm)
  · intro hZero
    exact (vertex_or_endpoint hGP (K.distinct e he) hZero.2).elim
      (fun h => hf h.symm) (fun h => hs h.symm)

/-- A supported chord cannot cross any nonportal trace edge. -/
theorem Trace.open_chord_avoids_arm_edges (K : Trace n)
    (hGP : Projection.GeneralPosition P) {a t : Fin n} (hDistinct : a ≠ t)
    (hTarget : P.pt t ∉ K.support P) (portal : Fin n × Fin n)
    (hSupports : ∀ e ∈ K.edges, e ≠ portal →
      0 ≤ orient (P.pt a) (P.pt t) (P.pt e.1) * orient (P.pt a) (P.pt t) (P.pt e.2))
    {w : Point} (hw : w ∈ openSegment ℝ (P.pt a) (P.pt t))
    {e : Fin n × Fin n} (he : e ∈ K.edges) (hNotPortal : e ≠ portal) :
    w ∉ segment ℝ (P.pt e.1) (P.pt e.2) := by
  intro hOn
  have hDifferent := VisibilityTest.openSegment_nonvertex hGP hDistinct hw
  have hOpen := mem_openSegment_of_ne_left_right (hDifferent e.1).symm (hDifferent e.2).symm hOn
  obtain ⟨hFirst,hSecond⟩ := not_both_on_support K hGP hDistinct hTarget he
  have hCross := VisibilityTest.crosses_of_intersection hw hOpen hFirst hSecond
  exact (not_lt_of_ge (hSupports e he hNotPortal)) hCross.1

/-- A supporting line into a triangle tests true visibility once its portal
contact and the interior-side winding sample are available. -/
theorem Trace.supported_chord_visible (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun p => (P.pt p).1)
    (hIncluded : K.support P ⊆ R) (hClosed : IsClosed R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {a t : Fin n} (hDistinct : a ≠ t) (hTarget : P.pt t ∉ K.support P)
    (portal : Fin n × Fin n)
    (hSupports : ∀ e ∈ K.edges, e ≠ portal →
      0 ≤ orient (P.pt a) (P.pt t) (P.pt e.1) * orient (P.pt a) (P.pt t) (P.pt e.2))
    {z sample : Point} (hz : z ∈ openSegment ℝ (P.pt a) (P.pt t))
    (hPortal : z ∈ segment ℝ (P.pt portal.1) (P.pt portal.2))
    (hSide : orient (P.pt portal.1) (P.pt portal.2) (P.pt a) ≠ 0)
    (hSample : sample ∈ openSegment ℝ (P.pt a) z) (hNonzero : K.winding P sample ≠ 0)
    {cell : Set Point} (hConvex : Convex ℝ cell) (hCell : cell ⊆ R)
    (hIn : z ∈ cell) (hInTarget : P.pt t ∈ cell) : Sees R (P.pt a) (P.pt t) := by
  have hOff : openSegment ℝ (P.pt a) z ⊆ (K.support P)ᶜ := by
    intro w hw hInTrace
    obtain ⟨e,he,hEdge⟩ := hInTrace
    by_cases hEq : e = portal
    · subst e
      have hLine := segment_collinear hEdge
      have hZero := segment_collinear hPortal
      obtain ⟨s,r,hs,_,hSum,rfl⟩ := hw
      rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,add_zero] at hLine
      exact (mul_ne_zero hs.ne' hSide) hLine
    · exact K.open_chord_avoids_arm_edges hGP hDistinct hTarget portal hSupports
        (on_open_prefix hz hw) he hEq hEdge
  exact K.sight_through_portal hX hIncluded hClosed hExterior hFar hz hSample hNonzero hOff
    hConvex hCell hIn hInTarget

end

end ConvexLean.PolygonVisibility.PolygonWinding
