import ConvexLean.PolygonFunnelMeshPortal

/-! A tangent chord reaching the nonzero-winding side of its portal lies in
the polygon when it is clear of the two funnel arms. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (sees_through_line_point)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- If a straight segment stays off the trace on its open part, one nonzero
winding sample fills the whole segment in a closed polygon. -/
theorem Trace.segment_inside_of_nonzero_sample (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) (hIncluded : K.support P ⊆ R)
    (hClosed : IsClosed R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {a z sample : Point} (hSample : sample ∈ openSegment ℝ a z)
    (hNonzero : K.winding P sample ≠ 0)
    (hOff : openSegment ℝ a z ⊆ (K.support P)ᶜ) : Sees R a z := by
  have hConnected := (convex_openSegment (𝕜 := ℝ) a z).isPreconnected
  have hIn : openSegment ℝ a z ⊆ R := by
    intro w hw
    by_contra hOut
    have hSame := K.winding_constant_on hX hConnected hOff hSample hw
    exact hNonzero (hSame.trans (K.winding_zero_exterior hX hIncluded hExterior hFar hOut))
  exact segment_subset_closure_openSegment.trans (closure_minimal hIn hClosed)

/-- A chord through an interior portal contact is visible if its near leg is
clear of the trace and its far leg lies in the next convex cell. -/
theorem Trace.sight_through_portal (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) (hIncluded : K.support P ⊆ R)
    (hClosed : IsClosed R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {a z t sample : Point} (hContact : z ∈ openSegment ℝ a t)
    (hSample : sample ∈ openSegment ℝ a z) (hNonzero : K.winding P sample ≠ 0)
    (hOff : openSegment ℝ a z ⊆ (K.support P)ᶜ)
    {cell : Set Point} (hConvex : Convex ℝ cell) (hCell : cell ⊆ R)
    (hPortal : z ∈ cell) (hTarget : t ∈ cell) : Sees R a t := by
  have hNear := K.segment_inside_of_nonzero_sample hX hIncluded hClosed hExterior hFar hSample hNonzero hOff
  have hFarLeg := (hConvex.segment_subset hPortal hTarget).trans hCell
  apply sees_through_line_point _ hNear hFarLeg
  have hSeg := openSegment_subset_segment ℝ _ _ hContact
  rw [segment_eq_image_lineMap] at hSeg
  obtain ⟨u,_,rfl⟩ := hSeg
  exact ⟨u,rfl⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
