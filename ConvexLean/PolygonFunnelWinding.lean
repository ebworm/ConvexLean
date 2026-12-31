import ConvexLean.PolygonFunnelTautPath
import ConvexLean.PolygonWinding

/-! A winding certificate confines the last geodesic edge of a funnel to its
two side paths. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal (RootPaths)
open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- A polygon boundary point away from a visible closed trace has zero winding
for that trace. -/
theorem Trace.winding_zero_at_frontier_off_support (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) (hIncluded : K.support P ⊆ R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {z : Point} (hFront : z ∈ frontier R) (hOff : z ∉ K.support P) : K.winding P z = 0 := by
  by_contra hNonzero
  have hLocal := K.winding_near_off_support hX hOff
  have hRegion : ∀ᶠ y in 𝓝 z, y ∈ R := hLocal.mono fun y hy => by
    by_contra hOutside
    exact hNonzero (hy.symm.trans (K.winding_zero_exterior hX hIncluded hExterior hFar hOutside))
  have hInside := mem_interior_iff_mem_nhds.mpr hRegion
  exact (mem_interior_iff_notMem_frontier (interior_subset hInside)).mp hInside hFront

/-- A segment from the polygon boundary to a point with nonzero winding must
encounter the trace. -/
theorem Trace.segment_enters_nonzero (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) (hIncluded : K.support P ⊆ R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {a x : Point} (ha : a ∈ frontier R) (hx : K.winding P x ≠ 0) :
    ∃ w ∈ segment ℝ a x, w ∈ K.support P := by
  by_contra! hAvoid
  have ha' := left_mem_segment ℝ a x
  have hx' := right_mem_segment ℝ a x
  have hZero := K.winding_zero_at_frontier_off_support hX hIncluded hExterior hFar ha (hAvoid a ha')
  have hSame := K.winding_constant_on hX (convex_segment a x).isPreconnected hAvoid ha' hx'
  exact hx (hSame.symm.trans hZero)

/-- In general position, every input vertex on a trace is one of its edge endpoints. -/
theorem Trace.vertex_on_support (K : Trace n) (hGP : Projection.GeneralPosition P) {v : Fin n}
    (hv : P.pt v ∈ K.support P) : ∃ e ∈ K.edges, v = e.1 ∨ v = e.2 := by
  obtain ⟨e,he,hEdge⟩ := hv
  exact ⟨e,he,vertex_or_endpoint hGP (K.distinct e he) (segment_collinear hEdge)⟩

/-- Once a last geodesic edge reaches a nonzero-winding point strictly before
the portal, its source must be on the funnel boundary. The non-portal sides of
the trace are edges of the same shortest-path tree. -/
theorem Trace.funnel_predecessor_on_support (K : Trace n) (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun p => (P.pt p).1)
    (hIncluded : K.support P ⊆ R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {root : Fin n} (F : RootPaths P R root) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (portal : Fin n × Fin n)
    (hEdges : ∀ e ∈ K.edges, e = portal ∨ F.TreeEdge e.1 e.2)
    {v t : Fin n} (hNe : v ≠ t) (hParent : F.TreeEdge v t) (hTarget : P.pt t ∉ K.support P)
    {x : Point} (hx : x ∈ segment ℝ (P.pt v) (P.pt t)) (hInside : K.winding P x ≠ 0)
    (hBefore : ∀ z ∈ segment ℝ (P.pt v) x, z ∉ segment ℝ (P.pt portal.1) (P.pt portal.2)) :
    P.pt v ∈ K.support P := by
  by_contra hMissing
  obtain ⟨z,hz,hTrace⟩ := K.segment_enters_nonzero hX hIncluded hExterior hFar (S.vertices v) hInside
  obtain ⟨e,he,hSide⟩ := hTrace
  have hNotPortal : e ≠ portal := fun hEq => hBefore z hz (by simpa [hEq] using hSide)
  have hTree := (hEdges e he).resolve_left hNotPortal
  have hOnParent := (convex_segment (P.pt v) (P.pt t)).segment_subset
    (left_mem_segment ℝ _ _) hx hz
  have hStartOff : P.pt v ≠ z := fun hEq => hMissing ⟨e,he,by rw [hEq]; exact hSide⟩
  have hEndOff : P.pt t ≠ z := fun hEq => hTarget ⟨e,he,by rw [hEq]; exact hSide⟩
  have hOpenParent := mem_openSegment_of_ne_left_right hStartOff hEndOff hOnParent
  have hSideOff := VisibilityTest.openSegment_nonvertex hGP hNe hOpenParent
  have hOpenSide := mem_openSegment_of_ne_left_right (hSideOff e.1).symm (hSideOff e.2).symm hSide
  have hChordSigns : ¬ (orient (P.pt v) (P.pt t) (P.pt e.1) = 0 ∧
      orient (P.pt v) (P.pt t) (P.pt e.2) = 0) := by
    intro hZero
    rcases vertex_or_endpoint hGP hNe hZero.1 with hEq | hEq
    · exact hMissing ⟨e,he,by rw [← hEq]; exact left_mem_segment ℝ _ _⟩
    · exact hTarget ⟨e,he,by rw [← hEq]; exact left_mem_segment ℝ _ _⟩
  have hSideSigns : ¬ (orient (P.pt e.1) (P.pt e.2) (P.pt v) = 0 ∧
      orient (P.pt e.1) (P.pt e.2) (P.pt t) = 0) := by
    intro hZero
    rcases vertex_or_endpoint hGP (K.distinct e he) hZero.1 with hEq | hEq
    · exact hMissing ⟨e,he,by rw [hEq]; exact left_mem_segment ℝ _ _⟩
    · exact hMissing ⟨e,he,by rw [hEq]; exact right_mem_segment ℝ _ _⟩
  have hCross := VisibilityTest.crosses_of_intersection hOpenParent hOpenSide hChordSigns hSideSigns
  exact F.geometrically_noncrossing_of_compact S hLeft hCompact hGP hParent hTree hCross

end

end ConvexLean.PolygonVisibility.PolygonWinding
