import ConvexLean.PolygonFunnelTangentSigns

/-! A chosen shortest-path edge approaching the portal from the wound
side stays in that side right up to its predecessor. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem open_prefix_inside {a z t w : Point}
    (hz : z ∈ openSegment ℝ a t) (hw : w ∈ openSegment ℝ a z) :
    w ∈ openSegment ℝ a t := by
  obtain ⟨u,v,hu,hv,hSum,rfl⟩ := hz
  obtain ⟨s,r,hs,hr,hSum',rfl⟩ := hw
  refine ⟨s+r*u,r*v,add_pos hs (mul_pos hr hu),mul_pos hr hv,?_,?_⟩
  · linear_combination r*hSum+hSum'
  · rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul]

private theorem tree_chord_avoids_trace_tree_edge (K : Trace n)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (F : RootPaths P R root)
    {v t : Fin n} (hDistinct : v ≠ t) (hTree : F.TreeEdge v t)
    (hTargetOff : P.pt t ∉ K.support P) {e : Fin n × Fin n} (he : e ∈ K.edges)
    (hTreeEdge : F.TreeEdge e.1 e.2) {w : Point} (hw : w ∈ openSegment ℝ (P.pt v) (P.pt t)) :
    w ∉ segment ℝ (P.pt e.1) (P.pt e.2) := by
  intro hOn
  have hf : e.1 ≠ t := fun h => hTargetOff ⟨e,he,by rw [← h]; exact left_mem_segment ℝ _ _⟩
  have hs : e.2 ≠ t := fun h => hTargetOff ⟨e,he,by rw [← h]; exact right_mem_segment ℝ _ _⟩
  have hNotBoth : ¬ (orient (P.pt v) (P.pt t) (P.pt e.1) = 0 ∧ orient (P.pt v) (P.pt t) (P.pt e.2) = 0) := by
    intro hCol
    have hA := (vertex_or_endpoint hGP hDistinct hCol.1).resolve_right hf
    have hB := (vertex_or_endpoint hGP hDistinct hCol.2).resolve_right hs
    exact K.distinct e he (hA.trans hB.symm)
  have hNotBoth' : ¬ (orient (P.pt e.1) (P.pt e.2) (P.pt v) = 0 ∧
      orient (P.pt e.1) (P.pt e.2) (P.pt t) = 0) := by
    intro hCol
    exact (vertex_or_endpoint hGP (K.distinct e he) hCol.2).elim
      (fun h => hf h.symm) (fun h => hs h.symm)
  have hNonVertex := VisibilityTest.openSegment_nonvertex hGP hDistinct hw
  have hOpen := mem_openSegment_of_ne_left_right (hNonVertex e.1).symm (hNonVertex e.2).symm hOn
  exact F.geometrically_noncrossing_of_compact S hLeft hCompact hGP hTree hTreeEdge
    (VisibilityTest.crosses_of_intersection hw hOpen hNotBoth hNotBoth')

/-- A nonzero portal-side germ reaches arbitrarily close to the predecessor
along the actual last edge. The edge cannot cross another tree edge. -/
theorem Trace.last_edge_approaches_nonzero (K : Trace n)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (F : RootPaths P R root)
    (portal : Fin n × Fin n)
    (hEdges : ∀ e ∈ K.edges, e = portal ∨ F.TreeEdge e.1 e.2)
    {v t : Fin n} (hDistinct : v ≠ t) (hTree : F.TreeEdge v t)
    (hTargetOff : P.pt t ∉ K.support P)
    {z : Point} (hContact : z ∈ openSegment ℝ (P.pt v) (P.pt t))
    (hPortal : z ∈ segment ℝ (P.pt portal.1) (P.pt portal.2))
    (hNearSide : 0 < orient (P.pt portal.1) (P.pt portal.2) (P.pt v))
    {value : ℤ} (hValue : K.LeftEdgeWindingAt P portal z value) (hNonzero : value ≠ 0) :
    ∀ ρ > (0 : ℝ), ∃ w ∈ Metric.ball (P.pt v) ρ,
      w ∈ openSegment ℝ (P.pt v) (P.pt t) ∧ K.winding P w ≠ 0 := by
  let A := P.pt portal.1
  let B := P.pt portal.2
  let V := P.pt v
  let T := P.pt t
  let leg := openSegment ℝ V z
  have hSign : ∀ w ∈ leg, 0 < orient A B w := by
    intro w hw
    obtain ⟨s,r,hs,_,hSum,rfl⟩ := hw
    rw [orientation_combination _ _ _ _ hSum,segment_collinear hPortal,mul_zero,add_zero]
    exact mul_pos hs hNearSide
  have hOff : leg ⊆ (K.support P)ᶜ := by
    intro w hw hTrace
    obtain ⟨e,he,hOn⟩ := hTrace
    rcases hEdges e he with rfl | hBelongs
    · exact (hSign w hw).ne' (segment_collinear hOn)
    · exact tree_chord_avoids_trace_tree_edge K S hGP hLeft hCompact F hDistinct hTree hTargetOff he
        hBelongs (open_prefix_inside hContact hw) hOn
  obtain ⟨r,hr,hGerm⟩ := hValue
  have hzCl : z ∈ closure leg := segment_subset_closure_openSegment (right_mem_segment ℝ V z)
  obtain ⟨sample,hSampleBall,hSample⟩ := mem_closure_iff_nhds.mp hzCl _ (Metric.ball_mem_nhds z hr)
  have hs : K.winding P sample = value := hGerm sample hSampleBall (hSign sample hSample)
  intro ρ hρ
  have hvCl : V ∈ closure leg := segment_subset_closure_openSegment (left_mem_segment ℝ V z)
  obtain ⟨w,hw,hLeg⟩ := mem_closure_iff_nhds.mp hvCl _ (Metric.ball_mem_nhds V hρ)
  have hConn := (convex_openSegment (𝕜 := ℝ) V z).isPreconnected
  have hSame := K.winding_constant_on hX hConn hOff hLeg hSample
  exact ⟨w,hw,open_prefix_inside hContact hLeg,(hSame.trans hs).trans_ne hNonzero⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
