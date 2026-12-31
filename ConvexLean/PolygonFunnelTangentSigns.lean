import ConvexLean.PolygonFunnelRightTrace

/-! The last edge of a shortest path through a reflex arm vertex lies
between its two adjacent supporting rays. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology List
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- Near a reflex trace corner, the intersection of the two strict right
half-planes has zero winding if the right edge side has zero winding. -/
theorem Trace.right_wedge_zero_at_reflex (K : Trace n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {a v b : Fin n} (hA : (a,v) ∈ K.edges)
    (hB : (v,b) ∈ K.edges) (hReflex : orient (P.pt a) (P.pt v) (P.pt b) < 0)
    (hZero : K.reversed.LeftEdgeWinding P (b,v) 0) :
    ∃ r > (0 : ℝ), ∀ w ∈ Metric.ball (P.pt v) r, orient (P.pt a) (P.pt v) w < 0 →
      orient (P.pt v) (P.pt b) w < 0 → K.winding P w = 0 := by
  let A := P.pt a
  let V := P.pt v
  let B := P.pt b
  have hR : 0 < orient B V A := by
    rw [orient_swap B V A,← orient_cycle A V B]
    exact neg_pos.mpr hReflex
  obtain ⟨r,hr,hBall⟩ := K.reversed.corner_ball_avoids_other_edges hGP
    (K.mem_reversed.mpr hB) (K.mem_reversed.mpr hA)
  obtain ⟨z,hz,w,hw,hNear,_⟩ := open_edge_samples_near_corner B V A hr
  obtain ⟨ρ,hρ,hWinding⟩ := hZero z hz
  have hOn : orient B V z = 0 := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  have hOther : 0 < orient V A z := by
    obtain ⟨s,t,hs,_,hSum,rfl⟩ := hz
    have h0 : orient V A V = 0 := by simp [orient]
    rw [orientation_combination _ _ _ _ hSum,h0,mul_zero,add_zero,← orient_cycle B V A]
    exact mul_pos hs hR
  have hCont : Continuous (orient V A) := by unfold orient; fun_prop
  have hOpen : {x : Point | 0 < orient V A x} ∈ 𝓝 z := (isOpen_lt continuous_const hCont).mem_nhds hOther
  let N := Metric.ball V r ∩ Metric.ball z ρ ∩ {x | 0 < orient V A x}
  have hN : N ∈ 𝓝 z :=
    Filter.inter_mem (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hNear) (Metric.ball_mem_nhds z hρ)) hOpen
  obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hOn hR hN
  have hSample : x ∈ leftCornerWedge B V A r := by
    rw [leftCornerWedge,if_pos hR]
    exact ⟨hx.1.1,hPos,hx.2⟩
  have hW := hWinding x hx.1.2 hPos
  refine ⟨r,hr,fun y hy hFirst hSecond => ?_⟩
  have hBoth : y ∈ leftCornerWedge B V A r := by
    rw [leftCornerWedge,if_pos hR]
    refine ⟨hy,?_,?_⟩
    · change 0 < orient B V y
      rw [orient_swap B V]
      exact neg_pos.mpr hSecond
    · change 0 < orient V A y
      rw [orient_swap V A]
      exact neg_pos.mpr hFirst
  have hEq := K.reversed.winding_constant_on_left_corner hX hR.ne' hr hBall hBoth hSample
  have hResult := hEq.trans hW
  rw [K.reversed_winding hX] at hResult
  exact neg_eq_zero.mp hResult

private theorem rays_near_vertex (a v t : Point) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ openSegment ℝ a v, ∃ y ∈ openSegment ℝ v t, x ∈ Metric.ball v r ∧ y ∈ Metric.ball v r :=
  open_edge_samples_near_corner a v t hr

/-- Taking a strict left turn into a filled reflex wedge contradicts
shortestness. -/
theorem shortest_path_exits_reflex_on_right (S : PolygonSides P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {s t a v b : Fin n} {path : List (Fin n)}
    (hWalk : VertexWalk P R s t path) (hMinimum : MinimizesWalk P R s t path)
    (hCorner : [a,v,t] <:+: s :: path)
    (hReflex : orient (P.pt a) (P.pt v) (P.pt b) < 0)
    {r : ℝ} (hr : 0 < r) (hFilled : leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r ⊆ R) :
    orient (P.pt a) (P.pt v) (P.pt t) ≤ 0 := by
  let A := P.pt a
  let V := P.pt v
  let B := P.pt b
  let T := P.pt t
  by_contra! hWrong
  obtain ⟨x,hx,y,hy,hNearX,hNearY⟩ := rays_near_vertex A V T hr
  have hX : orient A V x = 0 := segment_collinear (openSegment_subset_segment ℝ _ _ hx)
  have hY : 0 < orient A V y := by
    obtain ⟨s,u,_,hu,hSum,rfl⟩ := hy
    have h0 : orient A V V = 0 := by simp [orient,mul_comm]
    rw [orientation_combination _ _ _ _ hSum,h0,mul_zero,zero_add]
    exact mul_pos hu hWrong
  have hInside : openSegment ℝ x y ⊆ R := by
    intro w hw
    apply hFilled
    rw [leftCornerWedge,if_neg hReflex.not_gt]
    refine ⟨(point_ball_convex V r).segment_subset hNearX hNearY (openSegment_subset_segment ℝ _ _ hw),
      Or.inl ?_⟩
    change 0 < orient A V w
    obtain ⟨s,u,_,hu,hSum,rfl⟩ := hw
    rw [orientation_combination _ _ _ _ hSum,hX,mul_zero,zero_add]
    exact mul_pos hu hY
  have hVisible : Sees R x y := segment_subset_closure_openSegment.trans (closure_minimal hInside S.closed)
  exact vertex_minimum_corner_cannot_shortcut S hLeft hCompact hWalk hMinimum hCorner hWrong.ne' hx hy hVisible

/-- A shortest edge into the next triangle from a reflex arm vertex passes
the incoming negative test and the outgoing positive test once it is known
to approach the vertex on the nonzero winding side. -/
theorem Trace.last_edge_has_reflex_tangent_signs (K : Trace n) (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) {s t a v b : Fin n}
    {path : List (Fin n)} (hWalk : VertexWalk P R s t path) (hMinimum : MinimizesWalk P R s t path)
    (hCorner : [a,v,t] <:+: s :: path) (hA : (a,v) ∈ K.edges) (hB : (v,b) ∈ K.edges)
    (hReflex : orient (P.pt a) (P.pt v) (P.pt b) < 0)
    (hTargetOff : P.pt t ∉ K.support P)
    (hRight : K.reversed.LeftEdgeWinding P (b,v) 0) {r : ℝ} (hr : 0 < r)
    (hFilled : leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r ⊆ R)
    (hApproach : ∀ ρ > (0 : ℝ), ∃ w ∈ Metric.ball (P.pt v) ρ,
      w ∈ openSegment ℝ (P.pt v) (P.pt t) ∧ K.winding P w ≠ 0) :
    orient (P.pt a) (P.pt v) (P.pt t) < 0 ∧ 0 < orient (P.pt v) (P.pt b) (P.pt t) := by
  have ha : a ≠ t := fun h => hTargetOff ⟨(a,v),hA,by rw [← h]; exact left_mem_segment ℝ _ _⟩
  have hv : v ≠ t := fun h => hTargetOff ⟨(a,v),hA,by rw [← h]; exact right_mem_segment ℝ _ _⟩
  have hb : b ≠ t := fun h => hTargetOff ⟨(v,b),hB,by rw [← h]; exact right_mem_segment ℝ _ _⟩
  have hNonpos := shortest_path_exits_reflex_on_right S hLeft hCompact hWalk hMinimum hCorner hReflex hr hFilled
  have hIncoming := lt_of_le_of_ne hNonpos (hGP a v t (K.distinct _ hA) ha hv)
  refine ⟨hIncoming,?_⟩
  by_contra! hOther
  have hOutgoing := lt_of_le_of_ne hOther (hGP v b t (K.distinct _ hB) hv hb)
  obtain ⟨ρ,hρ,hZero⟩ := K.right_wedge_zero_at_reflex hGP hX hA hB hReflex hRight
  obtain ⟨w,hw,hOpen,hWind⟩ := hApproach ρ hρ
  apply hWind (hZero w hw ?_ ?_)
  · obtain ⟨x,y,_,hy,hSum,rfl⟩ := hOpen
    have h0 : orient (P.pt a) (P.pt v) (P.pt v) = 0 := by simp [orient,mul_comm]
    rw [orientation_combination _ _ _ _ hSum,h0,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg hy hIncoming
  · obtain ⟨x,y,_,hy,hSum,rfl⟩ := hOpen
    have h0 : orient (P.pt v) (P.pt b) (P.pt v) = 0 := by simp [orient]
    rw [orientation_combination _ _ _ _ hSum,h0,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg hy hOutgoing

end

end ConvexLean.PolygonVisibility.PolygonWinding
