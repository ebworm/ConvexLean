import ConvexLean.PolygonFunnelSightLine
import ConvexLean.PolygonGeodesicCorner

/-! A convex corner on the filled side of a funnel trace would shortcut its
shortest arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology
open scoped List

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem small_open_rays {a v b : Point} {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Metric.ball v r, ∃ y ∈ Metric.ball v r,
      x ∈ openSegment ℝ a v ∧ y ∈ openSegment ℝ v b := by
  have hFirst : v ∈ closure (openSegment ℝ a v) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ a v)
  have hSecond : v ∈ closure (openSegment ℝ v b) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ v b)
  obtain ⟨x,hx,hFirst⟩ := mem_closure_iff_nhds.mp hFirst _ (Metric.ball_mem_nhds v hr)
  obtain ⟨y,hy,hSecond⟩ := mem_closure_iff_nhds.mp hSecond _ (Metric.ball_mem_nhds v hr)
  exact ⟨x,hx,y,hy,hFirst,hSecond⟩

private theorem cross_orientations_of_left_turn {a v b x y : Point}
    (hLeft : 0 < orient a v b) (hx : x ∈ openSegment ℝ a v) (hy : y ∈ openSegment ℝ v b) :
    0 < orient v b x ∧ 0 < orient a v y := by
  constructor
  · obtain ⟨r,s,hr,_,hSum,rfl⟩ := hx
    have hZero : orient v b v = 0 := by simp [orient]
    rw [orientation_combination _ _ _ _ hSum,← orient_cycle a v b,hZero,mul_zero,add_zero]
    exact mul_pos hr hLeft
  · obtain ⟨r,s,_,hs,hSum,rfl⟩ := hy
    have hZero : orient a v v = 0 := by simp [orient,mul_comm]
    rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,zero_add]
    exact mul_pos hs hLeft

/-- If the left wedge at a shortest arm's vertex is filled, the arm cannot have
a positive turn there. Such a turn would permit a chord inside that wedge. -/
theorem shortest_arm_turn_nonpositive_of_filled_left_wedge (S : PolygonSides P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {s t a v b : Fin n} {path : List (Fin n)} (hWalk : VertexWalk P R s t path)
    (hMinimum : MinimizesWalk P R s t path) (hCorner : [a,v,b] <:+: s :: path)
    {r : ℝ} (hr : 0 < r)
    (hFilled : ∀ w ∈ Metric.ball (P.pt v) r,
      0 < orient (P.pt a) (P.pt v) w → 0 < orient (P.pt v) (P.pt b) w → w ∈ R) :
    orient (P.pt a) (P.pt v) (P.pt b) ≤ 0 := by
  by_contra! hPositive
  obtain ⟨x,hx,y,hy,hIncoming,hOutgoing⟩ :=
    small_open_rays (a := P.pt a) (v := P.pt v) (b := P.pt b) hr
  obtain ⟨hX,hY⟩ := cross_orientations_of_left_turn hPositive hIncoming hOutgoing
  have hXZero := segment_collinear (openSegment_subset_segment ℝ _ _ hIncoming)
  have hYZero := segment_collinear (openSegment_subset_segment ℝ _ _ hOutgoing)
  have hInterior : openSegment ℝ x y ⊆ R := by
    intro w hw
    apply hFilled w ((point_ball_convex _ _).segment_subset hx hy (openSegment_subset_segment ℝ _ _ hw))
    · obtain ⟨u,v',_,hv,hSum,rfl⟩ := hw
      rw [orientation_combination _ _ _ _ hSum,hXZero,mul_zero,zero_add]
      exact mul_pos hv hY
    · obtain ⟨u,v',hu,_,hSum,rfl⟩ := hw
      rw [orientation_combination _ _ _ _ hSum,hYZero,mul_zero,add_zero]
      exact mul_pos hu hX
  have hShortcut : Sees R x y := segment_subset_closure_openSegment.trans (closure_minimal hInterior S.closed)
  exact vertex_minimum_corner_cannot_shortcut S hLeft hCompact hWalk hMinimum hCorner
    hPositive.ne' hIncoming hOutgoing hShortcut

end

end ConvexLean.PolygonVisibility.ParentJournal
