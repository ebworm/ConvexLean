import ConvexLean.PolygonFunnelSightLine

/-! Left-side winding propagates through the corner of a simple
polygonal trace on its convex or reflex wedge. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- The left wedge of a directed corner, restricted to a ball around its vertex. -/
def leftCornerWedge (a v b : Point) (r : ℝ) : Set Point :=
  Metric.ball v r ∩
    if 0 < orient a v b then {x | 0 < orient a v x} ∩ {x | 0 < orient v b x}
    else {x | 0 < orient a v x} ∪ {x | 0 < orient v b x}

private theorem orient_a_v_v (a v : Point) : orient a v v = 0 := by simp [orient,mul_comm]

private theorem orient_v_b_v (v b : Point) : orient v b v = 0 := by simp [orient]

theorem left_halfball_reaches {p q z : Point} (hz : orient p q z = 0)
    {y : Point} (hy : 0 < orient p q y) {A : Set Point} (hA : A ∈ 𝓝 z) :
    ∃ x ∈ A, 0 < orient p q x := by
  have hCl : z ∈ closure (openSegment ℝ z y) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ z y)
  obtain ⟨x,hx,hOpen⟩ := mem_closure_iff_nhds.mp hCl A hA
  refine ⟨x,hx,?_⟩
  obtain ⟨u,t,_,ht,hSum,rfl⟩ := hOpen
  rw [orientation_combination _ _ _ _ hSum,hz,mul_zero,zero_add]
  exact mul_pos ht hy

private theorem reflex_caps_intersect {a v b : Point} (hTurn : orient a v b < 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Metric.ball v r, 0 < orient a v x ∧ 0 < orient v b x := by
  let y := (2 : ℝ) • v - (1/2 : ℝ) • (a+b)
  have hIn : orient a v y = (-1/2 : ℝ)*orient a v b := by
    simp [y,orient]
    ring
  have hOut : orient v b y = (-1/2 : ℝ)*orient v b a := by
    simp [y,orient]
    ring
  have hGoIn : 0 < orient a v y := by rw [hIn]; exact mul_pos_of_neg_of_neg (by norm_num) hTurn
  have hGoOut : 0 < orient v b y := by
    rw [hOut,← orient_cycle a v b]
    exact mul_pos_of_neg_of_neg (by norm_num) hTurn
  have hCl : v ∈ closure (openSegment ℝ v y) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ v y)
  obtain ⟨x,hx,hOpen⟩ := mem_closure_iff_nhds.mp hCl _ (Metric.ball_mem_nhds v hr)
  refine ⟨x,hx,?_⟩
  obtain ⟨u,t,_,ht,hSum,rfl⟩ := hOpen
  constructor
  · rw [orientation_combination _ _ _ _ hSum,orient_a_v_v,mul_zero,zero_add]
    exact mul_pos ht hGoIn
  · rw [orientation_combination _ _ _ _ hSum,orient_v_b_v,mul_zero,zero_add]
    exact mul_pos ht hGoOut

/-- Both halves of the left wedge at a reflex corner belong to the same
component. At a convex corner the left wedge is itself convex. -/
theorem leftCornerWedge_preconnected {a v b : Point} (hTurn : orient a v b ≠ 0)
    {r : ℝ} (hr : 0 < r) : IsPreconnected (leftCornerWedge a v b r) := by
  let posIn : Set Point := {x | 0 < orient a v x}
  let posOut : Set Point := {x | 0 < orient v b x}
  let ball := Metric.ball v r
  by_cases hPos : 0 < orient a v b
  · rw [leftCornerWedge,if_pos hPos]
    exact ((point_ball_convex v r).inter
      ((convex_strict_orientation a v).inter (convex_strict_orientation v b))).isPreconnected
  · rw [leftCornerWedge,if_neg hPos]
    change IsPreconnected (ball ∩ (posIn ∪ posOut))
    rw [Set.inter_union_distrib_left]
    obtain ⟨x,hx,hi,ho⟩ := reflex_caps_intersect (lt_of_le_of_ne (le_of_not_gt hPos) hTurn) hr
    have hA := ((point_ball_convex v r).inter (convex_strict_orientation a v)).isPreconnected
    have hB := ((point_ball_convex v r).inter (convex_strict_orientation v b)).isPreconnected
    exact hA.union x ⟨hx,hi⟩ ⟨hx,ho⟩ hB

private theorem outgoing_orient_on_incoming {a v b x : Point}
    (hx : x ∈ segment ℝ a v) :
    ∃ t ≥ (0 : ℝ), orient v b x = t*orient a v b := by
  obtain ⟨s,t,hs,_,hSum,rfl⟩ := hx
  refine ⟨s,hs,?_⟩
  rw [orientation_combination _ _ _ _ hSum,orient_v_b_v,mul_zero,add_zero,orient_cycle a v b]

private theorem incoming_orient_on_outgoing {a v b x : Point}
    (hx : x ∈ segment ℝ v b) :
    ∃ t ≥ (0 : ℝ), orient a v x = t*orient a v b := by
  obtain ⟨s,t,_,ht,hSum,rfl⟩ := hx
  exact ⟨t,ht,by rw [orientation_combination _ _ _ _ hSum,orient_a_v_v,mul_zero,zero_add]⟩

/-- The left wedge excludes the two incident trace edges at a corner. -/
theorem leftCornerWedge_off_rays {a v b : Point} {r : ℝ} :
    leftCornerWedge a v b r ⊆ (segment ℝ a v ∪ segment ℝ v b)ᶜ := by
  intro x hx hRays
  by_cases hPos : 0 < orient a v b
  · rw [leftCornerWedge,if_pos hPos] at hx
    rcases hRays with hFirst | hSecond
    · exact (show 0 < orient a v x from hx.2.1).ne' (segment_collinear hFirst)
    · exact (show 0 < orient v b x from hx.2.2).ne' (segment_collinear hSecond)
  · rw [leftCornerWedge,if_neg hPos] at hx
    have hNonpos := le_of_not_gt hPos
    rcases hRays with hFirst | hSecond
    · obtain ⟨t,ht,hValue⟩ := outgoing_orient_on_incoming (b := b) hFirst
      rcases hx.2 with hi | ho
      · exact (show 0 < orient a v x from hi).ne' (segment_collinear hFirst)
      · exact (not_lt_of_ge (hValue.symm ▸ mul_nonpos_of_nonneg_of_nonpos ht hNonpos)) ho
    · obtain ⟨t,ht,hValue⟩ := incoming_orient_on_outgoing (a := a) hSecond
      rcases hx.2 with hi | ho
      · exact (not_lt_of_ge (hValue.symm ▸ mul_nonpos_of_nonneg_of_nonpos ht hNonpos)) hi
      · exact (show 0 < orient v b x from ho).ne' (segment_collinear hSecond)

/-- Windings on the near left sides of both incident edges agree whenever
only those edges meet the ball. -/
theorem Trace.winding_constant_on_left_corner (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) {a v b : Point}
    (hTurn : orient a v b ≠ 0) {r : ℝ} (hr : 0 < r)
    (hIsolated : ∀ x ∈ Metric.ball v r, x ∈ K.support P →
      x ∈ segment ℝ a v ∪ segment ℝ v b)
    {x y : Point} (hx : x ∈ leftCornerWedge a v b r) (hy : y ∈ leftCornerWedge a v b r) :
    K.winding P x = K.winding P y := by
  apply K.winding_constant_on hX (leftCornerWedge_preconnected hTurn hr) _ hx hy
  intro w hw hTrace
  exact leftCornerWedge_off_rays hw (hIsolated w hw.1 hTrace)

end

end ConvexLean.PolygonVisibility.PolygonWinding
