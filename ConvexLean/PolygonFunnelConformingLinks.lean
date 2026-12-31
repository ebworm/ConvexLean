import ConvexLean.PolygonFunnelTriangleDirectory
import ConvexLean.PolygonFunnelWedge

/-! In a conforming triangular mesh, a shared edge has at most one incident
triangle on each side. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open PolygonWinding (left_halfball_reaches)

noncomputable section

private theorem orient_continuous (a b : Point) : Continuous (orient a b) := by
  unfold orient
  fun_prop

/-- Just inside an open base edge, a half-ball lies in the triangle interior. -/
theorem triangle_interior_near_open_base {a b t z : Point} (hSign : 0 < orient a b t)
    (hz : z ∈ openSegment ℝ a b) :
    ∃ r > (0 : ℝ), ∀ w ∈ Metric.ball z r, 0 < orient a b w →
      w ∈ interior (Projection.triangle a b t) := by
  obtain ⟨s,u,hs,hu,hSum,rfl⟩ := hz
  have hFirst : 0 < orient b t (s • a+u • b) := by
    have hZero : orient b t b = 0 := by simp [orient]
    rw [orientation_combination _ _ _ _ hSum,← orient_cycle a b t,hZero,mul_zero,add_zero]
    exact mul_pos hs hSign
  have hSecond : 0 < orient t a (s • a+u • b) := by
    have hZero : orient t a a = 0 := by simp [orient,mul_comm]
    rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,zero_add,orient_cycle t a b]
    exact mul_pos hu hSign
  let H := {x : Point | 0 < orient b t x} ∩ {x : Point | 0 < orient t a x}
  have hOpen : IsOpen H := (isOpen_lt continuous_const (orient_continuous _ _)).inter
    (isOpen_lt continuous_const (orient_continuous _ _))
  have hCenter : s • a+u • b ∈ H := ⟨hFirst,hSecond⟩
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hCenter)
  refine ⟨r,hr,fun w hw h => ?_⟩
  exact (Projection.mem_interior_triangle_iff hSign).mpr ⟨h,(hBall hw).1,(hBall hw).2⟩

/-- Two nondegenerate triangles on the same side of a common edge have
an interior intersection. -/
theorem same_side_triangles_interiors_meet {a b u v : Point}
    (hu : 0 < orient a b u) (hv : 0 < orient a b v) :
    (interior (Projection.triangle a b u) ∩ interior (Projection.triangle a b v)).Nonempty := by
  let z := (1/2 : ℝ) • a+(1/2 : ℝ) • b
  have hz : z ∈ openSegment ℝ a b := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hZero : orient a b z = 0 := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨r,hr,hFirst⟩ := triangle_interior_near_open_base hu hz
  obtain ⟨s,hs,hSecond⟩ := triangle_interior_near_open_base hv hz
  have hNear := Metric.ball_mem_nhds z (lt_min hr hs)
  obtain ⟨w,hw,hPos⟩ := left_halfball_reaches hZero hu hNear
  exact ⟨w,hFirst w (Metric.ball_subset_ball (min_le_left _ _) hw) hPos,
    hSecond w (Metric.ball_subset_ball (min_le_right _ _) hw) hPos⟩

private theorem triangle_swap (a b t : Point) :
    Projection.triangle b a t = Projection.triangle a b t := by
  unfold Projection.triangle
  rw [Set.insert_comm]

/-- Interior-disjoint triangles incident to the same edge lie on opposite
sides of that edge. -/
theorem conforming_shared_edge_opposite_sides {a b u v : Point}
    (hu : orient a b u ≠ 0) (hv : orient a b v ≠ 0)
    (hDisj : Disjoint (interior (Projection.triangle a b u)) (interior (Projection.triangle a b v))) :
    orient a b u * orient a b v < 0 := by
  rcases lt_or_gt_of_ne hu with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2
  · have hu' : 0 < orient b a u := by rw [orient_swap b a]; exact neg_pos.mpr h1
    have hv' : 0 < orient b a v := by rw [orient_swap b a]; exact neg_pos.mpr h2
    obtain ⟨w,hw1,hw2⟩ := same_side_triangles_interiors_meet hu' hv'
    rw [triangle_swap a b u] at hw1
    rw [triangle_swap a b v] at hw2
    exact False.elim (Set.disjoint_left.mp hDisj hw1 hw2)
  · exact mul_neg_of_neg_of_pos h1 h2
  · exact mul_neg_of_pos_of_neg h1 h2
  · obtain ⟨w,hw1,hw2⟩ := same_side_triangles_interiors_meet h1 h2
    exact False.elim (Set.disjoint_left.mp hDisj hw1 hw2)

/-- Three different nondegenerate triangles cannot all be incident to the
same edge with pairwise disjoint interiors. -/
theorem conforming_edge_at_most_two {a b u v w : Point}
    (hu : orient a b u ≠ 0) (hv : orient a b v ≠ 0) (hw : orient a b w ≠ 0)
    (hUV : Disjoint (interior (Projection.triangle a b u)) (interior (Projection.triangle a b v)))
    (hUW : Disjoint (interior (Projection.triangle a b u)) (interior (Projection.triangle a b w)))
    (hVW : Disjoint (interior (Projection.triangle a b v)) (interior (Projection.triangle a b w))) :
    False := by
  have h₁ := conforming_shared_edge_opposite_sides hu hv hUV
  have h₂ := conforming_shared_edge_opposite_sides hu hw hUW
  have h₃ := conforming_shared_edge_opposite_sides hv hw hVW
  have hProd := mul_pos_of_neg_of_neg h₁ h₂
  have hBad := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg (orient a b u)) h₃.le
  rw [show (orient a b u * orient a b v) * (orient a b u * orient a b w) =
    (orient a b u * orient a b u) * (orient a b v * orient a b w) by ring] at hProd
  exact hProd.not_ge hBad

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
