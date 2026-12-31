import ConvexLean.PolygonFunnelWedge
import Mathlib.Topology.MetricSpace.Thickening

/-! The left winding does not change along the open part of an isolated
directed trace edge. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

/-- The winding value immediately to the left of the specified edge point. -/
def Trace.LeftEdgeWindingAt (K : Trace n) (P : Input n) (e : Fin n × Fin n)
    (z : Point) (value : ℤ) : Prop :=
  ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball z r,
    0 < orient (P.pt e.1) (P.pt e.2) x → K.winding P x = value

private def shiftY (d : ℝ) (x : Point) : Point := (x.1,x.2+d)

private theorem shiftY_orientation (d : ℝ) (a b x : Point) :
    orient a b (shiftY d x) = orient a b x+(b.1-a.1)*d := by
  unfold shiftY orient
  dsimp
  ring

private theorem shiftY_dist (d : ℝ) (x : Point) : dist (shiftY d x) x = |d| := by
  rw [Prod.dist_eq]
  simp only [shiftY,dist_self,Real.dist_eq]
  rw [show x.2+d-x.2 = d by ring,max_eq_right (abs_nonneg _)]

private theorem shiftY_combo (d s t : ℝ) (z w : Point) (hSum : s+t=1) :
    s • shiftY d z+t • shiftY d w = shiftY d (s • z+t • w) := by
  apply Prod.ext
  · rfl
  · change s*(z.2+d)+t*(w.2+d) = s*z.2+t*w.2+d
    linear_combination d*hSum

/-- An isolated open edge point admits a well-defined left winding. -/
theorem Trace.left_edge_winding_exists (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    {e : Fin n × Fin n} (he : e ∈ K.edges) {z : Point}
    (hz : z ∈ segment ℝ (P.pt e.1) (P.pt e.2))
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2)) :
    ∃ value, K.LeftEdgeWindingAt P e z value := by
  let a := P.pt e.1
  let b := P.pt e.2
  have hDx : b.1-a.1 ≠ 0 := sub_ne_zero.mpr (fun h => K.distinct e he (hX h.symm))
  have hZero : orient a b z = 0 := segment_collinear hz
  obtain ⟨r,hr,hOff⟩ := K.portal_ball_avoids_other_edges hOnly
  let A := Metric.ball z r ∩ {x | 0 < orient a b x}
  have hConn : IsPreconnected A :=
    ((point_ball_convex z r).inter (convex_strict_orientation a b)).isPreconnected
  have hClear : A ⊆ (K.support P)ᶜ := by
    intro x hx hTrace
    obtain ⟨f,hf,hSeg⟩ := hTrace
    by_cases hEq : f = e
    · subst f
      exact (show 0 < orient a b x from hx.2).ne' (segment_collinear hSeg)
    · exact hOff x hx.1 f hf hEq hSeg
  have hAbove : 0 < orient a b (shiftY (b.1-a.1) z) := by
    rw [shiftY_orientation,hZero,zero_add]
    exact mul_self_pos.mpr hDx
  obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hZero hAbove (Metric.ball_mem_nhds z hr)
  exact ⟨K.winding P x,r,hr,fun y hy hY => K.winding_constant_on hX hConn hClear ⟨hy,hY⟩ ⟨hx,hPos⟩⟩

/-- A thin strip beside the subsegment between two open edge points avoids
all other trace edges, so their left winding values coincide. -/
theorem Trace.left_edge_winding_eq (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    {e : Fin n × Fin n} (he : e ∈ K.edges)
    (hIsolated : ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {z w : Point} (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2))
    (hw : w ∈ openSegment ℝ (P.pt e.1) (P.pt e.2))
    {value other : ℤ} (hValue : K.LeftEdgeWindingAt P e z value)
    (hOther : K.LeftEdgeWindingAt P e w other) : value = other := by
  let a := P.pt e.1
  let b := P.pt e.2
  let sides := {f : Fin n × Fin n // f ∈ K.edges ∧ f ≠ e}
  let support : Set Point := ⋃ f : sides, segment ℝ (P.pt f.1.1) (P.pt f.1.2)
  have hClosed : IsClosed support := isClosed_iUnion_of_finite fun _ => closed_edge_segment _ _
  have hBase : segment ℝ z w ⊆ openSegment ℝ a b :=
    (convex_openSegment (𝕜 := ℝ) a b).segment_subset hz hw
  have hAway : segment ℝ z w ⊆ supportᶜ := by
    intro center hCenter hTrace
    obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hTrace
    exact hIsolated center (hBase hCenter) f.1 f.2.1 f.2.2 hf
  have hCompact : IsCompact (segment ℝ z w) := by
    rw [← convexHull_pair]
    exact (show ({z,w} : Set Point).Finite by simp).isCompact_convexHull ℝ
  obtain ⟨ρ,hρ,hBand⟩ := hCompact.exists_thickening_subset_open hClosed.isOpen_compl hAway
  obtain ⟨r,hr,hAtZ⟩ := hValue
  obtain ⟨s,hs,hAtW⟩ := hOther
  let ε := min ρ (min r s)/2
  have hMin : 0 < min ρ (min r s) := lt_min hρ (lt_min hr hs)
  have hε : 0 < ε := half_pos hMin
  have hSmall : ε < min ρ (min r s) := half_lt_self hMin
  have hDx : b.1-a.1 ≠ 0 := sub_ne_zero.mpr (fun h => K.distinct e he (hX h.symm))
  obtain ⟨d,hd,hPos⟩ : ∃ d : ℝ, |d| = ε ∧ 0 < (b.1-a.1)*d := by
    rcases lt_or_gt_of_ne hDx with hNeg | hPos
    · exact ⟨-ε,by rw [abs_neg,abs_of_pos hε],mul_pos_of_neg_of_neg hNeg (neg_neg_of_pos hε)⟩
    · exact ⟨ε,abs_of_pos hε,mul_pos hPos hε⟩
  have hShiftPos {c : Point} (hc : c ∈ segment ℝ z w) : 0 < orient a b (shiftY d c) := by
    have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ (hBase hc))
    rw [shiftY_orientation,hZero,zero_add]
    exact hPos
  have hOff : segment ℝ (shiftY d z) (shiftY d w) ⊆ (K.support P)ᶜ := by
    intro x hx hTrace
    obtain ⟨u,v,hu,hv,hSum,rfl⟩ := hx
    rw [shiftY_combo d u v z w hSum] at hTrace
    let center := u • z+v • w
    have hc : center ∈ segment ℝ z w := ⟨u,v,hu,hv,hSum,rfl⟩
    obtain ⟨f,hf,hOn⟩ := hTrace
    by_cases hEq : f = e
    · subst f
      exact (hShiftPos hc).ne' (segment_collinear hOn)
    · have hNear : shiftY d center ∈ Metric.ball center ρ := by
        rw [Metric.mem_ball,shiftY_dist,hd]
        exact hSmall.trans_le (min_le_left _ _)
      exact hBand (Metric.ball_subset_thickening hc ρ hNear) (Set.mem_iUnion.mpr ⟨⟨f,hf,hEq⟩,hOn⟩)
  have hZNear : shiftY d z ∈ Metric.ball z r := by
    rw [Metric.mem_ball,shiftY_dist,hd]
    exact hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hWNear : shiftY d w ∈ Metric.ball w s := by
    rw [Metric.mem_ball,shiftY_dist,hd]
    exact hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [← hAtZ _ hZNear (hShiftPos (left_mem_segment ℝ z w)),
    ← hAtW _ hWNear (hShiftPos (right_mem_segment ℝ z w))]
  exact K.winding_constant_on hX (convex_segment _ _).isPreconnected hOff
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

end

end ConvexLean.PolygonVisibility.PolygonWinding
