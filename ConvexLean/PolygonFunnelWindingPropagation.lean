import ConvexLean.PolygonFunnelEdgeWinding
import ConvexLean.PolygonFunnelArmTurns

/-! Connecting the winding on a directed edge with the winding in the
left wedge at its endpoint. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology List
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem continuous_corner_orientation (a b : Point) : Continuous (orient a b) := by
  unfold orient
  fun_prop

private theorem left_positive_witness {a b z : Point} (hDx : b.1 ≠ a.1)
    (hz : orient a b z = 0) : ∃ y, 0 < orient a b y := by
  let y : Point := (z.1,z.2+(b.1-a.1))
  have hLine : orient a b y = orient a b z+(b.1-a.1)*(b.1-a.1) := by
    unfold orient y
    dsimp
    ring
  exact ⟨y,by rw [hLine,hz,zero_add]; exact mul_self_pos.mpr (sub_ne_zero.mpr hDx)⟩

private theorem left_germ_sample_incoming (K : Trace n) {v a b : Fin n}
    (hX : Function.Injective fun p => (P.pt p).1) (hDistinct : a ≠ v)
    {r : ℝ} {z : Point} (hz : z ∈ openSegment ℝ (P.pt a) (P.pt v))
    (hNear : z ∈ Metric.ball (P.pt v) r)
    {value : ℤ} (hValue : K.LeftEdgeWindingAt P (a,v) z value) :
    ∃ x ∈ leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r, K.winding P x = value := by
  let A := P.pt a
  let V := P.pt v
  let B := P.pt b
  obtain ⟨ρ,hρ,hCap⟩ := hValue
  have hZero : orient A V z = 0 := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨y,hy⟩ := left_positive_witness (fun h => hDistinct (hX h.symm)) hZero
  let N := Metric.ball V r ∩ Metric.ball z ρ
  have hN : N ∈ 𝓝 z := Filter.inter_mem (Metric.isOpen_ball.mem_nhds hNear) (Metric.ball_mem_nhds z hρ)
  by_cases hTurn : 0 < orient A V B
  · have hOther : 0 < orient V B z := by
      obtain ⟨s,t,hs,_,hSum,rfl⟩ := hz
      have h0 : orient V B V = 0 := by simp [orient]
      rw [orientation_combination _ _ _ _ hSum,h0,mul_zero,add_zero,← orient_cycle A V B]
      exact mul_pos hs hTurn
    have hO : {x : Point | 0 < orient V B x} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (continuous_corner_orientation V B)).mem_nhds hOther
    obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hZero hy (Filter.inter_mem hN hO)
    have hWedge : x ∈ leftCornerWedge A V B r := by
      rw [leftCornerWedge,if_pos hTurn]
      exact ⟨hx.1.1,hPos,hx.2⟩
    exact ⟨x,hWedge,hCap x hx.1.2 hPos⟩
  · obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hZero hy hN
    have hWedge : x ∈ leftCornerWedge A V B r := by
      rw [leftCornerWedge,if_neg hTurn]
      exact ⟨hx.1,Or.inl hPos⟩
    exact ⟨x,hWedge,hCap x hx.2 hPos⟩

private theorem left_germ_sample_outgoing (K : Trace n) {v a b : Fin n}
    (hX : Function.Injective fun p => (P.pt p).1) (hDistinct : v ≠ b)
    {r : ℝ} {z : Point} (hz : z ∈ openSegment ℝ (P.pt v) (P.pt b))
    (hNear : z ∈ Metric.ball (P.pt v) r)
    {value : ℤ} (hValue : K.LeftEdgeWindingAt P (v,b) z value) :
    ∃ x ∈ leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r, K.winding P x = value := by
  let A := P.pt a
  let V := P.pt v
  let B := P.pt b
  obtain ⟨ρ,hρ,hCap⟩ := hValue
  have hZero : orient V B z = 0 := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨y,hy⟩ := left_positive_witness (fun h => hDistinct (hX h.symm)) hZero
  let N := Metric.ball V r ∩ Metric.ball z ρ
  have hN : N ∈ 𝓝 z := Filter.inter_mem (Metric.isOpen_ball.mem_nhds hNear) (Metric.ball_mem_nhds z hρ)
  by_cases hTurn : 0 < orient A V B
  · have hOther : 0 < orient A V z := by
      obtain ⟨s,t,_,ht,hSum,rfl⟩ := hz
      have h0 : orient A V V = 0 := by simp [orient,mul_comm]
      rw [orientation_combination _ _ _ _ hSum,h0,mul_zero,zero_add]
      exact mul_pos ht hTurn
    have hO : {x : Point | 0 < orient A V x} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (continuous_corner_orientation A V)).mem_nhds hOther
    obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hZero hy (Filter.inter_mem hN hO)
    have hWedge : x ∈ leftCornerWedge A V B r := by
      rw [leftCornerWedge,if_pos hTurn]
      exact ⟨hx.1.1,hx.2,hPos⟩
    exact ⟨x,hWedge,hCap x hx.1.2 hPos⟩
  · obtain ⟨x,hx,hPos⟩ := left_halfball_reaches hZero hy hN
    have hWedge : x ∈ leftCornerWedge A V B r := by
      rw [leftCornerWedge,if_neg hTurn]
      exact ⟨hx.1,Or.inr hPos⟩
    exact ⟨x,hWedge,hCap x hx.2 hPos⟩

/-- The left-side winding immediately before and after an isolated,
noncollinear corner is the same. -/
theorem Trace.left_corner_winding_eq (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) {a v b : Fin n}
    (hA : (a,v) ∈ K.edges) (hB : (v,b) ∈ K.edges)
    (hTurn : orient (P.pt a) (P.pt v) (P.pt b) ≠ 0) {r : ℝ} (hr : 0 < r)
    (hIsolated : ∀ x ∈ Metric.ball (P.pt v) r, x ∈ K.support P →
      x ∈ segment ℝ (P.pt a) (P.pt v) ∪ segment ℝ (P.pt v) (P.pt b))
    {z w : Point} (hz : z ∈ openSegment ℝ (P.pt a) (P.pt v))
    (hw : w ∈ openSegment ℝ (P.pt v) (P.pt b))
    (hNearZ : z ∈ Metric.ball (P.pt v) r) (hNearW : w ∈ Metric.ball (P.pt v) r)
    {value other : ℤ} (hValue : K.LeftEdgeWindingAt P (a,v) z value)
    (hOther : K.LeftEdgeWindingAt P (v,b) w other) : value = other := by
  obtain ⟨x,hx,hWindX⟩ := left_germ_sample_incoming K hX (K.distinct _ hA) hz hNearZ hValue
  obtain ⟨y,hy,hWindY⟩ := left_germ_sample_outgoing K hX (K.distinct _ hB) hw hNearW hOther
  exact hWindX.symm.trans ((K.winding_constant_on_left_corner hX hTurn hr hIsolated hx hy).trans hWindY)

/-- Nonzero winding on the left side of the incoming edge fills the left
wedge at an isolated corner with points of the polygon. -/
theorem Trace.left_corner_wedge_subset (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) {a v b : Fin n}
    (hA : (a,v) ∈ K.edges) (hTurn : orient (P.pt a) (P.pt v) (P.pt b) ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hIsolated : ∀ x ∈ Metric.ball (P.pt v) r, x ∈ K.support P →
      x ∈ segment ℝ (P.pt a) (P.pt v) ∪ segment ℝ (P.pt v) (P.pt b))
    (hIncluded : K.support P ⊆ R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ q ∉ R, ∀ u, q.1 < (P.pt u).1)
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt a) (P.pt v))
    (hNear : z ∈ Metric.ball (P.pt v) r)
    {value : ℤ} (hValue : K.LeftEdgeWindingAt P (a,v) z value) (hNonzero : value ≠ 0) :
    leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r ⊆ R := by
  obtain ⟨x,hx,hWindX⟩ := left_germ_sample_incoming K hX (K.distinct _ hA) hz hNear hValue
  intro y hy
  by_contra hOut
  have hEqual := K.winding_constant_on_left_corner hX hTurn hr hIsolated hx hy
  exact hNonzero (hWindX.symm.trans (hEqual.trans (K.winding_zero_exterior hX hIncluded hExterior hFar hOut)))

/-- A shortest arm has no left turn whenever the wound side adjacent on the
left of its incoming edge is the polygon side of the funnel. -/
theorem Trace.shortest_arm_turn_nonpositive (K : Trace n) (S : PolygonSides P R)
    (hX : Function.Injective fun p => (P.pt p).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {s t a v b : Fin n} {path : List (Fin n)} (hWalk : VertexWalk P R s t path)
    (hMinimum : MinimizesWalk P R s t path) (hCorner : [a,v,b] <:+: s :: path)
    (hA : (a,v) ∈ K.edges) {r : ℝ} (hr : 0 < r)
    (hIsolated : ∀ x ∈ Metric.ball (P.pt v) r, x ∈ K.support P →
      x ∈ segment ℝ (P.pt a) (P.pt v) ∪ segment ℝ (P.pt v) (P.pt b))
    (hIncluded : K.support P ⊆ R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ q ∉ R, ∀ u, q.1 < (P.pt u).1)
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt a) (P.pt v))
    (hNear : z ∈ Metric.ball (P.pt v) r)
    {value : ℤ} (hValue : K.LeftEdgeWindingAt P (a,v) z value) (hNonzero : value ≠ 0) :
    orient (P.pt a) (P.pt v) (P.pt b) ≤ 0 := by
  by_contra! hPositive
  have hWedge := K.left_corner_wedge_subset hX hA hPositive.ne' hr hIsolated hIncluded hExterior hFar
    hz hNear hValue hNonzero
  exact hPositive.not_ge (shortest_arm_turn_nonpositive_of_filled_left_wedge S hLeft hCompact
    hWalk hMinimum hCorner hr fun w hw h1 h2 => hWedge (by
      rw [leftCornerWedge,if_pos hPositive]
      exact ⟨hw,h1,h2⟩))

end

end ConvexLean.PolygonVisibility.PolygonWinding
