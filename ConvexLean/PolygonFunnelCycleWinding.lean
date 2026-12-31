import ConvexLean.PolygonFunnelIsolation

/-! The left winding of a simple directed funnel cycle is the same along
every open edge. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

/-- One left winding value holds all along the open trace edge. -/
def Trace.LeftEdgeWinding (K : Trace n) (P : Input n) (e : Fin n × Fin n)
    (value : ℤ) : Prop :=
  ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2), K.LeftEdgeWindingAt P e z value

/-- Any one open point of an isolated edge determines the side winding
along that edge. -/
theorem Trace.left_edge_winding_of_point (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) {e : Fin n × Fin n} (he : e ∈ K.edges)
    (hIsolated : ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2))
    {value : ℤ} (hHere : K.LeftEdgeWindingAt P e z value) : K.LeftEdgeWinding P e value := by
  intro w hw
  obtain ⟨other,hOther⟩ := K.left_edge_winding_exists hX he
    (openSegment_subset_segment ℝ _ _ hw) (hIsolated w hw)
  have hEq := K.left_edge_winding_eq hX he hIsolated hz hw hHere hOther
  exact hEq.symm ▸ hOther

theorem open_edge_samples_near_corner (a v b : Point) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ openSegment ℝ a v, ∃ w ∈ openSegment ℝ v b,
      z ∈ Metric.ball v r ∧ w ∈ Metric.ball v r := by
  have hEnd : v ∈ closure (openSegment ℝ a v) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ a v)
  have hStart : v ∈ closure (openSegment ℝ v b) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ v b)
  obtain ⟨z,hzBall,hz⟩ := mem_closure_iff_nhds.mp hEnd _ (Metric.ball_mem_nhds v hr)
  obtain ⟨w,hwBall,hw⟩ := mem_closure_iff_nhds.mp hStart _ (Metric.ball_mem_nhds v hr)
  exact ⟨z,hz,w,hw,hzBall,hwBall⟩

/-- The winding side propagates across the junction to an isolated next edge. -/
theorem Trace.left_edge_winding_next (K : Trace n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun p => (P.pt p).1) {a v b : Fin n}
    (hIncoming : (a,v) ∈ K.edges) (hOutgoing : (v,b) ∈ K.edges) (hDifferent : a ≠ b)
    (hIsolated : ∀ w ∈ openSegment ℝ (P.pt v) (P.pt b),
      ∀ f ∈ K.edges, f ≠ (v,b) → w ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {value : ℤ} (hWinding : K.LeftEdgeWinding P (a,v) value) :
    K.LeftEdgeWinding P (v,b) value := by
  obtain ⟨r,hr,hBall⟩ := K.corner_ball_avoids_other_edges hGP hIncoming hOutgoing
  obtain ⟨z,hz,w,hw,hNearZ,hNearW⟩ := open_edge_samples_near_corner (P.pt a) (P.pt v) (P.pt b) hr
  obtain ⟨other,hOther⟩ := K.left_edge_winding_exists hX hOutgoing
    (openSegment_subset_segment ℝ _ _ hw) (hIsolated w hw)
  have hTurn := hGP a v b (K.distinct _ hIncoming) hDifferent (K.distinct _ hOutgoing)
  have hEq := K.left_corner_winding_eq hX hIncoming hOutgoing hTurn hr hBall
    hz hw hNearZ hNearW (hWinding z hz) hOther
  exact K.left_edge_winding_of_point hX hOutgoing hIsolated hw (hEq.symm ▸ hOther)

/-- A prescribed side winding at one point propagates around an isolated
directed cycle with distinct vertices. -/
theorem left_edge_winding_cycle {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 3 ≤ cycle.length) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun p => (P.pt p).1)
    (K : Trace n) (hK : K = ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength))
    (hIsolated : ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {base : Fin n × Fin n} (hBase : base ∈ K.edges) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt base.1) (P.pt base.2)) {value : ℤ}
    (hWinding : K.LeftEdgeWindingAt P base z value) :
    ∀ e ∈ K.edges, K.LeftEdgeWinding P e value := by
  subst K
  let trace := ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength)
  let turn := finRotate cycle.length
  let label (i : Fin cycle.length) := cycle[i.val]
  let edge (i : Fin cycle.length) := (label i,label (turn i))
  have hEdge (i : Fin cycle.length) : edge i ∈ trace.edges :=
    (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mpr ⟨i,rfl⟩
  obtain ⟨start,hStart⟩ := (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mp hBase
  change base = edge start at hStart
  have hInit : trace.LeftEdgeWinding P (edge start) value := by
    rw [hStart] at hz hWinding
    exact trace.left_edge_winding_of_point hX (hEdge start) (hIsolated _ (hEdge start)) hz hWinding
  have hStep (i : Fin cycle.length) (hAt : trace.LeftEdgeWinding P (edge i) value) :
      trace.LeftEdgeWinding P (edge (turn i)) value := by
    have hDifferent : label i ≠ label (turn (turn i)) := by
      intro hEq
      have hRev : edge (turn i) = ((edge i).2,(edge i).1) := Prod.ext rfl hEq.symm
      have hNoRev := ParentJournal.Trace.ofCycle_no_reverse hSimple hLength (hEdge i)
      exact hNoRev (hRev ▸ hEdge (turn i))
    exact trace.left_edge_winding_next hGP hX (hEdge i) (hEdge (turn i)) hDifferent
      (hIsolated _ (hEdge (turn i))) hAt
  have hMoves (i : Fin cycle.length) : turn i ≠ i :=
    fun h => trace.distinct _ (hEdge i) (congrArg label h.symm)
  have hRun (steps : ℕ) : trace.LeftEdgeWinding P (edge ((turn ^ steps) start)) value := by
    induction steps with
    | zero => simpa only [pow_zero,Equiv.Perm.one_apply] using hInit
    | succ steps ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact hStep _ ih
  intro e he
  obtain ⟨j,hJ⟩ := (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mp he
  change e = edge j at hJ
  have hFullCycle : Equiv.Perm.IsCycle turn := isCycle_finRotate_of_le ((by decide : 2 ≤ 3).trans hLength)
  obtain ⟨steps,hReach⟩ := hFullCycle.exists_pow_eq (hMoves start) (hMoves j)
  have hTaken := hRun steps
  rw [hReach] at hTaken
  exact hJ.symm ▸ hTaken

end

end ConvexLean.PolygonVisibility.PolygonWinding
