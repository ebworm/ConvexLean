import ConvexLean.PolygonFunnelTraceReverse

/-! The winding on the right of the forward trace is propagated as the
left winding of the reversed cycle. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

/-- Following the reverse rotation visits all directed edges of the reversed
cycle, so a winding value propagates around that cycle as well. -/
theorem left_edge_winding_reversed_cycle {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 3 ≤ cycle.length) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun p => (P.pt p).1)
    (K : Trace n) (hK : K = ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength))
    (hIsolated : ∀ e ∈ K.reversed.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.reversed.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {base : Fin n × Fin n} (hBase : base ∈ K.reversed.edges) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt base.1) (P.pt base.2)) {value : ℤ}
    (hWinding : K.reversed.LeftEdgeWindingAt P base z value) :
    ∀ e ∈ K.reversed.edges, K.reversed.LeftEdgeWinding P e value := by
  subst K
  let trace := ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength)
  let forward := finRotate cycle.length
  let turn : Equiv.Perm (Fin cycle.length) := forward⁻¹
  let label (i : Fin cycle.length) := cycle[i.val]
  let edge (i : Fin cycle.length) := (label i,label (turn i))
  have hEdge (i : Fin cycle.length) : edge i ∈ trace.reversed.edges := by
    apply trace.mem_reversed.mpr
    exact (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mpr
      ⟨turn i,Prod.ext rfl (congrArg label (forward.apply_symm_apply i).symm)⟩
  have hOccurrence (e : Fin n × Fin n) (he : e ∈ trace.reversed.edges) :
      ∃ j : Fin cycle.length, e = edge j := by
    rcases e with ⟨a,b⟩
    obtain ⟨i,hi⟩ := (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mp (trace.mem_reversed.mp he)
    change (b,a) = (label i,label (forward i)) at hi
    refine ⟨forward i,Prod.ext (congrArg Prod.snd hi) ?_⟩
    exact (congrArg Prod.fst hi).trans (congrArg label (forward.symm_apply_apply i).symm)
  obtain ⟨start,hStart⟩ := hOccurrence base hBase
  have hInit : trace.reversed.LeftEdgeWinding P (edge start) value := by
    rw [hStart] at hz hWinding
    exact trace.reversed.left_edge_winding_of_point hX (hEdge start) (hIsolated _ (hEdge start)) hz hWinding
  have hStep (i : Fin cycle.length) (hAt : trace.reversed.LeftEdgeWinding P (edge i) value) :
      trace.reversed.LeftEdgeWinding P (edge (turn i)) value := by
    have hDifferent : label i ≠ label (turn (turn i)) := by
      intro hEq
      have hRev : (label (turn (turn i)),label (turn i)) ∈ trace.edges := trace.mem_reversed.mp (hEdge (turn i))
      rw [← hEq] at hRev
      have hOriginal : (label (turn i),label i) ∈ trace.edges := trace.mem_reversed.mp (hEdge i)
      exact ParentJournal.Trace.ofCycle_no_reverse hSimple hLength hOriginal hRev
    exact trace.reversed.left_edge_winding_next hGP hX (hEdge i) (hEdge (turn i)) hDifferent
      (hIsolated _ (hEdge (turn i))) hAt
  have hMoves (i : Fin cycle.length) : turn i ≠ i :=
    fun h => trace.reversed.distinct _ (hEdge i) (congrArg label h.symm)
  have hRun (steps : ℕ) : trace.reversed.LeftEdgeWinding P (edge ((turn ^ steps) start)) value := by
    induction steps with
    | zero => simpa only [pow_zero,Equiv.Perm.one_apply] using hInit
    | succ steps ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact hStep _ ih
  intro e he
  obtain ⟨j,hJ⟩ := hOccurrence e he
  have hFullCycle : Equiv.Perm.IsCycle turn := (isCycle_finRotate_of_le ((by decide : 2 ≤ 3).trans hLength)).inv
  obtain ⟨steps,hReach⟩ := hFullCycle.exists_pow_eq (hMoves start) (hMoves j)
  have hTaken := hRun steps
  rw [hReach] at hTaken
  exact hJ.symm ▸ hTaken

/-- Isolation of every open edge is invariant under reversal. -/
theorem Trace.open_edges_isolated_reversed (K : Trace n)
    (hIsolated : ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2)) :
    ∀ e ∈ K.reversed.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.reversed.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2) := by
  rintro ⟨a,b⟩ he z hz ⟨c,d⟩ hf hDiff hOn
  have hz' : z ∈ openSegment ℝ (P.pt b) (P.pt a) := by rw [openSegment_symm]; exact hz
  have hOn' : z ∈ segment ℝ (P.pt d) (P.pt c) := by rw [segment_symm]; exact hOn
  have hDiff' : (d,c) ≠ (b,a) := fun h => hDiff (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  exact hIsolated (b,a) (K.mem_reversed.mp he) z hz' (d,c) (K.mem_reversed.mp hf) hDiff' hOn'

end

end ConvexLean.PolygonVisibility.PolygonWinding
