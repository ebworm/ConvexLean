import ConvexLean.PolygonGermComponents

/-! The outward neighborhoods follow a single component around a simple
trace, including at its convex and reflex corners. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

theorem Trace.reverse_leftGerm_exterior (K : Trace n) (hIso : K.Isolated P) (hOri : K.Oriented P)
    {e : Fin n × Fin n} (he : e ∈ K.reversed.edges) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) :
    leftGerm (P.pt e.1) (P.pt e.2) z (K.filled P)ᶜ := by
  have hE : (e.2,e.1) ∈ K.edges := K.mem_reversed.mp he
  have hz' : z ∈ openSegment ℝ (P.pt e.2) (P.pt e.1) := by rwa [openSegment_symm]
  obtain ⟨r,hr,hGerm⟩ := K.filled_left_neighborhood hIso hOri hE hz'
  apply leftGerm_iff_cap.mpr
  refine ⟨r,hr,fun y hy => (hGerm y hy.1).2 ?_⟩
  rw [orient_swap (P.pt e.2) (P.pt e.1)]
  exact neg_neg_of_pos hy.2

theorem Trace.exterior_component_next_reversed (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : K.Isolated P) (hOri : K.Oriented P) {a v b : Fin n}
    (hIn : (a,v) ∈ K.reversed.edges) (hOut : (v,b) ∈ K.reversed.edges) (hDifferent : a ≠ b)
    {c : Point}
    (hInside : ∀ z ∈ openSegment ℝ (P.pt a) (P.pt v),
      leftGerm (P.pt a) (P.pt v) z (connectedComponentIn (K.filled P)ᶜ c)) :
    ∀ z ∈ openSegment ℝ (P.pt v) (P.pt b),
      leftGerm (P.pt v) (P.pt b) z (connectedComponentIn (K.filled P)ᶜ c) := by
  let U := (K.filled P)ᶜ
  let C := connectedComponentIn U c
  have hAx : (P.pt v).1 ≠ (P.pt a).1 := fun h => K.reversed.distinct _ hIn (hX h.symm)
  have hBx : (P.pt b).1 ≠ (P.pt v).1 := fun h => K.reversed.distinct _ hOut (hX h.symm)
  have hTurn := hGP a v b (K.reversed.distinct _ hIn) hDifferent (K.reversed.distinct _ hOut)
  obtain ⟨r,hr,hBall⟩ := K.reversed.corner_ball_avoids_other_edges hGP hIn hOut
  obtain ⟨z,hz,w,hw,hZNear,hWNear⟩ := open_edge_samples_near_corner (P.pt a) (P.pt v) (P.pt b) hr
  obtain ⟨p,hP,hPC⟩ := leftGerm_meets_corner_incoming hAx hz hZNear (hInside z hz)
  let W := leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r
  have hConn : IsPreconnected W := leftCornerWedge_preconnected hTurn hr
  have hOff : W ⊆ (K.support P)ᶜ := by
    intro x hx hxOn
    exact leftCornerWedge_off_rays hx (hBall x hx.1 (K.reversed_support.symm ▸ hxOn))
  have hW : W ⊆ U := by
    intro x hx hFilled
    rcases hFilled with hOn | hWind
    · exact hOff hx hOn
    · have hZero : K.winding P p = 0 := by
        by_contra hNeg
        exact connectedComponentIn_subset U c hPC (Or.inr hNeg)
      exact hWind ((K.winding_constant_on hX hConn hOff hx hP).trans hZero)
  have hCW := (connectedComponentIn_eq hPC).symm ▸ hConn.subset_connectedComponentIn hP hW
  have hUGerm := K.reverse_leftGerm_exterior hIso hOri hOut hw
  obtain ⟨s,hs,hCap⟩ := leftGerm_iff_cap.mp hUGerm
  have hCapGerm : leftGerm (P.pt v) (P.pt b) w (leftCap (P.pt v) (P.pt b) w s) :=
    leftGerm_iff_cap.mpr ⟨s,hs,Set.Subset.rfl⟩
  obtain ⟨q,hQ,hQCap⟩ := leftGerm_meets_corner_outgoing hBx hw hWNear hCapGerm
  have hQC := hCW hQ
  have hAllC := (connectedComponentIn_eq hQC).symm ▸
    (leftCap_preconnected (P.pt v) (P.pt b) w s).subset_connectedComponentIn hQCap hCap
  exact leftGerm_component_along_edge hBx (fun _ h => K.reverse_leftGerm_exterior hIso hOri hOut h) hw
    (leftGerm_iff_cap.mpr ⟨s,hs,hAllC⟩)

theorem Trace.exterior_component_all_reversed {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 3 ≤ cycle.length) (K : Trace n)
    (hK : K = ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : K.Isolated P) (hOri : K.Oriented P) {e : Fin n × Fin n}
    (he : e ∈ K.reversed.edges) {z c : Point} (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2))
    (hAt : leftGerm (P.pt e.1) (P.pt e.2) z (connectedComponentIn (K.filled P)ᶜ c)) :
    ∀ f ∈ K.reversed.edges, ∀ w ∈ openSegment ℝ (P.pt f.1) (P.pt f.2),
      leftGerm (P.pt f.1) (P.pt f.2) w (connectedComponentIn (K.filled P)ᶜ c) := by
  subst K
  let trace := ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength)
  let forward := finRotate cycle.length
  let turn : Equiv.Perm (Fin cycle.length) := forward⁻¹
  let label (i : Fin cycle.length) := cycle[i.val]
  let edge (i : Fin cycle.length) := (label i,label (turn i))
  let state (i : Fin cycle.length) :=
    ∀ w ∈ openSegment ℝ (P.pt (edge i).1) (P.pt (edge i).2),
      leftGerm (P.pt (edge i).1) (P.pt (edge i).2) w (connectedComponentIn (trace.filled P)ᶜ c)
  have hEdge (i : Fin cycle.length) : edge i ∈ trace.reversed.edges := by
    apply trace.mem_reversed.mpr
    exact (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mpr
      ⟨turn i,Prod.ext rfl (congrArg label (forward.apply_symm_apply i).symm)⟩
  have hOccurrence (f : Fin n × Fin n) (hf : f ∈ trace.reversed.edges) :
      ∃ j : Fin cycle.length, f = edge j := by
    rcases f with ⟨a,b⟩
    obtain ⟨i,hi⟩ := (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mp (trace.mem_reversed.mp hf)
    change (b,a) = (label i,label (forward i)) at hi
    refine ⟨forward i,Prod.ext (congrArg Prod.snd hi) ?_⟩
    exact (congrArg Prod.fst hi).trans (congrArg label (forward.symm_apply_apply i).symm)
  obtain ⟨start,rfl⟩ := hOccurrence e he
  have hDx : (P.pt (edge start).2).1 ≠ (P.pt (edge start).1).1 :=
    fun h => trace.reversed.distinct _ he (hX h.symm)
  have hStart : state start := leftGerm_component_along_edge hDx
    (fun _ hw => trace.reverse_leftGerm_exterior hIso hOri he hw) hz hAt
  have hStep (i : Fin cycle.length) (hI : state i) : state (turn i) := by
    have hDifferent : label i ≠ label (turn (turn i)) := by
      intro hEq
      have hRev : (label (turn (turn i)),label (turn i)) ∈ trace.edges := trace.mem_reversed.mp (hEdge (turn i))
      rw [← hEq] at hRev
      have hOriginal : (label (turn i),label i) ∈ trace.edges := trace.mem_reversed.mp (hEdge i)
      exact ParentJournal.Trace.ofCycle_no_reverse hSimple hLength hOriginal hRev
    exact trace.exterior_component_next_reversed hGP hX hIso hOri (hEdge i) (hEdge (turn i)) hDifferent hI
  have hMoves (i : Fin cycle.length) : turn i ≠ i :=
    fun h => trace.reversed.distinct _ (hEdge i) (congrArg label h.symm)
  have hRun (steps : ℕ) : state ((turn ^ steps) start) := by
    induction steps with
    | zero => simpa only [pow_zero,Equiv.Perm.one_apply] using hStart
    | succ steps ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact hStep _ ih
  intro f hf
  obtain ⟨j,rfl⟩ := hOccurrence f hf
  have hFullCycle : Equiv.Perm.IsCycle turn := (isCycle_finRotate_of_le ((by decide : 2 ≤ 3).trans hLength)).inv
  obtain ⟨steps,hReach⟩ := hFullCycle.exists_pow_eq (hMoves start) (hMoves j)
  exact hReach ▸ hRun steps

end

end ConvexLean.PolygonVisibility.PolygonWinding
