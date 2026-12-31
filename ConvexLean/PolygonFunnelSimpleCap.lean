import ConvexLean.PolygonFunnelWoundConvex

/-! A connected cycle with locally convex filled neighborhoods bounds a
convex region. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem cycle_edge_travel {cycle : List (Fin n)} (hSimple : cycle.Nodup) (hLength : 2 ≤ cycle.length)
    (i : Fin cycle.length) :
    ∃ T f, Travel ((ParentJournal.Trace.ofCycle cycle hSimple hLength).filled P)
      (P.pt cycle[i.val]) (P.pt cycle[(finRotate _ i).val]) T f := by
  let K := ParentJournal.Trace.ofCycle cycle hSimple hLength
  let e := (cycle[i.val],cycle[(finRotate _ i).val])
  have he : e ∈ K.edges := (ParentJournal.Trace.mem_ofCycle_edges hSimple hLength).mpr ⟨i,rfl⟩
  have hSee : Sees (K.filled P) (P.pt e.1) (P.pt e.2) := fun _ hz => Or.inl ⟨e,he,hz⟩
  exact ⟨_,travel_of_segment hSee⟩

/-- A route along one directed cycle exists between any two trace points. -/
theorem travel_along_cycle_trace {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 2 ≤ cycle.length) (K : Trace n)
    (hK : K = ParentJournal.Trace.ofCycle cycle hSimple hLength) {x y : Point}
    (hx : x ∈ K.support P) (hy : y ∈ K.support P) :
    ∃ T f, Travel (K.filled P) x y T f := by
  subst K
  let K := ParentJournal.Trace.ofCycle cycle hSimple hLength
  let turn := finRotate cycle.length
  let label (i : Fin cycle.length) := cycle[i.val]
  have hEdge (i : Fin cycle.length) : (label i,label (turn i)) ∈ K.edges :=
    (ParentJournal.Trace.mem_ofCycle_edges hSimple hLength).mpr ⟨i,rfl⟩
  have hMoves (i : Fin cycle.length) : turn i ≠ i :=
    fun h => K.distinct _ (hEdge i) (congrArg label h.symm)
  have hAt (i : Fin cycle.length) : P.pt (label i) ∈ K.filled P :=
    Or.inl ⟨_,hEdge i,left_mem_segment ℝ _ _⟩
  obtain ⟨e,he,hxOn⟩ := hx
  obtain ⟨g,hg,hyOn⟩ := hy
  obtain ⟨i,hi⟩ := (ParentJournal.Trace.mem_ofCycle_edges hSimple hLength).mp he
  obtain ⟨j,hj⟩ := (ParentJournal.Trace.mem_ofCycle_edges hSimple hLength).mp hg
  change e = (label i,label (turn i)) at hi
  change g = (label j,label (turn j)) at hj
  subst e
  subst g
  have hIn : Sees (K.filled P) x (P.pt (label i)) := by
    intro w hw
    exact Or.inl ⟨_,hEdge i,(convex_segment _ _).segment_subset hxOn (left_mem_segment ℝ _ _) hw⟩
  have hOut : Sees (K.filled P) (P.pt (label j)) y := by
    intro w hw
    exact Or.inl ⟨_,hEdge j,(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hyOn hw⟩
  have hTravel (steps : ℕ) :
      ∃ T f, Travel (K.filled P) (P.pt (label i)) (P.pt (label ((turn ^ steps) i))) T f := by
    induction steps with
    | zero =>
      have hSee : Sees (K.filled P) (P.pt (label i)) (P.pt (label i)) := by
        rw [Sees,segment_same]
        exact Set.singleton_subset_iff.mpr (hAt i)
      rw [pow_zero,Equiv.Perm.one_apply]
      exact ⟨_,travel_of_segment hSee⟩
    | succ steps ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      obtain ⟨_,_,hFirst⟩ := ih
      obtain ⟨_,_,hLast⟩ := cycle_edge_travel hSimple hLength ((turn^steps) i)
      exact ⟨_,hFirst.append hLast⟩
  have hCycle : Equiv.Perm.IsCycle turn := isCycle_finRotate_of_le hLength
  obtain ⟨steps,hReach⟩ := hCycle.exists_pow_eq (hMoves i) (hMoves j)
  have hBetween := hTravel steps
  rw [hReach] at hBetween
  obtain ⟨_,hFirst⟩ := travel_of_segment hIn
  obtain ⟨_,_,hMid⟩ := hBetween
  obtain ⟨_,hLast⟩ := travel_of_segment hOut
  obtain ⟨_,hPre⟩ := hFirst.append hMid
  exact ⟨_,hPre.append hLast⟩

/-- On a cycle, local convexity of the closed wound region implies global
convexity because every point first reaches the trace and can then travel
along it. -/
theorem convex_filled_of_locally_convex_cycle {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 2 ≤ cycle.length) (K : Trace n)
    (hK : K = ParentJournal.Trace.ofCycle cycle hSimple hLength)
    (hX : Function.Injective fun u => (P.pt u).1)
    (hLocal : ∀ w ∈ K.filled P, ∃ r > (0 : ℝ), Convex ℝ (Metric.ball w r ∩ K.filled P)) :
    Convex ℝ (K.filled P) := by
  have hN : 0 < cycle.length := Nat.zero_lt_of_lt (show 1 < cycle.length from hLength)
  let i : Fin cycle.length := ⟨0,hN⟩
  let e := (cycle[i.val],cycle[(finRotate _ i).val])
  have he : e ∈ K.edges := hK.symm ▸ (ParentJournal.Trace.mem_ofCycle_edges hSimple hLength).mpr ⟨i,rfl⟩
  have hNonempty : (K.support P).Nonempty := ⟨P.pt e.1,e,he,left_mem_segment ℝ _ _⟩
  apply convex_iff_segment_subset.mpr
  intro a ha b hb
  obtain ⟨u,hu,hA⟩ := K.filled_sees_support hX hNonempty ha
  obtain ⟨v,hv,hB⟩ := K.filled_sees_support hX hNonempty hb
  have hOut : Sees (K.filled P) v b := by rw [Sees,segment_symm]; exact hB
  obtain ⟨_,hFirst⟩ := travel_of_segment hA
  obtain ⟨_,_,hBetween⟩ := travel_along_cycle_trace hSimple hLength K hK hu hv
  obtain ⟨_,hLast⟩ := travel_of_segment hOut
  obtain ⟨_,hBefore⟩ := hFirst.append hBetween
  obtain ⟨_,hRoute⟩ := hBefore.append hLast
  exact segment_of_local_convexity_and_travel (K.filled_compact hX) hRoute hLocal

/-- A simple directed cycle with only positive turns and a nonzero
left winding bounds a convex region when its right winding is zero. -/
theorem convex_filled_of_positive_turn_cycle {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 2 ≤ cycle.length) (K : Trace n)
    (hK : K = ParentJournal.Trace.ofCycle cycle hSimple hLength)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hTurns : ∀ a v b, (a,v) ∈ K.edges → (v,b) ∈ K.edges →
      0 < orient (P.pt a) (P.pt v) (P.pt b))
    (hIsolated : ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {value : ℤ} (hLeft : ∀ e ∈ K.edges, K.LeftEdgeWinding P e value) (hNonzero : value ≠ 0)
    (hRight : ∀ e ∈ K.reversed.edges, K.reversed.LeftEdgeWinding P e 0) :
    Convex ℝ (K.filled P) :=
  convex_filled_of_locally_convex_cycle hSimple hLength K hK hX
    (K.filled_locally_convex_of_positive_turns hGP hX hTurns hIsolated hLeft hNonzero hRight)

end

end ConvexLean.PolygonVisibility.PolygonWinding
