import ConvexLean.PolygonFunnelMovingBoundary
import ConvexLean.PolygonFunnelVertexMotion

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : Nat} {P : Input n} {R : Set Point}

private theorem same_class_distinct_are_interior {e : Fin n × Fin n} (hE : e.1 ≠ e.2) {u v : Fin n}
    (hNe : u ≠ v) (hClass : sideEndpointClass e u = sideEndpointClass e v) :
    (u ≠ e.1 ∧ u ≠ e.2) ∧ (v ≠ e.1 ∧ v ≠ e.2) := by
  have hu₁ : u ≠ e.1 := by
    intro hu
    subst u
    have hv₁ : v ≠ e.1 := hNe.symm
    by_cases hv₂ : v = e.2 <;> simp [sideEndpointClass,hE,hv₁,hv₂] at hClass
  have hu₂ : u ≠ e.2 := by
    intro hu
    subst u
    have hv₂ : v ≠ e.2 := hNe.symm
    by_cases hv₁ : v = e.1 <;> simp [sideEndpointClass,hE,hv₁,hv₂] at hClass
  have hv₁ : v ≠ e.1 := by
    intro hv
    simp [sideEndpointClass,hv,hE,hu₁,hu₂] at hClass
  have hv₂ : v ≠ e.2 := by
    intro hv
    simp [sideEndpointClass,hv,hu₁,hu₂] at hClass
  exact ⟨⟨hu₁,hu₂⟩,⟨hv₁,hv₂⟩⟩

private theorem prepared_key_stays_ordered (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun x => (P.pt x).1) {e : Fin n × Fin n} (hE : e.1 ≠ e.2) {u v : Fin n}
    (hu : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u)) (hv : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt v))
    (h : visibleFanDirectionKey P e (P.pt e.1) u < visibleFanDirectionKey P e (P.pt e.1) v) :
    ∀ᶠ y in 𝓝 (P.pt e.1), y ∈ segment ℝ (P.pt e.1) (P.pt e.2) →
      visibleFanDirectionKey P e y u < visibleFanDirectionKey P e y v := by
  have hNe : u ≠ v := by
    intro he
    subst v
    exact (lt_irrefl _) h
  have hLex := h
  simp only [visibleFanDirectionKey,Prod.Lex.toLex_lt_toLex] at hLex
  rcases hLex with hClass | ⟨hClass,_⟩
  · exact Filter.Eventually.of_forall (fun y _ => by
      simp only [visibleFanDirectionKey,Prod.Lex.toLex_lt_toLex]
      exact Or.inl hClass)
  · obtain ⟨hU,hV⟩ := same_class_distinct_are_interior hE hNe hClass
    have hUPos := lt_of_le_of_ne hu (hGP _ _ _ hE hU.1.symm hU.2.symm).symm
    have hVPos := lt_of_le_of_ne hv (hGP _ _ _ hE hV.1.symm hV.2.symm).symm
    have hDX : (P.pt e.2).1 ≠ (P.pt e.1).1 := fun he => hE (hX he).symm
    have hAt : 0 < orient (P.pt e.1) (P.pt u) (P.pt v) :=
      (inner_fan_key_lt_iff hDX (by simp [orient]) hU hV hUPos hVPos).mp h
    have hc : Continuous fun y => orient y (P.pt u) (P.pt v) := by unfold orient; fun_prop
    have hNear : ∀ᶠ y in 𝓝 (P.pt e.1), 0 < orient y (P.pt u) (P.pt v) :=
      (isOpen_lt continuous_const hc).mem_nhds hAt
    filter_upwards [hNear] with y hy hySegment
    exact (inner_fan_key_lt_iff hDX (segment_collinear hySegment) hU hV hUPos hVPos).mpr hy

/-- A common interior point arbitrarily close to the initial endpoint
    realizes all prepared first hops, visible targets and fan comparisons. -/
theorem prepared_moving_side_has_semantic_start (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    (r : Fin n) {state : MovingChildren n} (hState : state.Valid P) {atVertex : List (Fin n)}
    (hDistinct : atVertex.Nodup) (hAtVertex : ∀ v, v ∈ atVertex ↔ Sees R (P.pt v) (P.pt r))
    (hOld : ∀ v ∈ atVertex, state.parent.get v = none ∨ state.parent.get v = some r)
    (hOff : ∀ v ∉ atVertex, state.parent.get v = rootParents trees r v)
    {upper : ℝ} (hUpper : 0 < upper) (hBound : upper ≤ 1) :
    let e := (r,B.next r)
    let prepared := (prepareMovingSide P e state atVertex).out.state
    ∃ start ∈ Set.Ioo (0 : ℝ) upper,
      (∀ v, v ∈ prepared.active.lines ↔ Sees R (P.pt v) (boundarySidePoint P e start)) ∧
      (∀ v ∈ prepared.active.lines, prepared.parents.parent.get v = none) ∧
      (∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧
        (trees v).anchorHop w = prepared.parents.parent.get v) ∧
      prepared.active.lines.Pairwise (fun u v => visibleFanDirectionKey P e (boundarySidePoint P e start) u <
        visibleFanDirectionKey P e (boundarySidePoint P e start) v) := by
  intro e prepared
  have hE : e.1 ≠ e.2 := S.distinctEndpoints _ (B.outgoing r)
  obtain ⟨_,_,hOrdered,hMembers,_,_,hParent,_⟩ := prepareMovingSide_verified hGP hX hE hState hDistinct hOld
  change prepared.active.lines.Pairwise (fun u v => visibleFanDirectionKey P e (P.pt r) u <
    visibleFanDirectionKey P e (P.pt r) v) at hOrdered
  have hParentRow (v : Fin n) : prepared.parents.parent.get v = outgoingVertexParent trees r (B.next r) v := by
    change (prepareMovingSide P e state atVertex).out.state.parents.parent.get v = _
    rw [hParent v]
    by_cases hv : v ∈ atVertex
    · simp [e,outgoingVertexParent,hv,(hAtVertex v).mp hv]
    · have hHidden : ¬ Sees R (P.pt v) (P.pt r) := fun h => hv ((hAtVertex v).mpr h)
      simp [outgoingVertexParent,hv,hHidden,hOff v hv]
  let point := boundarySidePoint P e
  have hPosParent := outgoing_vertex_parents_agree_near trees S hLeft B hCompact hGP hX r
  have hSight := finite_eventually (Finset.univ : Finset (Fin n))
    (fun v y => y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) →
      (Sees R (P.pt v) (P.pt r) ∧ 0 ≤ orient (P.pt r) (P.pt (B.next r)) (P.pt v) ↔ Sees R (P.pt v) y))
    (fun v _ => by
      filter_upwards [active_near_outgoing_side_iff S hLeft B hGP hX r v] with y hy hyOpen
      exact (hy hyOpen).symm)
  have hSortNear := finite_eventually (Finset.univ : Finset (Fin n × Fin n))
    (fun uv y => uv.1 ∈ prepared.active.lines → uv.2 ∈ prepared.active.lines →
      y ∈ segment ℝ (P.pt r) (P.pt (B.next r)) →
      visibleFanDirectionKey P e (P.pt r) uv.1 < visibleFanDirectionKey P e (P.pt r) uv.2 →
      visibleFanDirectionKey P e y uv.1 < visibleFanDirectionKey P e y uv.2)
    (fun uv _ => by
      by_cases hU : uv.1 ∈ prepared.active.lines
      · by_cases hV : uv.2 ∈ prepared.active.lines
        · by_cases hKey : visibleFanDirectionKey P e (P.pt r) uv.1 < visibleFanDirectionKey P e (P.pt r) uv.2
          · have hNear := prepared_key_stays_ordered hGP hX hE ((hMembers _).mp hU).2 ((hMembers _).mp hV).2 hKey
            filter_upwards [hNear] with y hy _ _ hySegment _
            exact hy hySegment
          · exact Filter.Eventually.of_forall (fun _ _ _ _ h => (hKey h).elim)
        · exact Filter.Eventually.of_forall (fun _ _ h => (hV h).elim)
      · exact Filter.Eventually.of_forall (fun _ h => (hU h).elim))
  have hCont : Continuous point := by unfold point boundarySidePoint; fun_prop
  have hZero : point 0 = P.pt r := by simp [point,boundarySidePoint,e]
  have hTendsto : Filter.Tendsto point (𝓝 (0 : ℝ)) (𝓝 (P.pt r)) := by
    have hAt : ContinuousAt point 0 := hCont.continuousAt
    simpa only [hZero] using hAt.tendsto
  have hNear := hTendsto.eventually ((hPosParent.and hSight).and hSortNear)
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff.mp hNear
  let start := min δ upper/2
  have hStart : 0 < start := half_pos (lt_min hδ hUpper)
  have hSmall : start < δ := (half_lt_self (lt_min hδ hUpper)).trans_le (min_le_left _ _)
  have hInside : start < upper := (half_lt_self (lt_min hδ hUpper)).trans_le (min_le_right _ _)
  have hUnit : start < 1 := hInside.trans_le hBound
  have hOpen : point start ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) :=
    ⟨1-start,start,sub_pos.mpr hUnit,hStart,by ring,rfl⟩
  have hClose : start ∈ Metric.ball (0 : ℝ) δ := by simpa [Real.dist_eq,abs_of_pos hStart] using hSmall
  obtain ⟨⟨hNearParent,hNearSight⟩,hNearSort⟩ := hBall hClose
  have hMember (v : Fin n) : v ∈ prepared.active.lines ↔ Sees R (P.pt v) (point start) :=
    (hMembers v).trans ((and_congr (hAtVertex v) Iff.rfl).trans (hNearSight v (Finset.mem_univ _) hOpen))
  refine ⟨start,⟨hStart,hInside⟩,hMember,?_,?_,?_⟩
  · intro v hv
    rw [hParentRow]
    exact ((hNearParent hOpen v).1).mpr ((hMember v).mp hv)
  · intro v
    rw [hParentRow]
    exact (hNearParent hOpen v).2
  · apply hOrdered.imp_of_mem
    intro u v hU hV hKey
    exact hNearSort (u,v) (Finset.mem_univ _) hU hV (openSegment_subset_segment ℝ _ _ hOpen) hKey

end
end ConvexLean.PolygonVisibility.ParentJournal
