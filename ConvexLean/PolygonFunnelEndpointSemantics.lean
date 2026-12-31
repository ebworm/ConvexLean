import ConvexLean.PolygonFunnelPreparedMotion
import ConvexLean.PolygonFunnelKineticPrefix
import ConvexLean.PolygonFunnelKineticIntervals

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : Nat} {P : Input n} {R : Set Point}

private theorem sample_near_side_end (e : Fin n × Fin n) {lo : ℝ} (hLo : lo < 1) {p : Point → Prop}
    (hNear : ∀ᶠ y in 𝓝 (P.pt e.2), p y) : ∃ t ∈ Set.Ioo lo (1 : ℝ), p (boundarySidePoint P e t) := by
  let point := boundarySidePoint P e
  have hContinuous : Continuous point := by unfold point boundarySidePoint; fun_prop
  have hEnd : point 1 = P.pt e.2 := by simp [point,boundarySidePoint]
  have hTendsto : Filter.Tendsto point (𝓝 (1 : ℝ)) (𝓝 (P.pt e.2)) := by
    have hAt : ContinuousAt point 1 := hContinuous.continuousAt
    simpa only [hEnd] using hAt.tendsto
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff.mp (hTendsto.eventually hNear)
  let away := min δ (1-lo)/2
  have hMin : 0 < min δ (1-lo) := lt_min hδ (sub_pos.mpr hLo)
  have hAway : 0 < away := half_pos hMin
  have hSmall : away < min δ (1-lo) := half_lt_self hMin
  have hToEnd := (lt_min_iff.mp hSmall).2
  have hToδ := (lt_min_iff.mp hSmall).1
  refine ⟨1-away,⟨by linarith,sub_lt_self _ hAway⟩,hBall ?_⟩
  simpa [Real.dist_eq,sub_sub_cancel_left,abs_of_pos hAway] using hToδ

/-- The next endpoint's visible targets are precisely the live fan and
    the endpoint's child bucket. Every other target already has its exact
    first hop at the endpoint. -/
theorem moving_side_endpoint_semantics (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo start : ℝ} (hLo : 0 ≤ lo) (hStart : start ∈ Set.Ioo lo 1)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hDistinct : active.Nodup)
    (hVisible : ∀ v, v ∈ active ↔ Sees R (P.pt v) (boundarySidePoint P e start))
    (hLiveRoot : ∀ v ∈ active, state.parent.get v = none)
    (hParents : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧
      (trees v).anchorHop w = state.parent.get v)
    (hNo : ∀ v t, t ∈ Set.Ioo lo (1 : ℝ) → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e t)) :
    let atVertex := (state.children.get e.2).lines ++ active
    atVertex.Nodup ∧ (∀ v, v ∈ atVertex ↔ Sees R (P.pt v) (P.pt e.2)) ∧
      (∀ v ∈ atVertex, state.parent.get v = none ∨ state.parent.get v = some e.2) ∧
      (∀ v ∉ atVertex, state.parent.get v = rootParents trees e.2 v) := by
  intro atVertex
  have hSide : segment ℝ (P.pt e.1) (P.pt e.2) ⊆ R := by
    refine (S.onFrontier e he).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hOn {t : ℝ} (ht : t ∈ Set.Ioo lo (1 : ℝ)) : boundarySidePoint P e t ∈ segment ℝ (P.pt e.1) (P.pt e.2) :=
    ⟨1-t,t,sub_nonneg.mpr ht.2.le,(hLo.trans_lt ht.1).le,by ring,rfl⟩
  have hMove {t : ℝ} (ht : t ∈ Set.Ioo lo (1 : ℝ)) : Sees R (P.pt e.2) (boundarySidePoint P e t) :=
    ((convex_segment _ _).segment_subset (right_mem_segment ℝ _ _) (hOn ht)).trans hSide
  have anchor_at (v : Fin n) {t : ℝ} (ht : t ∈ Set.Ioo lo (1 : ℝ)) :
      ∃ w, (trees v).IsAnchor w (boundarySidePoint P e t) :=
    (trees v).anchor_on_visible_side S hLeft hCompact he (hOn ht)
  have valid_at (v : Fin n) {t : ℝ} (ht : t ∈ Set.Ioo lo (1 : ℝ)) :
      (v ∈ active ↔ Sees R (P.pt v) (boundarySidePoint P e t)) ∧
      ∀ w, (trees v).IsAnchor w (boundarySidePoint P e t) → (trees v).anchorHop w = state.parent.get v := by
    constructor
    · rw [hVisible]
      constructor
      · intro h
        exact (trees v).visible_along_event_free_prefix S hGP he hLo le_rfl hStart h (hNo v) t ⟨ht.1.le,ht.2.le⟩
      · intro h
        exact (trees v).visible_along_event_free_prefix S hGP he hLo le_rfl ht h (hNo v) start ⟨hStart.1.le,hStart.2.le⟩
    · intro b hb
      obtain ⟨a,ha,hA⟩ := hParents v
      exact ((trees v).first_hop_constant_between_visibility_events S hLeft hCompact hOutside hGP hX he
        hLo le_rfl ht hStart (hNo v) hb ha).trans hA
  have at_vertex_iff (v : Fin n) : v ∈ atVertex ↔ Sees R (P.pt v) (P.pt e.2) := by
    obtain ⟨t,ht,hNear⟩ := sample_near_side_end e (hStart.1.trans hStart.2)
      ((trees v).endpoint_visible_iff_live_or_child S hLeft hCompact hGP e.2)
    obtain ⟨a,ha⟩ := anchor_at v ht
    have ⟨hLive,hParent⟩ := valid_at v ht
    have h := hNear (hMove ht) a ha
    rw [hParent a ha,← hLive] at h
    change (v ∈ (state.children.get e.2).lines ++ active) ↔ _
    rw [List.mem_append,hState.membership,or_comm]
    exact h.symm
  have hNoChildren : (state.children.get e.2).lines.Nodup := (hState.ordered e.2).nodup
  refine ⟨?_,at_vertex_iff,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hNoChildren,hDistinct,?_⟩
    intro v hv w hw he'
    subst w
    exact Option.some_ne_none e.2 (((hState.membership e.2 v).mp hv).symm.trans (hLiveRoot v hw))
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact Or.inr ((hState.membership e.2 v).mp h)
    · exact Or.inl (hLiveRoot v h)
  · intro v hv
    have hHidden : ¬ Sees R (P.pt v) (P.pt e.2) := fun h => hv ((at_vertex_iff v).mpr h)
    let F := trees v
    have hVertex := F.vertex_is_anchor S e.2
    have hStable := F.anchorHop_stable_near S hLeft hCompact hVertex
      (fun a ha => F.anchorHop_at_invisible_vertex S hHidden ha)
    obtain ⟨t,ht,hNear⟩ := sample_near_side_end e (hStart.1.trans hStart.2) hStable
    obtain ⟨a,ha⟩ := anchor_at v ht
    exact ((valid_at v ht).2 a ha).symm.trans (hNear (hMove ht) a ha)

end
end ConvexLean.PolygonVisibility.ParentJournal
