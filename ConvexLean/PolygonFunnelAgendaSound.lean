import ConvexLean.PolygonFunnelAgendaCoverage
import ConvexLean.PolygonFunnelKineticPrefix

/-! The least cached ray candidate at or before the next visibility
event is an actual event of the old moving-source state. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem visibleSuccessor_mem {active : List (Fin n)} {u v : Fin n}
    (h : visibleSuccessor u active = some v) : v ∈ active := by
  induction active with
  | nil => cases h
  | cons a tail ih =>
    by_cases he : u = a
    · rw [visibleSuccessor,ite_eq_left he] at h
      exact List.mem_cons_of_mem _ (List.mem_of_head? h)
    · rw [visibleSuccessor,ite_eq_right he] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem visibleSuccessor_ne_self {active : List (Fin n)} (h : active.Nodup) (u : Fin n) :
    visibleSuccessor u active ≠ some u := by
  induction active with
  | nil => simp [visibleSuccessor]
  | cons a tail ih =>
    obtain ⟨hFresh,hTail⟩ := List.nodup_cons.mp h
    by_cases he : u = a
    · subst a
      rw [visibleSuccessor,ite_eq_left rfl]
      exact fun he => hFresh (List.mem_of_head? he)
    · simpa only [visibleSuccessor,ite_eq_right he] using ih hTail

private theorem agenda_minimum_from_live_slot {state : MovingChildren n} {e : Fin n × Fin n} {lo : ℝ}
    {active : List (Fin n)} {agenda : SideAgenda n} (h : SideAgenda.Matches P state e lo active agenda)
    {hit : MovingWindowEvent n} (hMin : agenda.minimum = some hit) :
    (∃ a ∈ active, (gainSuffixEntry P state e lo a).out = some hit) ∨
    (∃ u ∈ active, (lossSuffixEntry P e lo u (visibleSuccessor u active)).out = some hit) := by
  classical
  obtain ⟨j,hJ,hGet⟩ := h.valid.minimum_located_at_index hMin
  by_cases hListed : ∃ a ∈ active, j = a.val ∨ j = n+a.val
  · obtain ⟨a,ha,hIndex | hIndex⟩ := hListed
    · rw [hIndex,(h.listed a ha).1] at hGet
      exact Or.inl ⟨a,ha,hGet⟩
    · rw [hIndex,(h.listed a ha).2] at hGet
      exact Or.inr ⟨a,ha,hGet⟩
  · have hUnlisted (a : Fin n) (ha : a ∈ active) : j ≠ a.val ∧ j ≠ n+a.val :=
      ⟨fun hEq => hListed ⟨a,ha,Or.inl hEq⟩,fun hEq => hListed ⟨a,ha,Or.inr hEq⟩⟩
    rw [h.unlisted j hJ hUnlisted] at hGet
    cases hGet

private theorem lifted_window_time_in_suffix {v a p q : Point} (hX : a.1 ≠ v.1) {lo t s : ℝ}
    (hLo : lo < 1) (hHit : (raySideIntersection v a (sideParameterPoint p q lo) q).out = some (t,s)) :
    lo < lo+(1-lo)*t := by
  obtain ⟨hT,_,_,_⟩ := (raySideIntersection_exact hX).mp hHit
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hLo) hT.1)

theorem side_agenda_minimum_is_actual_until_limit (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo limit start : ℝ} (hLo : 0 ≤ lo) (hUpper : limit ≤ 1) (hStart : start ∈ Set.Ioo lo limit)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hDistinct : active.Nodup)
    (hActive : ∀ v ∈ active, Sees R (P.pt v) (boundarySidePoint P e start) ∧ state.parent.get v = none)
    (hParents : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧
      (trees v).anchorHop w = state.parent.get v)
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e lo active agenda)
    (hNo : ∀ v r, r ∈ Set.Ioo lo limit → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    {hit : MovingWindowEvent n} (hMin : agenda.minimum = some hit) (hTime : hit.time ≤ limit) :
    lo < hit.time ∧ (trees hit.target).BoundaryVisibilityEvent (boundarySidePoint P e hit.time) := by
  let p := boundarySidePoint P e lo
  let q := P.pt e.2
  have hLoOne : lo < 1 := (hStart.1.trans hStart.2).trans_le hUpper
  have nearby_visible (w : Fin n) (hw : w ∈ active) {r : ℝ} (hr : r ∈ Set.Icc lo limit) :
      Sees R (P.pt w) (boundarySidePoint P e r) :=
    (trees w).visible_along_event_free_prefix S hGP he hLo hUpper hStart (hActive w hw).1 (hNo w) r hr
  have sample (t : ℝ) (htLo : lo < t) (htHi : t ≤ limit) :
      ∃ u ∈ Set.Ioo lo t, u ∈ Set.Icc lo limit := by
    let u := (lo+t)/2
    refine ⟨u,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp [u] <;> linarith
  rcases agenda_minimum_from_live_slot hAgenda hMin with ⟨a,ha,hEntry⟩ | ⟨u,hu,hEntry⟩
  · have hNoSelf : a ∉ (state.children.get a).lines := fun h => hState.noSelf a ((hState.membership a a).mp h)
    have hLookup : (gainAgendaEntry P a p q (state.children.get a)).out.map (liftWindowTime lo) = some hit := by
      simpa only [gainSuffixEntry,ite_eq_left (hActive a ha).2] using hEntry
    obtain ⟨raw,hRaw,hSame⟩ := Option.map_eq_some_iff.mp hLookup
    obtain ⟨hChild,hBlocker,hRay⟩ :=
      (gainAgendaEntry_verified (hState.balanced a) (hState.ordered a) hX hNoSelf).1 raw hRaw
    have hDX : (P.pt a).1 ≠ (P.pt raw.target).1 := fun he => hNoSelf ((hX he).symm ▸ hChild)
    cases hSame
    let time := lo+(1-lo)*raw.time
    have hEarlier := lifted_window_time_in_suffix hDX hLoOne hRay
    have hWhole := side_ray_hit_extend_suffix hDX hLo hLoOne hRay
    obtain ⟨r,hr,hr'⟩ := sample time hEarlier hTime
    have hParent := (hState.membership a raw.target).mp hChild
    obtain ⟨w,_,hHop⟩ := hParents raw.target
    have hArc := (trees raw.target).visible_of_first_hop (hHop.trans hParent)
    exact ⟨hEarlier,gain_candidate_is_event_at_prefix_end (trees raw.target) (trees a) S hGP he hDX hLo
      (hTime.trans hUpper) hr hArc (nearby_visible a ha hr') (fun z hz => hNo a z ⟨hz.1,hz.2.trans_le hTime⟩) hWhole⟩
  · cases hNext : visibleSuccessor u active with
    | none => simp [lossSuffixEntry,hNext] at hEntry
    | some w =>
      have hw := visibleSuccessor_mem hNext
      have hU : u ≠ w := fun he => visibleSuccessor_ne_self hDistinct u (he.symm ▸ hNext)
      have hLookup : (lossAgendaEntry P u w p q).out.map (liftWindowTime lo) = some hit := by
        simpa only [hNext,lossSuffixEntry] using hEntry
      obtain ⟨raw,hRaw,hSame⟩ := Option.map_eq_some_iff.mp hLookup
      obtain ⟨hRole,hRay⟩ := (lossAgendaEntry_verified hX hU p q).1 raw hRaw
      have hDX : (P.pt raw.blocker).1 ≠ (P.pt raw.target).1 := by
        rcases hRole with ⟨ht,hb⟩ | ⟨ht,hb⟩
        · rw [ht,hb]; exact fun he => hU (hX he).symm
        · rw [ht,hb]; exact fun he => hU (hX he)
      have hLive : raw.target ∈ active := by
        rcases hRole with ⟨ht,_⟩ | ⟨ht,_⟩
        · exact ht.symm ▸ hu
        · exact ht.symm ▸ hw
      cases hSame
      let time := lo+(1-lo)*raw.time
      have hEarlier := lifted_window_time_in_suffix hDX hLoOne hRay
      have hWhole := side_ray_hit_extend_suffix hDX hLo hLoOne hRay
      obtain ⟨r,hr,hr'⟩ := sample time hEarlier hTime
      exact ⟨hEarlier,loss_candidate_is_event_at_prefix_end (trees raw.target) S hGP he hDX hLo (hTime.trans hUpper) hr
        (nearby_visible raw.target hLive hr') (fun z hz => hNo raw.target z ⟨hz.1,hz.2.trans_le hTime⟩) hWhole⟩

theorem side_agenda_selects_first_actual_event (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start : ℝ} (hLo : 0 ≤ lo) (hHi : hi ∈ Set.Ioo (0 : ℝ) 1) (hStart : start ∈ Set.Ioo lo hi)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hDistinct : active.Nodup)
    (hActive : ∀ v, v ∈ active ↔ Sees R (P.pt v) (boundarySidePoint P e start))
    (hActiveRoot : ∀ v ∈ active, state.parent.get v = none)
    (hParents : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧
      (trees v).anchorHop w = state.parent.get v)
    (hSorted : active.Pairwise (fun u v => visibleFanDirectionKey P e (boundarySidePoint P e start) u <
      visibleFanDirectionKey P e (boundarySidePoint P e start) v))
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e lo active agenda)
    (hNo : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    {v : Fin n} (hEvent : (trees v).BoundaryVisibilityEvent (boundarySidePoint P e hi)) :
    ∃ result, agenda.minimum = some result ∧ result.time = hi ∧
      (trees result.target).BoundaryVisibilityEvent (boundarySidePoint P e hi) := by
  have hCovered := first_side_event_has_gain_or_adjacent_loss_candidate trees S hLeft B hCompact hOutside hGP hX he
    hLo hHi hStart active state.parent.get hActive hParents hSorted hNo hEvent
  obtain ⟨hit,hMin,hTime⟩ := side_agenda_minimum_at_most_first_event hState hX (hStart.1.trans hStart.2) hHi.2
    hDistinct hAgenda hActiveRoot hCovered
  obtain ⟨hLater,hActual⟩ := side_agenda_minimum_is_actual_until_limit trees S hGP hX he hLo hHi.2.le hStart hState
    hDistinct (fun v hv => ⟨(hActive v).mp hv,hActiveRoot v hv⟩) hParents hAgenda hNo hMin hTime
  have hEq : hit.time = hi := le_antisymm hTime (le_of_not_gt fun he => hNo hit.target hit.time ⟨hLater,he⟩ hActual)
  exact ⟨hit,hMin,hEq,hEq ▸ hActual⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
