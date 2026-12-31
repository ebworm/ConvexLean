import ConvexLean.PolygonFunnelAgendaSound

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : Nat} {P : Input n} {R : Set Point}

/-- Once the cached minimum attains the next event time, every covered
    target at that time occurs in an actual slot of the same agenda. -/
theorem side_agenda_slot_represents_first_event {state : MovingChildren n} (hState : state.Valid P)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun w => (P.pt w).1)
    {e : Fin n × Fin n} {lo hi : ℝ} (hLo : lo < hi) (hHi : hi < 1)
    {active : List (Fin n)} (hDistinct : active.Nodup) {agenda : SideAgenda n}
    (hAgenda : SideAgenda.Matches P state e lo active agenda) (hActive : ∀ a ∈ active, state.parent.get a = none)
    {minimum : MovingWindowEvent n} (hMin : agenda.minimum = some minimum) (hMinTime : minimum.time = hi)
    {v : Fin n} (hCovered : ∃ a s, v ≠ a ∧
      (raySideIntersection (P.pt v) (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) lo) (P.pt e.2)).out =
        some ((hi-lo)/(1-lo),s) ∧
      ((a ∈ active ∧ state.parent.get v = some a ∧
          0 < orient (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) lo) (P.pt e.2)) ∨
        ((v,a) ∈ MeetingTree.neighbors active ∨ (a,v) ∈ MeetingTree.neighbors active))) :
    ∃ j < 2^(sideAgendaDepth n), ∃ hit,
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit ∧ hit.target = v ∧ hit.time = hi := by
  let p := boundarySidePoint P e lo
  let q := P.pt e.2
  let t := (hi-lo)/(1-lo)
  have hDenom := sub_pos.mpr (hLo.trans hHi)
  have hAbsolute : lo+(1-lo)*t = hi := by
    dsimp only [t]
    rw [mul_comm (1-lo),div_mul_cancel₀ _ hDenom.ne']
    ring
  have hEarliest := hAgenda.valid.minimum_is_earliest
  rw [hMin] at hEarliest
  obtain ⟨a,s,hNe,hHit,hCase⟩ := hCovered
  change (raySideIntersection (P.pt v) (P.pt a) p q).out = some (t,s) at hHit
  rcases hCase with ⟨ha,hParent,hTurn⟩ | hLoss
  · have hNoSelf : a ∉ (state.children.get a).lines := fun he => hState.noSelf a ((hState.membership a a).mp he)
    have hMember := (hState.membership a v).mpr hParent
    obtain ⟨hSound,hComplete,_⟩ := gainAgendaEntry_verified (hState.balanced a) (hState.ordered a) hX hNoSelf
      (p := p) (q := q)
    obtain ⟨hit,hFound,hTime⟩ := hComplete hTurn v hMember t s hHit
    have hRay : (gainSuffixEntry P state e lo a).out = some (liftWindowTime lo hit) := by
      simp only [gainSuffixEntry,hActive a ha]
      change (gainAgendaEntry P a p q (state.children.get a)).out.map _ = _
      rw [hFound]
      rfl
    have hSlot := (hAgenda.listed a ha).1.trans hRay
    have hLower := hEarliest.2 _ _ hSlot
    rw [hMinTime,← hAbsolute] at hLower
    change lo+(1-lo)*t ≤ lo+(1-lo)*hit.time at hLower
    have hExact : hit.time = t := le_antisymm hTime
      ((mul_le_mul_iff_of_pos_left hDenom).mp (le_of_add_le_add_left hLower))
    obtain ⟨hChild,_,hHit'⟩ := hSound hit hFound
    have hNe' : hit.target ≠ a := fun he => hNoSelf (he ▸ hChild)
    have hDX : (P.pt a).1 ≠ (P.pt v).1 := fun he => hNe (hX he).symm
    have hDX' : (P.pt a).1 ≠ (P.pt hit.target).1 := fun he => hNe' (hX he).symm
    obtain ⟨_,_,hPoint,_⟩ := (raySideIntersection_exact hDX).mp hHit
    obtain ⟨_,hParam,hPoint',_⟩ := (raySideIntersection_exact hDX').mp hHit'
    rw [hExact] at hPoint'
    have hTarget := target_unique_on_outward_hits hGP hNe hNe' hParam (hPoint.symm.trans hPoint')
    refine ⟨a.val,gain_slot_has_capacity a,liftWindowTime lo hit,hSlot,hTarget.symm,?_⟩
    change lo+(1-lo)*hit.time = hi
    rw [hExact,hAbsolute]
  · rcases hLoss with hPair | hPair
    · have hv : v ∈ active := by
        obtain ⟨before,after,hSplit⟩ := MeetingTree.neighbors_mem.mp hPair
        rw [hSplit]
        exact List.mem_append_right _ List.mem_cons_self
      have hFound := (lossAgendaEntry_verified hX hNe p q).2.1 t s hHit
      have hRead := (hAgenda.listed v hv).2
      rw [visibleSuccessor_of_neighbors hDistinct hPair] at hRead
      have hRay : (lossSuffixEntry P e lo v (some a)).out = some (liftWindowTime lo (⟨v,a,t,s⟩ : MovingWindowEvent n)) := by
        simp only [lossSuffixEntry]
        change (lossAgendaEntry P v a p q).out.map _ = _
        rw [hFound]
        rfl
      exact ⟨n+v.val,loss_slot_has_capacity v,_,hRead.trans hRay,rfl,hAbsolute⟩
    · have ha : a ∈ active := by
        obtain ⟨before,after,hSplit⟩ := MeetingTree.neighbors_mem.mp hPair
        rw [hSplit]
        exact List.mem_append_right _ List.mem_cons_self
      have hFound := (lossAgendaEntry_verified hX hNe.symm p q).2.2.1 t s hHit
      have hRead := (hAgenda.listed a ha).2
      rw [visibleSuccessor_of_neighbors hDistinct hPair] at hRead
      have hRay : (lossSuffixEntry P e lo a (some v)).out = some (liftWindowTime lo (⟨v,a,t,s⟩ : MovingWindowEvent n)) := by
        simp only [lossSuffixEntry]
        change (lossAgendaEntry P a v p q).out.map _ = _
        rw [hFound]
        rfl
      exact ⟨n+a.val,loss_slot_has_capacity a,_,hRead.trans hRay,rfl,hAbsolute⟩

theorem side_agenda_slot_represents_actual_first_event (trees : ∀ v : Fin n, RootPaths P R v)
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
    ∃ j < 2^(sideAgendaDepth n), ∃ hit,
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit ∧ hit.target = v ∧ hit.time = hi := by
  obtain ⟨_,hMin,hTime,_⟩ := side_agenda_selects_first_actual_event trees S hLeft B hCompact hOutside hGP hX he hLo
    hHi hStart hState hDistinct hActive hActiveRoot hParents hSorted hAgenda hNo hEvent
  have hCovered := first_side_event_has_gain_or_adjacent_loss_candidate trees S hLeft B hCompact hOutside hGP hX he
    hLo hHi hStart active state.parent.get hActive hParents hSorted hNo hEvent
  exact side_agenda_slot_represents_first_event hState hGP hX (hStart.1.trans hStart.2) hHi.2 hDistinct
    hAgenda hActiveRoot hMin hTime hCovered

private theorem slot_content_from_live_vertex {state : MovingChildren n} {e : Fin n × Fin n} {lo : ℝ}
    {active : List (Fin n)} {agenda : SideAgenda n} (h : SideAgenda.Matches P state e lo active agenda)
    {j : Nat} (hj : j < 2^(sideAgendaDepth n)) {hit : MovingWindowEvent n}
    (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) :
    (∃ a ∈ active, (gainSuffixEntry P state e lo a).out = some hit) ∨
    (∃ u ∈ active, (lossSuffixEntry P e lo u (visibleSuccessor u active)).out = some hit) := by
  classical
  by_cases hListed : ∃ a ∈ active, j = a.val ∨ j = n+a.val
  · obtain ⟨a,ha,hIndex | hIndex⟩ := hListed
    · rw [hIndex,(h.listed a ha).1] at hRead
      exact Or.inl ⟨a,ha,hRead⟩
    · rw [hIndex,(h.listed a ha).2] at hRead
      exact Or.inr ⟨a,ha,hRead⟩
  · have hOther (a : Fin n) (ha : a ∈ active) : j ≠ a.val ∧ j ≠ n+a.val :=
      ⟨fun he => hListed ⟨a,ha,Or.inl he⟩,fun he => hListed ⟨a,ha,Or.inr he⟩⟩
    rw [h.unlisted j hj hOther] at hRead
    cases hRead

private theorem successor_live_and_ne {active : List (Fin n)} (hNo : active.Nodup) {a b : Fin n}
    (hSucc : visibleSuccessor a active = some b) : b ∈ active ∧ a ≠ b := by
  induction active with
  | nil => cases hSucc
  | cons v tail ih =>
    obtain ⟨hAbsent,hTail⟩ := List.nodup_cons.mp hNo
    by_cases h : a = v
    · rw [visibleSuccessor,ite_eq_left h] at hSucc
      have hb := List.mem_of_head? hSucc
      exact ⟨List.mem_cons_of_mem _ hb,fun he => hAbsent ((h.symm.trans he).symm ▸ hb)⟩
    · rw [visibleSuccessor,ite_eq_right h] at hSucc
      have hh := ih hTail hSucc
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩

/-- Every bounded matching slot hit in the event-free prefix has a real
    geometric witness, even if it was not selected as the cached minimum. -/
theorem side_agenda_slot_is_actual_until_limit (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo limit start : ℝ} (hLo : 0 ≤ lo) (hUpper : limit ≤ 1) (hStart : start ∈ Set.Ioo lo limit)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hDistinct : active.Nodup)
    (hActive : ∀ v ∈ active, Sees R (P.pt v) (boundarySidePoint P e start) ∧ state.parent.get v = none)
    (hParents : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧
      (trees v).anchorHop w = state.parent.get v)
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e lo active agenda)
    (hNo : ∀ v r, r ∈ Set.Ioo lo limit → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    {j : Nat} (hj : j < 2^(sideAgendaDepth n)) {hit : MovingWindowEvent n}
    (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) (hTime : hit.time ≤ limit) :
    lo < hit.time ∧ hit.target ≠ hit.blocker ∧
      (raySideIntersection (P.pt hit.target) (P.pt hit.blocker) (P.pt e.1) (P.pt e.2)).out =
        some (hit.time,hit.rayParameter) ∧ Sees R (P.pt hit.target) (P.pt hit.blocker) ∧
      Sees R (P.pt hit.blocker) (boundarySidePoint P e hit.time) ∧
      (trees hit.target).BoundaryVisibilityEvent (boundarySidePoint P e hit.time) := by
  let p := boundarySidePoint P e lo
  let q := P.pt e.2
  have hLoOne : lo < 1 := (hStart.1.trans hStart.2).trans_le hUpper
  have visible_at (w : Fin n) (hw : w ∈ active) {r : ℝ} (hr : r ∈ Set.Icc lo limit) :
      Sees R (P.pt w) (boundarySidePoint P e r) :=
    (trees w).visible_along_event_free_prefix S hGP he hLo hUpper hStart (hActive w hw).1 (hNo w) r hr
  have time_after {v a : Fin n} (hDX : (P.pt a).1 ≠ (P.pt v).1) {t s : ℝ}
      (hRaw : (raySideIntersection (P.pt v) (P.pt a) p q).out = some (t,s)) : lo < lo+(1-lo)*t :=
    lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hLoOne) ((raySideIntersection_exact hDX).mp hRaw).1.1)
  rcases slot_content_from_live_vertex hAgenda hj hRead with ⟨a,ha,hEntry⟩ | ⟨u,hu,hEntry⟩
  · have hNoSelf : a ∉ (state.children.get a).lines := fun h => hState.noSelf a ((hState.membership a a).mp h)
    have hLookup : (gainAgendaEntry P a p q (state.children.get a)).out.map (liftWindowTime lo) = some hit := by
      simpa only [gainSuffixEntry,ite_eq_left (hActive a ha).2] using hEntry
    obtain ⟨raw,hRaw,hSame⟩ := Option.map_eq_some_iff.mp hLookup
    obtain ⟨hChild,hBlocker,hRay⟩ :=
      (gainAgendaEntry_verified (hState.balanced a) (hState.ordered a) hX hNoSelf).1 raw hRaw
    have hNe : raw.target ≠ a := fun h => hNoSelf (h ▸ hChild)
    have hDX : (P.pt a).1 ≠ (P.pt raw.target).1 := fun h => hNe (hX h).symm
    cases hSame
    have hLater := time_after hDX hRay
    have hWhole := side_ray_hit_extend_suffix hDX hLo hLoOne hRay
    have hReached := visible_at a ha ⟨hLater.le,hTime⟩
    obtain ⟨w,_,hHop⟩ := hParents raw.target
    have hArc := (trees raw.target).visible_of_first_hop (hHop.trans ((hState.membership a raw.target).mp hChild))
    simp only [liftWindowTime,hBlocker]
    exact ⟨hLater,hNe,hWhole,hArc,hReached,raySideIntersection_is_visibility_event S (trees raw.target)
      he hDX hWhole hArc hReached hGP⟩
  · cases hNext : visibleSuccessor u active with
    | none => simp [lossSuffixEntry,hNext] at hEntry
    | some w =>
      obtain ⟨hw,hNe⟩ := successor_live_and_ne hDistinct hNext
      have hLookup : (lossAgendaEntry P u w p q).out.map (liftWindowTime lo) = some hit := by
        simpa only [hNext,lossSuffixEntry] using hEntry
      obtain ⟨raw,hRaw,hSame⟩ := Option.map_eq_some_iff.mp hLookup
      obtain ⟨hRole,hRay⟩ := (lossAgendaEntry_verified hX hNe p q).1 raw hRaw
      have hLive : raw.target ∈ active := by
        rcases hRole with ⟨ht,_⟩ | ⟨ht,_⟩
        · exact ht.symm ▸ hu
        · exact ht.symm ▸ hw
      have hDifferent : raw.target ≠ raw.blocker := by
        rcases hRole with ⟨ht,hb⟩ | ⟨ht,hb⟩
        · rw [ht,hb]; exact hNe
        · rw [ht,hb]; exact hNe.symm
      have hDX : (P.pt raw.blocker).1 ≠ (P.pt raw.target).1 := fun h => hDifferent (hX h).symm
      cases hSame
      have hLater := time_after hDX hRay
      have hWhole := side_ray_hit_extend_suffix hDX hLo hLoOne hRay
      let x := boundarySidePoint P e (lo+(1-lo)*raw.time)
      have hAt : Sees R (P.pt raw.target) x := visible_at raw.target hLive ⟨hLater.le,hTime⟩
      obtain ⟨_,hS,hPoint,_⟩ := (raySideIntersection_exact hDX).mp hWhole
      have hBetween : P.pt raw.blocker ∈ segment ℝ (P.pt raw.target) x := by
        change P.pt raw.blocker ∈ segment ℝ (P.pt raw.target) (sideParameterPoint (P.pt e.1) q (lo+(1-lo)*raw.time))
        rw [hPoint]
        exact ray_base_between hS.le
      have hArc : Sees R (P.pt raw.target) (P.pt raw.blocker) :=
        ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hBetween).trans hAt
      have hReached : Sees R (P.pt raw.blocker) x :=
        ((convex_segment _ _).segment_subset hBetween (right_mem_segment ℝ _ _)).trans hAt
      exact ⟨hLater,hDifferent,hWhole,hArc,hReached,raySideIntersection_is_visibility_event S (trees raw.target)
        he hDX hWhole hArc hReached hGP⟩

end
end ConvexLean.PolygonVisibility.ParentJournal
