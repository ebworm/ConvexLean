import ConvexLean.PolygonFunnelAgendaSlotSemantics

/-! A drained first batch consists of exactly the genuine visibility
events at its time, with their certified two-vertex windows. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

structure RealizedSideWindow (trees : ∀ v : Fin n, RootPaths P R v) (e : Fin n × Fin n) (time : ℝ)
    (event : MovingWindowEvent n) : Prop where
  atTime : event.time = time
  distinct : event.target ≠ event.blocker
  hit : (raySideIntersection (P.pt event.target) (P.pt event.blocker) (P.pt e.1) (P.pt e.2)).out =
    some (time,event.rayParameter)
  targetSeesBlocker : Sees R (P.pt event.target) (P.pt event.blocker)
  blockerSeesEvent : Sees R (P.pt event.blocker) (boundarySidePoint P e time)
  actual : (trees event.target).BoundaryVisibilityEvent (boundarySidePoint P e time)

theorem RealizedSideWindow.disjoint (trees : ∀ v : Fin n, RootPaths P R v)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    {e : Fin n × Fin n} {time : ℝ} {u v : MovingWindowEvent n} (hNe : u ≠ v)
    (hu : RealizedSideWindow trees e time u) (hv : RealizedSideWindow trees e time v) :
    u.target ≠ v.target ∧ u.target ≠ v.blocker ∧ u.blocker ≠ v.target ∧ u.blocker ≠ v.blocker := by
  have hPair : (u.target,u.blocker) ≠ (v.target,v.blocker) := by
    intro hEq
    have hTarget : u.target = v.target := congrArg Prod.fst hEq
    have hBlocker : u.blocker = v.blocker := congrArg Prod.snd hEq
    have hTime : u.time = v.time := hu.atTime.trans hv.atTime.symm
    have hSame := hu.hit
    rw [hTarget,hBlocker,hv.hit] at hSame
    have hParam := congrArg Prod.snd (Option.some.inj hSame.symm)
    cases u
    cases v
    apply hNe
    congr
  have hUX : (P.pt u.blocker).1 ≠ (P.pt u.target).1 := fun he => hu.distinct (hX he).symm
  have hVX : (P.pt v.blocker).1 ≠ (P.pt v.target).1 := fun he => hv.distinct (hX he).symm
  obtain ⟨_,hUp,hURay,_⟩ := (raySideIntersection_exact hUX).mp hu.hit
  obtain ⟨_,hVp,hVRay,_⟩ := (raySideIntersection_exact hVX).mp hv.hit
  exact distinct_outward_hits_share_no_vertex hGP hX hu.distinct hv.distinct hPair hUp hVp (hURay.symm.trans hVRay)

private theorem moved_batch_event_mem_of_slot {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) (fuel : ℕ) {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda)
    (hOutput : sideBatchSlots (takeSideWindowBatch P B e time fuel agenda).out.remaining time = ∅)
    (hCaptured : let batch := (takeSideWindowBatch P B e time fuel agenda).out
      (∀ hit ∈ batch.gains, agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (eventSlot P e hit true)).out = some hit) ∧
      (∀ hit ∈ batch.losses, agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (eventSlot P e hit false)).out = some hit))
    {j : ℕ} (hj : j < 2^(sideAgendaDepth n)) {hit : MovingWindowEvent n}
    (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) (hTime : hit.time = time) :
    let batch := (takeSideWindowBatch P B e time fuel agenda).out
    hit ∈ batch.losses ++ batch.gains := by
  let batch := (takeSideWindowBatch P B e time fuel agenda).out
  have hClears : batch.clears P e j := by
    by_contra hStill
    have hTail := takeSideWindowBatch_read B e time fuel h hj
    change batch.remaining.get _ = (if batch.clears P e j then none else agenda.get _) at hTail
    rw [ite_eq_right hStill,hRead] at hTail
    have hMember := mem_sideBatchSlots.mpr ⟨hj,hit,hTail,hTime⟩
    rw [hOutput] at hMember
    exact Finset.notMem_empty _ hMember
  rcases hClears with ⟨event,he,hIndex⟩ | ⟨event,he,hIndex⟩
  · rw [hIndex] at hRead
    have hEq := Option.some.inj (hRead.symm.trans (hCaptured.1 event he))
    exact hEq.symm ▸ List.mem_append_right _ he
  · rw [hIndex] at hRead
    have hEq := Option.some.inj (hRead.symm.trans (hCaptured.2 event he))
    exact hEq.symm ▸ List.mem_append_left _ he

theorem takeSideWindowBatch_realizes_first_events (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start : ℝ} (hLo : 0 ≤ lo) (hHi : hi ∈ Set.Ioo (0 : ℝ) 1) (hStart : start ∈ Set.Ioo lo hi)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hDistinct : active.Nodup)
    (hActive : ∀ v, v ∈ active ↔ Sees R (P.pt v) (boundarySidePoint P e start))
    (hActiveRoot : ∀ v ∈ active, state.parent.get v = none)
    (hParents : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧ (trees v).anchorHop w = state.parent.get v)
    (hSorted : active.Pairwise (fun u v => visibleFanDirectionKey P e (boundarySidePoint P e start) u <
      visibleFanDirectionKey P e (boundarySidePoint P e start) v))
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e lo active agenda)
    (hNo : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    {best : MovingWindowEvent n} (hMin : agenda.minimum = some best) (hTime : best.time = hi) :
    let batch := (takeSideWindowBatch P B e hi (2*n) agenda).out
    (batch.losses ++ batch.gains).Nodup ∧
    (∀ hit ∈ batch.losses ++ batch.gains, RealizedSideWindow trees e hi hit) ∧
    (∀ v, (trees v).BoundaryVisibilityEvent (boundarySidePoint P e hi) →
      ∃ hit ∈ batch.losses ++ batch.gains, hit.target = v) ∧
    SideAgenda.MatchesOutside P state e hi active batch.remaining (batch.clears P e) := by
  let batch := (takeSideWindowBatch P B e hi (2*n) agenda).out
  have hActiveInfo (v : Fin n) (hv : v ∈ active) : Sees R (P.pt v) (boundarySidePoint P e start) ∧
      state.parent.get v = none := ⟨(hActive v).mp hv,hActiveRoot v hv⟩
  have hLocate (j : ℕ) (hj : j < 2^(sideAgendaDepth n)) (hit : MovingWindowEvent n)
      (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) (hAt : hit.time = hi) :
      j = eventSlot P e hit (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out :=
    side_agenda_locates_first_batch_slot trees S hLeft B hCompact hOutside hGP hX he hLo hHi.2 hStart hState hDistinct
      hActiveInfo hParents hSorted hAgenda hNo hj hRead hAt
  have hEarliest := hAgenda.valid.minimum_is_earliest
  rw [hMin] at hEarliest
  have hLower (j : ℕ) (_ : j < 2^(sideAgendaDepth n)) (hit : MovingWindowEvent n)
      (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) : hi ≤ hit.time :=
    hTime ▸ hEarliest.2 _ _ hRead
  have hSupport (j : ℕ) (hj : j < 2^(sideAgendaDepth n)) (hHigh : 2*n ≤ j) :
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = none := by
    apply hAgenda.unlisted j hj
    intro a _
    exact ⟨by omega,by omega⟩
  have hDrains := takeSideWindowBatch_drains B e hi (2*n) hAgenda.valid (sideBatchSlots_card_le hSupport) hLower hLocate
  obtain ⟨hReadG,hReadL,hNodupG,hNodupL⟩ := takeSideWindowBatch_captured_from_slot B e hi (2*n) hAgenda.valid hLocate
  obtain ⟨_,_,hGain,hLoss,_⟩ := takeSideWindowBatch_verified B e hi (2*n) hAgenda.valid
  refine ⟨?_,?_,?_,takeSideWindowBatch_advances B hGP hX e hLo (hStart.1.trans hStart.2).le hHi.2
    hState hDistinct hAgenda hLower hLocate⟩
  · apply List.nodup_append.mpr
    refine ⟨hNodupL,hNodupG,?_⟩
    intro u hu v hv he
    subst v
    exact Bool.noConfusion ((hLoss u hu).2.symm.trans (hGain u hv).2)
  · intro hit hMem
    have hSlot : ∃ j < 2^(sideAgendaDepth n), agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit ∧
        hit.time = hi := by
      rcases List.mem_append.mp hMem with hl | hg
      · exact ⟨_,eventSlot_lt_capacity P e hit false,hReadL hit hl,(hLoss hit hl).1⟩
      · exact ⟨_,eventSlot_lt_capacity P e hit true,hReadG hit hg,(hGain hit hg).1⟩
    obtain ⟨j,hj,hRead,hAt⟩ := hSlot
    obtain ⟨_,hNe,hHit,hArc,hReach,hActual⟩ := side_agenda_slot_is_actual_until_limit trees S hGP hX he hLo hHi.2.le
      hStart hState hDistinct hActiveInfo hParents hAgenda hNo hj hRead hAt.le
    exact ⟨hAt,hNe,hAt ▸ hHit,hArc,hAt ▸ hReach,hAt ▸ hActual⟩
  · intro v hv
    obtain ⟨j,hj,hit,hRead,hTarget,hAt⟩ := side_agenda_slot_represents_actual_first_event trees S hLeft B
      hCompact hOutside hGP hX he hLo hHi hStart hState hDistinct hActive hActiveRoot hParents hSorted hAgenda hNo hv
    exact ⟨hit,moved_batch_event_mem_of_slot B e hi (2*n) hAgenda.valid hDrains ⟨hReadG,hReadL⟩ hj hRead hAt,hTarget⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
