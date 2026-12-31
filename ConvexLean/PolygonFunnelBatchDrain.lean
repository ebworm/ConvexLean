import ConvexLean.PolygonFunnelBatchRead
import ConvexLean.PolygonFunnelWindowAgendaIndex

/-! With the exact slot of every tied event identified, batch removal
visits each such slot once and exhausts the batch. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

def sideBatchSlots (agenda : SideAgenda n) (time : ℝ) : Finset ℕ :=
  (Finset.range (2^(sideAgendaDepth n))).filter fun j =>
    ∃ hit, agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit ∧ hit.time = time

theorem mem_sideBatchSlots {agenda : SideAgenda n} {time : ℝ} {j : ℕ} :
    j ∈ sideBatchSlots agenda time ↔ j < 2^(sideAgendaDepth n) ∧
      ∃ hit, agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit ∧ hit.time = time := by
  simp only [sideBatchSlots,Finset.mem_filter,Finset.mem_range]

private theorem clear_sideBatchSlots {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda)
    {i : ℕ} (hi : i < 2^(sideAgendaDepth n)) (time : ℝ) :
    sideBatchSlots (WindowAgenda.putIndex MovingWindowEvent.time agenda i none).out time =
      (sideBatchSlots agenda time).erase i := by
  obtain ⟨_,_,hRead,_⟩ := WindowAgenda.putIndex_verified h hi none
  ext j
  rw [mem_sideBatchSlots,Finset.mem_erase,mem_sideBatchSlots]
  by_cases hj : j < 2^(sideAgendaDepth n)
  · rw [hRead j hj]
    by_cases hEq : j = i <;> simp [hj,hEq]
  · simp [hj]

theorem sideBatchSlots_card_le {agenda : SideAgenda n} {time : ℝ}
    (hSupport : ∀ j < 2^(sideAgendaDepth n), 2*n ≤ j →
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = none) :
    (sideBatchSlots agenda time).card ≤ 2*n := by
  rw [← Finset.card_range (2*n)]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hRange,hit,hHit,_⟩ := mem_sideBatchSlots.mp hj
  apply Finset.mem_range.mpr
  by_contra! hHigh
  rw [hSupport j hRange hHigh] at hHit
  cases hHit

theorem takeSideWindowBatch_drains {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) (fuel : ℕ) {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda)
    (hFuel : (sideBatchSlots agenda time).card ≤ fuel)
    (hLower : ∀ j < 2^(sideAgendaDepth n), ∀ hit,
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit → time ≤ hit.time)
    (hLocate : ∀ j < 2^(sideAgendaDepth n), ∀ hit,
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit → hit.time = time →
      j = eventSlot P e hit (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out) :
    sideBatchSlots (takeSideWindowBatch P B e time fuel agenda).out.remaining time = ∅ := by
  induction fuel generalizing agenda with
  | zero =>
    change sideBatchSlots agenda time = ∅
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hFuel)
  | succ fuel ih =>
    cases hFirst : agenda.minimum with
    | none =>
      have hEmpty := h.minimum_is_earliest
      rw [hFirst] at hEmpty
      simp only [takeSideWindowBatch,hFirst]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨_,hit,hHit,_⟩ := mem_sideBatchSlots.mp hj
      rw [hEmpty _] at hHit
      cases hHit
    | some hit =>
      obtain ⟨i,hi,hGet⟩ := h.minimum_located_at_index hFirst
      by_cases hTime : hit.time = time
      · let gain := (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out
        let slot := eventSlot P e hit gain
        let removed := (WindowAgenda.putIndex MovingWindowEvent.time agenda slot none).out
        have hSlot : i = slot := hLocate i hi hit hGet hTime
        have hCapacity : slot < 2^(sideAgendaDepth n) := hSlot ▸ hi
        have hExists : slot ∈ sideBatchSlots agenda time := hSlot ▸ (mem_sideBatchSlots.mpr ⟨hi,hit,hGet,hTime⟩)
        obtain ⟨hRemoved,_,hRead,_⟩ := WindowAgenda.putIndex_verified h hCapacity none
        have hRest : (sideBatchSlots removed time).card ≤ fuel := by
          unfold removed
          rw [clear_sideBatchSlots h hCapacity time,Finset.card_erase_of_mem hExists]
          omega
        have hUnchanged (j : ℕ) (hj : j < 2^(sideAgendaDepth n)) (event : MovingWindowEvent n)
            (he : removed.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some event) :
            agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some event := by
          change (WindowAgenda.putIndex MovingWindowEvent.time agenda slot none).out.get _ = some event at he
          rw [hRead j hj] at he
          split at he
          · contradiction
          · exact he
        have hTail := ih hRemoved hRest (fun j hj event he => hLower j hj event (hUnchanged j hj event he))
          (fun j hj event he ht => hLocate j hj event (hUnchanged j hj event he) ht)
        cases hGain : (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out <;>
          simpa only [takeSideWindowBatch,hFirst,hTime,ite_true,hGain,Bool.false_eq_true,ite_false,removed,slot,gain] using hTail
      · have hMin := h.minimum_is_earliest
        rw [hFirst] at hMin
        simp only [takeSideWindowBatch,hFirst,if_neg hTime]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨_,event,hEvent,hEq⟩ := mem_sideBatchSlots.mp hj
        have hLe := hMin.2 _ _ hEvent
        rw [hEq] at hLe
        exact hTime (le_antisymm hLe (hLower i hi hit hGet))

theorem takeSideWindowBatch_captured_from_slot {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) (fuel : ℕ) {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda)
    (hLocate : ∀ j < 2^(sideAgendaDepth n), ∀ hit,
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit → hit.time = time →
      j = eventSlot P e hit (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out) :
    let result := (takeSideWindowBatch P B e time fuel agenda).out
    (∀ hit ∈ result.gains, agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (eventSlot P e hit true)).out = some hit) ∧
    (∀ hit ∈ result.losses, agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (eventSlot P e hit false)).out = some hit) ∧
    result.gains.Nodup ∧ result.losses.Nodup := by
  induction fuel generalizing agenda with
  | zero => simp [takeSideWindowBatch]
  | succ fuel ih =>
    cases hFirst : agenda.minimum with
    | none => simp [takeSideWindowBatch,hFirst]
    | some hit =>
      by_cases hTime : hit.time = time
      · let gain := (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out
        let slot := eventSlot P e hit gain
        let removed := (WindowAgenda.putIndex MovingWindowEvent.time agenda slot none).out
        obtain ⟨i,hi,hGet⟩ := h.minimum_located_at_index hFirst
        have hSlot : i = slot := hLocate i hi hit hGet hTime
        rw [hSlot] at hGet
        obtain ⟨hRemoved,_,hRead,_⟩ := WindowAgenda.putIndex_verified h (eventSlot_lt_capacity P e hit gain) none
        have hUnchanged (j : ℕ) (hj : j < 2^(sideAgendaDepth n)) (event : MovingWindowEvent n)
            (he : removed.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some event) :
            agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some event := by
          change (WindowAgenda.putIndex MovingWindowEvent.time agenda slot none).out.get _ = some event at he
          rw [hRead j hj] at he
          split at he
          · contradiction
          · exact he
        obtain ⟨hGains,hLosses,hNodupGains,hNodupLosses⟩ :=
          ih hRemoved (fun j hj event he ht => hLocate j hj event (hUnchanged j hj event he) ht)
        have hCleared : removed.get (WindowAgenda.slotAt (sideAgendaDepth n) slot).out = none := by
          exact (hRead slot (eventSlot_lt_capacity P e hit gain)).trans (ite_eq_left rfl)
        have hGainsOld (event : MovingWindowEvent n)
            (he : event ∈ (takeSideWindowBatch P B e time fuel removed).out.gains) :
            agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (eventSlot P e event true)).out = some event :=
          hUnchanged _ (eventSlot_lt_capacity P e event true) event (hGains event he)
        have hLossesOld (event : MovingWindowEvent n)
            (he : event ∈ (takeSideWindowBatch P B e time fuel removed).out.losses) :
            agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (eventSlot P e event false)).out = some event :=
          hUnchanged _ (eventSlot_lt_capacity P e event false) event (hLosses event he)
        cases hGain : (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out
        · have hRemove : removed = (WindowAgenda.putIndex MovingWindowEvent.time agenda (eventSlot P e hit false) none).out := by
            simp only [removed,slot,gain,hGain]
          simp only [takeSideWindowBatch,hFirst,hTime,ite_true,hGain,Bool.false_eq_true,ite_false,← hRemove]
          refine ⟨hGainsOld,?_,hNodupGains,List.nodup_cons.mpr ⟨?_,hNodupLosses⟩⟩
          · intro event he
            rcases List.mem_cons.mp he with he | he
            · subst event
              simpa only [slot,gain,hGain] using hGet
            · exact hLossesOld event he
          · intro he
            have hFound := hLosses hit he
            rw [show eventSlot P e hit false = slot by simp only [slot,gain,hGain],hCleared] at hFound
            cases hFound
        · have hRemove : removed = (WindowAgenda.putIndex MovingWindowEvent.time agenda (eventSlot P e hit true) none).out := by
            simp only [removed,slot,gain,hGain]
          simp only [takeSideWindowBatch,hFirst,hTime,ite_true,hGain,← hRemove]
          refine ⟨?_,hLossesOld,List.nodup_cons.mpr ⟨?_,hNodupGains⟩,hNodupLosses⟩
          · intro event he
            rcases List.mem_cons.mp he with he | he
            · subst event
              simpa only [slot,gain,hGain] using hGet
            · exact hGainsOld event he
          · intro he
            have hFound := hGains hit he
            rw [show eventSlot P e hit true = slot by simp only [slot,gain,hGain],hCleared] at hFound
            cases hFound
      · simp [takeSideWindowBatch,hFirst,hTime]

end

end ConvexLean.PolygonVisibility.ParentJournal
