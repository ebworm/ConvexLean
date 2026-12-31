import ConvexLean.PolygonFunnelSideAgendaBuild
import ConvexLean.PolygonFunnelFirstSideEvent

/-! The cached minimum is no later than the first actual event, since
that event is represented by a gain slot or a loss slot. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem side_minimum_bounds_slot {agenda : SideAgenda n}
    (h : WindowAgenda.Valid MovingWindowEvent.time agenda) {j : ℕ} {hit : MovingWindowEvent n}
    (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) :
    ∃ best, agenda.minimum = some best ∧ best.time ≤ hit.time := by
  have hMin := h.minimum_is_earliest
  cases hRoot : agenda.minimum with
  | none =>
    rw [hRoot] at hMin
    have hEmpty := hMin (WindowAgenda.slotAt (sideAgendaDepth n) j).out
    rw [hRead] at hEmpty
    cases hEmpty
  | some best =>
    rw [hRoot] at hMin
    exact ⟨best,rfl,hMin.2 _ _ hRead⟩

private theorem lift_suffix_end_time {lo hi : ℝ} (hLo : lo < hi) (hHi : hi < 1) :
    lo+(1-lo)*((hi-lo)/(1-lo)) = hi := by
  have hDenom := (sub_pos.mpr (hLo.trans hHi)).ne'
  rw [mul_comm (1-lo),div_mul_cancel₀ _ hDenom]
  ring

theorem side_agenda_minimum_at_most_first_event {state : MovingChildren n} (hState : state.Valid P)
    (hX : Function.Injective fun w => (P.pt w).1) {e : Fin n × Fin n} {lo hi : ℝ} (hLo : lo < hi) (hHi : hi < 1)
    {active : List (Fin n)} (hDistinct : active.Nodup) {agenda : SideAgenda n}
    (hAgenda : SideAgenda.Matches P state e lo active agenda) (hActive : ∀ a ∈ active, state.parent.get a = none)
    {v : Fin n} (hCovered : ∃ a s, v ≠ a ∧
      (raySideIntersection (P.pt v) (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) lo) (P.pt e.2)).out =
        some ((hi-lo)/(1-lo),s) ∧
      ((a ∈ active ∧ state.parent.get v = some a ∧
          0 < orient (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) lo) (P.pt e.2)) ∨
        ((v,a) ∈ MeetingTree.neighbors active ∨ (a,v) ∈ MeetingTree.neighbors active))) :
    ∃ result, agenda.minimum = some result ∧ result.time ≤ hi := by
  obtain ⟨a,s,hVA,hHit,hCase⟩ := hCovered
  let p := boundarySidePoint P e lo
  let q := P.pt e.2
  have hAbsolute := lift_suffix_end_time hLo hHi
  rcases hCase with ⟨ha,hParent,hTurn⟩ | hLoss
  · have hNoSelf : a ∉ (state.children.get a).lines := fun h => hState.noSelf a ((hState.membership a a).mp h)
    have hMember := (hState.membership a v).mpr hParent
    obtain ⟨hit,hFound,hTime⟩ := (gainAgendaEntry_verified (hState.balanced a) (hState.ordered a) hX hNoSelf
      (p := p) (q := q)).2.1 hTurn v hMember _ s hHit
    have hGain := (hAgenda.listed a ha).1
    have hRay : (gainSuffixEntry P state e lo a).out = some (liftWindowTime lo hit) := by
      simp only [gainSuffixEntry,hActive a ha]
      change (gainAgendaEntry P a p q (state.children.get a)).out.map _ = _
      rw [hFound]
      rfl
    obtain ⟨best,hBest,hEarlier⟩ := side_minimum_bounds_slot hAgenda.valid (hGain.trans hRay)
    refine ⟨best,hBest,hEarlier.trans ?_⟩
    change lo+(1-lo)*hit.time ≤ hi
    rw [← hAbsolute]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hTime (sub_pos.mpr (hLo.trans hHi)).le)
  · rcases hLoss with hPair | hPair
    · have hv : v ∈ active := by
        obtain ⟨before,after,hSplit⟩ := MeetingTree.neighbors_mem.mp hPair
        rw [hSplit]
        exact List.mem_append_right _ List.mem_cons_self
      have hSucc := visibleSuccessor_of_neighbors hDistinct hPair
      have hFound := (lossAgendaEntry_verified hX hVA p q).2.1 _ _ hHit
      have hRead := (hAgenda.listed v hv).2
      rw [hSucc] at hRead
      have hRay : (lossSuffixEntry P e lo v (some a)).out =
          some (liftWindowTime lo (⟨v,a,(hi-lo)/(1-lo),s⟩ : MovingWindowEvent n)) := by
        simp only [lossSuffixEntry]
        change (lossAgendaEntry P v a p q).out.map _ = _
        rw [hFound]
        rfl
      obtain ⟨best,hBest,hEarlier⟩ := side_minimum_bounds_slot hAgenda.valid (hRead.trans hRay)
      exact ⟨best,hBest,hEarlier.trans (le_of_eq hAbsolute)⟩
    · have ha : a ∈ active := by
        obtain ⟨before,after,hSplit⟩ := MeetingTree.neighbors_mem.mp hPair
        rw [hSplit]
        exact List.mem_append_right _ List.mem_cons_self
      have hSucc := visibleSuccessor_of_neighbors hDistinct hPair
      have hFound := (lossAgendaEntry_verified hX hVA.symm p q).2.2.1 _ _ hHit
      have hRead := (hAgenda.listed a ha).2
      rw [hSucc] at hRead
      have hRay : (lossSuffixEntry P e lo a (some v)).out =
          some (liftWindowTime lo (⟨v,a,(hi-lo)/(1-lo),s⟩ : MovingWindowEvent n)) := by
        simp only [lossSuffixEntry]
        change (lossAgendaEntry P a v p q).out.map _ = _
        rw [hFound]
        rfl
      obtain ⟨best,hBest,hEarlier⟩ := side_minimum_bounds_slot hAgenda.valid (hRead.trans hRay)
      exact ⟨best,hBest,hEarlier.trans (le_of_eq hAbsolute)⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
