import ConvexLean.PolygonFunnelBatchDrain
import ConvexLean.PolygonFunnelAgendaPersistence
import ConvexLean.PolygonFunnelFanNeighborsEdit

/-! As the source advances to a batch, only its removed slots need
repair. The remaining slots already have the semantics of the new time. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

structure SideAgenda.MatchesOutside (P : Input n) (state : MovingChildren n) (e : Fin n × Fin n) (lo : ℝ)
    (active : List (Fin n)) (agenda : SideAgenda n) (missing : ℕ → Prop) : Prop where
  valid : WindowAgenda.Valid MovingWindowEvent.time agenda
  gain : ∀ a ∈ active, ¬ missing a.val →
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) a.val).out = (gainSuffixEntry P state e lo a).out
  loss : ∀ a ∈ active, ¬ missing (n+a.val) →
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (n+a.val)).out =
      (lossSuffixEntry P e lo a (visibleSuccessor a active)).out
  unlisted : ∀ j < 2^(sideAgendaDepth n), ¬ missing j → (∀ a ∈ active, j ≠ a.val ∧ j ≠ n+a.val) →
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = none

theorem SideAgenda.MatchesOutside.matches {state : MovingChildren n} {e : Fin n × Fin n} {lo : ℝ}
    {active : List (Fin n)} {agenda : SideAgenda n} {missing : ℕ → Prop}
    (h : SideAgenda.MatchesOutside P state e lo active agenda missing) (hNo : ∀ j, ¬ missing j) :
    SideAgenda.Matches P state e lo active agenda :=
  ⟨h.valid,fun a ha => ⟨h.gain a ha (hNo _),h.loss a ha (hNo _)⟩,fun j hj => h.unlisted j hj (hNo _)⟩

theorem visibleSuccessor_ne_of_nodup {active : List (Fin n)} (h : active.Nodup) {u v : Fin n}
    (hNext : visibleSuccessor u active = some v) : u ≠ v := by
  intro he
  subst v
  induction active with
  | nil => cases hNext
  | cons a tail ih =>
    obtain ⟨hFresh,hTail⟩ := List.nodup_cons.mp h
    by_cases hEq : u = a
    · subst a
      rw [visibleSuccessor,ite_eq_left rfl] at hNext
      exact hFresh (List.mem_of_head? hNext)
    · rw [visibleSuccessor,ite_eq_right hEq] at hNext
      exact ih hTail hNext

theorem takeSideWindowBatch_advances_away_from_cleared {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n)
    {oldTime time : ℝ} (hLo : 0 ≤ oldTime) (hOrder : oldTime ≤ time) (hHi : time < 1)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hActive : active.Nodup)
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e oldTime active agenda) (fuel : ℕ)
    (hFuture : ∀ j < 2^(sideAgendaDepth n), ¬ (takeSideWindowBatch P B e time fuel agenda).out.clears P e j →
      ∀ hit, agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit → time < hit.time) :
    let batch := (takeSideWindowBatch P B e time fuel agenda).out
    SideAgenda.MatchesOutside P state e time active batch.remaining (batch.clears P e) := by
  let batch := (takeSideWindowBatch P B e time fuel agenda).out
  obtain ⟨hValid,_,_,_,_⟩ := takeSideWindowBatch_verified B e time fuel hAgenda.valid
  refine ⟨hValid,?_,?_,?_⟩
  · intro a ha hKept
    have hRead := takeSideWindowBatch_read B e time fuel hAgenda.valid (gain_slot_has_capacity a)
    change batch.remaining.get _ = (if batch.clears P e a.val then none else agenda.get _) at hRead
    rw [if_neg hKept,(hAgenda.listed a ha).1] at hRead
    rw [hRead]
    by_cases hParent : state.parent.get a = none
    · by_cases hTurn : 0 < orient (P.pt a) (P.pt e.1) (P.pt e.2)
      · symm
        apply future_gain_entry_persists hState hX hGP e a hParent hLo hOrder hHi hTurn
        intro hit hHit
        exact hFuture a.val (gain_slot_has_capacity a) hKept hit ((hAgenda.listed a ha).1.trans hHit)
      · rw [gainSuffixEntry_empty_outside_half P state e (hOrder.trans_lt hHi) a (le_of_not_gt hTurn),
          gainSuffixEntry_empty_outside_half P state e hHi a (le_of_not_gt hTurn)]
    · simp [gainSuffixEntry,hParent]
  · intro a ha hKept
    have hRead := takeSideWindowBatch_read B e time fuel hAgenda.valid (loss_slot_has_capacity a)
    change batch.remaining.get _ = (if batch.clears P e (n+a.val) then none else agenda.get _) at hRead
    rw [if_neg hKept,(hAgenda.listed a ha).2] at hRead
    rw [hRead]
    cases hNext : visibleSuccessor a active with
    | none => rfl
    | some v =>
      symm
      apply future_loss_entry_persists hX (visibleSuccessor_ne_of_nodup hActive hNext) e hLo hOrder hHi
      intro hit hHit
      apply hFuture (n+a.val) (loss_slot_has_capacity a) hKept hit
      rw [(hAgenda.listed a ha).2,hNext]
      exact hHit
  · intro j hj hKept hUnlisted
    have hRead := takeSideWindowBatch_read B e time fuel hAgenda.valid hj
    change batch.remaining.get _ = (if batch.clears P e j then none else agenda.get _) at hRead
    rw [if_neg hKept,hAgenda.unlisted j hj hUnlisted] at hRead
    exact hRead

theorem takeSideWindowBatch_advances {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n)
    {oldTime time : ℝ} (hLo : 0 ≤ oldTime) (hOrder : oldTime ≤ time) (hHi : time < 1)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hActive : active.Nodup)
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e oldTime active agenda)
    (hLower : ∀ j < 2^(sideAgendaDepth n), ∀ hit,
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit → time ≤ hit.time)
    (hLocate : ∀ j < 2^(sideAgendaDepth n), ∀ hit,
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit → hit.time = time →
      j = eventSlot P e hit (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out) :
    let batch := (takeSideWindowBatch P B e time (2*n) agenda).out
    SideAgenda.MatchesOutside P state e time active batch.remaining (batch.clears P e) := by
  have hSupport (j : ℕ) (hj : j < 2^(sideAgendaDepth n)) (hHigh : 2*n ≤ j) :
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = none := by
    apply hAgenda.unlisted j hj
    intro a _
    exact ⟨by omega,by omega⟩
  have hDrains := takeSideWindowBatch_drains B e time (2*n) hAgenda.valid
    (sideBatchSlots_card_le hSupport) hLower hLocate
  apply takeSideWindowBatch_advances_away_from_cleared B hGP hX e hLo hOrder hHi hState hActive hAgenda
  intro j hj hKept hit hRead
  refine lt_of_le_of_ne (hLower j hj hit hRead) fun he => ?_
  have hTail := takeSideWindowBatch_read B e time (2*n) hAgenda.valid hj
  dsimp only at hTail
  rw [if_neg hKept,hRead] at hTail
  have hMember := mem_sideBatchSlots.mpr ⟨hj,hit,hTail,he.symm⟩
  rw [hDrains] at hMember
  exact Finset.notMem_empty _ hMember

end

end ConvexLean.PolygonVisibility.ParentJournal
