import ConvexLean.PolygonFunnelSideBatch

/-! Draining a batch clears exactly its recorded slots and preserves
future entries by index. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

def SideWindowBatch.clears (P : Input n) (e : Fin n × Fin n) (batch : SideWindowBatch n) (j : ℕ) : Prop :=
  (∃ hit ∈ batch.gains, j = eventSlot P e hit true) ∨
    (∃ hit ∈ batch.losses, j = eventSlot P e hit false)

private theorem exists_mem_cons_iff {α : Type*} (p : α → Prop) (x : α) (xs : List α) :
    (∃ y ∈ x::xs, p y) ↔ p x ∨ ∃ y ∈ xs, p y := by
  constructor
  · rintro ⟨y,hy,hp⟩
    rcases List.mem_cons.mp hy with he | hy
    · exact Or.inl (he ▸ hp)
    · exact Or.inr ⟨y,hy,hp⟩
  · rintro (hp | ⟨y,hy,hp⟩)
    · exact ⟨x,List.mem_cons_self,hp⟩
    · exact ⟨y,List.mem_cons_of_mem _ hy,hp⟩

theorem takeSideWindowBatch_read {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) (fuel : ℕ) {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda)
    {j : ℕ} (hj : j < 2^(sideAgendaDepth n)) :
    let result := (takeSideWindowBatch P B e time fuel agenda).out
    result.remaining.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out =
      if result.clears P e j then none else agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out := by
  classical
  induction fuel generalizing agenda with
  | zero => simp [takeSideWindowBatch,SideWindowBatch.clears]
  | succ fuel ih =>
    cases hFirst : agenda.minimum with
    | none => simp [takeSideWindowBatch,SideWindowBatch.clears,hFirst]
    | some hit =>
      by_cases hTime : hit.time = time
      · cases hGain : (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out
        · let removed := WindowAgenda.putIndex MovingWindowEvent.time agenda (eventSlot P e hit false) none
          obtain ⟨hRemoved,_,hRead,_⟩ := WindowAgenda.putIndex_verified h (eventSlot_lt_capacity P e hit false) none
          let tail := (takeSideWindowBatch P B e time fuel removed.out).out
          have hTail := ih hRemoved
          simp only [takeSideWindowBatch,hFirst,ite_eq_left hTime,hGain,Bool.false_eq_true,ite_false]
          rw [hTail,hRead j hj]
          have hClears : (⟨tail.gains,hit::tail.losses,tail.remaining⟩ : SideWindowBatch n).clears P e j ↔
              j = eventSlot P e hit false ∨ tail.clears P e j := by
            simp only [SideWindowBatch.clears,exists_mem_cons_iff]
            exact or_left_comm
          change (if tail.clears P e j then none else
              if j = eventSlot P e hit false then none else agenda.get _) =
            if (⟨tail.gains,hit::tail.losses,tail.remaining⟩ : SideWindowBatch n).clears P e j then none else agenda.get _
          rw [hClears]
          by_cases hIndex : j = eventSlot P e hit false <;> simp [hIndex]
        · let removed := WindowAgenda.putIndex MovingWindowEvent.time agenda (eventSlot P e hit true) none
          obtain ⟨hRemoved,_,hRead,_⟩ := WindowAgenda.putIndex_verified h (eventSlot_lt_capacity P e hit true) none
          let tail := (takeSideWindowBatch P B e time fuel removed.out).out
          have hTail := ih hRemoved
          simp only [takeSideWindowBatch,hFirst,ite_eq_left hTime,hGain,ite_true]
          rw [hTail,hRead j hj]
          have hClears : (⟨hit::tail.gains,tail.losses,tail.remaining⟩ : SideWindowBatch n).clears P e j ↔
              j = eventSlot P e hit true ∨ tail.clears P e j := by
            simp only [SideWindowBatch.clears,exists_mem_cons_iff]
            exact or_assoc
          change (if tail.clears P e j then none else
              if j = eventSlot P e hit true then none else agenda.get _) =
            if (⟨hit::tail.gains,tail.losses,tail.remaining⟩ : SideWindowBatch n).clears P e j then none else agenda.get _
          rw [hClears]
          by_cases hIndex : j = eventSlot P e hit true <;> simp [hIndex]
      · simp [takeSideWindowBatch,SideWindowBatch.clears,hFirst,hTime]

theorem takeSideWindowBatch_remaining_read {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) (fuel : ℕ) {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda)
    {j : ℕ} (hj : j < 2^(sideAgendaDepth n)) {hit : MovingWindowEvent n}
    (hRemain : (takeSideWindowBatch P B e time fuel agenda).out.remaining.get
      (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) :
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit := by
  rw [takeSideWindowBatch_read B e time fuel h hj] at hRemain
  split at hRemain
  · contradiction
  · exact hRemain

end

end ConvexLean.PolygonVisibility.ParentJournal
