import ConvexLean.PolygonFunnelSideStep

/-! Gather simultaneous windows before editing the fan. Applying losses
first leaves the surviving fan in order for the subsequent gains. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure SideWindowBatch (n : ℕ) where
  gains : List (MovingWindowEvent n)
  losses : List (MovingWindowEvent n)
  remaining : SideAgenda n

def lossEventSlot (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) : ℕ :=
  n+(if (movingFanComparisonBefore P e event.time event.target event.blocker).out
    then event.target.val else event.blocker.val)

def eventSlot (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) (gain : Bool) : ℕ :=
  if gain then event.blocker.val else lossEventSlot P e event

theorem eventSlot_lt_capacity (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) (gain : Bool) :
    eventSlot P e event gain < 2^(sideAgendaDepth n) := by
  cases gain
  · simp only [eventSlot,Bool.false_eq_true,ite_false,lossEventSlot]
    split_ifs <;> exact loss_slot_has_capacity _
  · exact gain_slot_has_capacity _

/-- Read all entries at the given minimum time without changing any
parents or active rays. -/
def takeSideWindowBatch (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) : ℕ → SideAgenda n → Counted (SideWindowBatch n)
  | 0, agenda => ⟨⟨[],[],agenda⟩,16⟩
  | fuel+1, agenda =>
    match agenda.minimum with
    | none => ⟨⟨[],[],agenda⟩,16⟩
    | some event =>
      if event.time = time then
        let gain := windowVisibilityAfter B event.target event.blocker (P.pt e.2)
        let slot := eventSlot P e event gain.out
        let removed := WindowAgenda.putIndex MovingWindowEvent.time agenda slot none
        let tail := takeSideWindowBatch P B e time fuel removed.out
        let batch := if gain.out then
          ⟨event :: tail.out.gains,tail.out.losses,tail.out.remaining⟩
          else ⟨tail.out.gains,event :: tail.out.losses,tail.out.remaining⟩
        ⟨batch,gain.steps+64+removed.steps+tail.steps+24⟩
      else ⟨⟨[],[],agenda⟩,16⟩

theorem takeSideWindowBatch_verified {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) (fuel : ℕ) {agenda : SideAgenda n} (h : WindowAgenda.Valid MovingWindowEvent.time agenda) :
    let result := takeSideWindowBatch P B e time fuel agenda
    WindowAgenda.Valid MovingWindowEvent.time result.out.remaining ∧
    WindowAgenda.Earliest MovingWindowEvent.time result.out.remaining result.out.remaining.minimum ∧
    (∀ event ∈ result.out.gains, event.time = time ∧ (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out = true) ∧
    (∀ event ∈ result.out.losses, event.time = time ∧ (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out = false) ∧
    result.steps ≤ (40*n.log2+260)*(result.out.gains.length+result.out.losses.length)+16 := by
  induction fuel generalizing agenda with
  | zero => simp [takeSideWindowBatch,h,h.minimum_is_earliest]
  | succ fuel ih =>
    cases hFirst : agenda.minimum with
    | none =>
      have hMin := h.minimum_is_earliest
      rw [hFirst] at hMin
      simp [takeSideWindowBatch,hFirst,h,hMin]
    | some event =>
      by_cases hTime : event.time = time
      · let gain := windowVisibilityAfter B event.target event.blocker (P.pt e.2)
        let slot := eventSlot P e event gain.out
        let removed := WindowAgenda.putIndex MovingWindowEvent.time agenda slot none
        let tail := takeSideWindowBatch P B e time fuel removed.out
        obtain ⟨hRemoved,_,_,hRemovedSteps⟩ := WindowAgenda.putIndex_verified h (eventSlot_lt_capacity P e event gain.out) none
        obtain ⟨hTail,hEarliest,hGains,hLosses,hTailSteps⟩ := ih hRemoved
        have hGainSteps : gain.steps = 64 := rfl
        change removed.steps = 40*(sideAgendaDepth n)+28 at hRemovedSteps
        unfold sideAgendaDepth at hRemovedSteps
        change tail.steps ≤ (40*n.log2+260)*(tail.out.gains.length+tail.out.losses.length)+16 at hTailSteps
        cases hGain : (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
        · have hRemovedEq : removed = WindowAgenda.putIndex MovingWindowEvent.time agenda (eventSlot P e event false) none := by
            unfold removed slot gain
            rw [hGain]
          have hTailEq : tail = takeSideWindowBatch P B e time fuel
              (WindowAgenda.putIndex MovingWindowEvent.time agenda (eventSlot P e event false) none).out := by
            unfold tail
            rw [hRemovedEq]
          simp only [takeSideWindowBatch,hFirst,ite_eq_left hTime,hGain,Bool.false_eq_true,ite_false,← hTailEq,← hRemovedEq]
          refine ⟨hTail,hEarliest,hGains,?_,?_⟩
          · intro hit hh
            rcases List.mem_cons.mp hh with he | he
            · subst hit
              exact ⟨hTime,hGain⟩
            · exact hLosses hit he
          · change gain.steps+64+removed.steps+tail.steps+24 ≤
              (40*n.log2+260)*(tail.out.gains.length+(tail.out.losses.length+1))+16
            rw [← Nat.add_assoc tail.out.gains.length tail.out.losses.length 1,Nat.mul_succ]
            omega
        · have hRemovedEq : removed = WindowAgenda.putIndex MovingWindowEvent.time agenda (eventSlot P e event true) none := by
            unfold removed slot gain
            rw [hGain]
          have hTailEq : tail = takeSideWindowBatch P B e time fuel
              (WindowAgenda.putIndex MovingWindowEvent.time agenda (eventSlot P e event true) none).out := by
            unfold tail
            rw [hRemovedEq]
          simp only [takeSideWindowBatch,hFirst,ite_eq_left hTime,hGain,ite_true,← hTailEq,← hRemovedEq]
          refine ⟨hTail,hEarliest,?_,hLosses,?_⟩
          · intro hit hh
            rcases List.mem_cons.mp hh with he | he
            · subst hit
              exact ⟨hTime,hGain⟩
            · exact hGains hit he
          · change gain.steps+64+removed.steps+tail.steps+24 ≤
              (40*n.log2+260)*((tail.out.gains.length+1)+tail.out.losses.length)+16
            rw [Nat.add_right_comm tail.out.gains.length 1 tail.out.losses.length,Nat.mul_succ]
            omega
      · have hMin := h.minimum_is_earliest
        rw [hFirst] at hMin
        simp [takeSideWindowBatch,hFirst,hTime,h,hMin]

def applySideWindowList (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n) :
    List (MovingWindowEvent n) → SideSweepState n → Counted (SideSweepState n)
  | [], state => ⟨state,8⟩
  | event :: events, state =>
    let next := applySideWindowEvent P B e state event
    let rest := applySideWindowList P B e events next.out
    ⟨rest.out,next.steps+rest.steps+8⟩

def applySideWindowBatch (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (batch : SideWindowBatch n) (state : SideSweepState n) : Counted (SideSweepState n) :=
  let losses := applySideWindowList P B e batch.losses {state with agenda := batch.remaining}
  let gains := applySideWindowList P B e batch.gains losses.out
  ⟨gains.out,losses.steps+gains.steps+8⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
