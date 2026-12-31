import ConvexLean.PolygonFunnelBatchGeometry
import ConvexLean.PolygonFunnelAgendaRepair

/-! A pending loss retains its identified neighboring pair while other
simultaneous losses are applied. Its own edit repairs the drained slot. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

def lossSlotFirst (P : Input n) (e : Fin n × Fin n) (hit : MovingWindowEvent n) : Fin n :=
  if (movingFanComparisonBefore P e hit.time hit.target hit.blocker).out then hit.target else hit.blocker

def lossSlotSecond (P : Input n) (e : Fin n × Fin n) (hit : MovingWindowEvent n) : Fin n :=
  if (movingFanComparisonBefore P e hit.time hit.target hit.blocker).out then hit.blocker else hit.target

def LossSlotNeighbors (P : Input n) (e : Fin n × Fin n) (hit : MovingWindowEvent n) (active : List (Fin n)) : Prop :=
  visibleSuccessor (lossSlotFirst P e hit) active = some (lossSlotSecond P e hit)

theorem lossEventSlot_eq_first (P : Input n) (e : Fin n × Fin n) (hit : MovingWindowEvent n) :
    eventSlot P e hit false = n+(lossSlotFirst P e hit).val := by
  unfold eventSlot lossEventSlot lossSlotFirst
  cases (movingFanComparisonBefore P e hit.time hit.target hit.blocker).out <;> rfl

theorem lossSlotNeighbors_of_read {state : MovingChildren n} (hX : Function.Injective fun u => (P.pt u).1)
    {e : Fin n × Fin n} {lo : ℝ} (hLo : 0 ≤ lo) (hHi : lo < 1) {active : List (Fin n)} (hActive : active.Nodup)
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e lo active agenda) {hit : MovingWindowEvent n}
    (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (eventSlot P e hit false)).out = some hit) :
    LossSlotNeighbors P e hit active := by
  let u := lossSlotFirst P e hit
  have hu : u ∈ active := by
    by_contra hU
    have hNot (a : Fin n) (ha : a ∈ active) : eventSlot P e hit false ≠ a.val ∧ eventSlot P e hit false ≠ n+a.val := by
      rw [lossEventSlot_eq_first]
      refine ⟨by omega,fun he => hU ?_⟩
      have hEqual : u = a := Fin.ext (Nat.add_left_cancel he)
      exact hEqual.symm ▸ ha
    rw [hAgenda.unlisted _ (eventSlot_lt_capacity P e hit false) hNot] at hRead
    cases hRead
  rw [lossEventSlot_eq_first,(hAgenda.listed u hu).2] at hRead
  cases hNext : visibleSuccessor u active with
  | none => simp [hNext,lossSuffixEntry] at hRead
  | some v =>
    have hPair := visibleSuccessor_ne_of_nodup hActive hNext
    rw [hNext] at hRead
    obtain ⟨hRole,_,_⟩ := (lossSuffixEntry_absolute_verified hX hPair e hLo hHi).1 hit hRead
    unfold LossSlotNeighbors
    change visibleSuccessor u active = _
    rw [hNext]
    cases hCompare : (movingFanComparisonBefore P e hit.time hit.target hit.blocker).out
    · have hU : u = hit.blocker := by simp [u,lossSlotFirst,hCompare]
      rcases hRole with ⟨hT,hB⟩ | ⟨hT,hB⟩
      · exact (hPair (hU.trans hB)).elim
      · unfold lossSlotSecond
        rw [hCompare,ite_eq_right (show false ≠ true by decide),hT]
    · have hU : u = hit.target := by simp [u,lossSlotFirst,hCompare]
      rcases hRole with ⟨hT,hB⟩ | ⟨hT,hB⟩
      · unfold lossSlotSecond
        rw [hCompare,ite_eq_left (show true = true from rfl),hB]
      · exact (hPair (hU.trans hT)).elim

theorem LossSlotNeighbors.preserved_by_other_loss {e : Fin n × Fin n} {hit : MovingWindowEvent n}
    {before : List (Fin n)} {other : Fin n} {fan : FanEdit n}
    (hPair : LossSlotNeighbors P e hit before) (hTarget : hit.target ≠ other) (hBlocker : hit.blocker ≠ other)
    (hEdit : fan.Neighborhood other false before) : LossSlotNeighbors P e hit fan.tree.lines := by
  have hFirst : lossSlotFirst P e hit ≠ other := by unfold lossSlotFirst; split <;> assumption
  have hSecond : lossSlotSecond P e hit ≠ other := by unfold lossSlotSecond; split <;> assumption
  exact hEdit.erase_preserves_distinct_neighbor hFirst hSecond hPair

theorem LossSlotNeighbors.affected_by_own_loss {e : Fin n × Fin n} {hit : MovingWindowEvent n}
    {before : List (Fin n)} {fan : FanEdit n} (hPair : LossSlotNeighbors P e hit before) (hNe : hit.target ≠ hit.blocker)
    (hEdit : fan.Neighborhood hit.target false before) : SideWindowAffected hit fan (eventSlot P e hit false) := by
  rw [lossEventSlot_eq_first]
  unfold LossSlotNeighbors at hPair
  unfold lossSlotFirst lossSlotSecond at hPair
  cases hCompare : (movingFanComparisonBefore P e hit.time hit.target hit.blocker).out
  · have hAdjacent : visibleSuccessor hit.blocker before = some hit.target := by simpa [hCompare] using hPair
    have hPrev := (hEdit.erased_previous_successor hNe.symm).mpr hAdjacent
    exact Or.inr (Or.inr (Or.inr ⟨hit.blocker,hPrev,by simp [lossSlotFirst,hCompare]⟩))
  · exact Or.inr (Or.inr (Or.inl (by simp [lossSlotFirst,hCompare])))

end

end ConvexLean.PolygonVisibility.ParentJournal
