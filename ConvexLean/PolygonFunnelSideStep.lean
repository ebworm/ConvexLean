import ConvexLean.PolygonFunnelFanEdit
import ConvexLean.PolygonFunnelSideAgendaBuild

/-! A visibility event changes one parent, one active ray, and only
the gain/loss slots incident to those edits. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open BalancedStatus (Balanced size)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure SideSweepState (n : ℕ) where
  parents : MovingChildren n
  active : Tree n
  agenda : SideAgenda n

def omitLoop (u : Fin n) (next : Option (Fin n)) : Option (Fin n) :=
  if next = some u then none else next

private theorem omitLoop_ne (u : Fin n) (next : Option (Fin n)) (v : Fin n) (h : omitLoop u next = some v) : u ≠ v := by
  intro he
  subst v
  unfold omitLoop at h
  split at h <;> contradiction

def eventFanTest (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) (insert : Bool)
    (u : Fin n) : Bool :=
  if insert then (movingFanComparison P e event.time u event.target).out
  else (movingFanComparisonBefore P e event.time u event.target).out

def editFanForWindow (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) (insert : Bool)
    (active : Tree n) : Counted (FanEdit n) :=
  editVisibleFan P active event.target insert (eventFanTest P e event insert)

private def refreshWindowPredecessor (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n)
    (insert : Bool) (fan : FanEdit n) (agenda : SideAgenda n) : Counted (SideAgenda n) :=
  match fan.previous with
  | none => ⟨agenda,8⟩
  | some previous =>
    refreshLossSlot P e event.time previous (omitLoop previous (if insert then some event.target else fan.next)) agenda

def applySideWindowEvent (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (state : SideSweepState n) (event : MovingWindowEvent n) : Counted (SideSweepState n) :=
  let visible := windowVisibilityAfter B event.target event.blocker (P.pt e.2)
  let edit := applyMovingWindow P B state.parents event.target event.blocker (P.pt e.2)
  let fan := editFanForWindow P e event visible.out state.active
  let gainTarget := refreshGainSlot P edit.out e event.time event.target state.agenda
  let gainBlocker := refreshGainSlot P edit.out e event.time event.blocker gainTarget.out
  let adjacentTarget := refreshLossSlot P e event.time event.target
    (omitLoop event.target (if visible.out then fan.out.next else none)) gainBlocker.out
  let adjacentPrevious := refreshWindowPredecessor P e event visible.out fan.out adjacentTarget.out
  ⟨⟨edit.out,fan.out.tree,adjacentPrevious.out⟩,
    visible.steps+edit.steps+fan.steps+gainTarget.steps+gainBlocker.steps+adjacentTarget.steps+adjacentPrevious.steps+64⟩

private theorem log2_monotone {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero ha).trans_le h).ne').mpr ((Nat.log2_self_le ha).trans h)

theorem applySideWindowEvent_verified {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n)
    {state : SideSweepState n} (event : MovingWindowEvent n)
    (hParents : state.parents.Valid P) (hFan : Balanced P state.active)
    (hAgenda : WindowAgenda.Valid MovingWindowEvent.time state.agenda) (hNe : event.target ≠ event.blocker)
    (key : Fin n → ℕ ×ₗ ℝ) (hSorted : state.active.lines.Pairwise fun u v => key u < key v)
    (hOld : state.parents.parent.get event.target = if (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
      then some event.blocker else none)
    (hCompare : ∀ u ∈ state.active.lines, eventFanTest P e event
      (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out u = true ↔ key u < key event.target)
    (hMembership : if (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
      then event.target ∉ state.active.lines else event.target ∈ state.active.lines) :
    let result := applySideWindowEvent P B e state event
    result.out.parents.Valid P ∧ Balanced P result.out.active ∧ WindowAgenda.Valid MovingWindowEvent.time result.out.agenda ∧
      WindowAgenda.Earliest MovingWindowEvent.time result.out.agenda result.out.agenda.minimum ∧
      result.steps ≤ 2304*n.log2+2700 := by
  let visible := windowVisibilityAfter B event.target event.blocker (P.pt e.2)
  let edit := applyMovingWindow P B state.parents event.target event.blocker (P.pt e.2)
  let fan := editFanForWindow P e event visible.out state.active
  let gainTarget := refreshGainSlot P edit.out e event.time event.target state.agenda
  let gainBlocker := refreshGainSlot P edit.out e event.time event.blocker gainTarget.out
  let adjacentTarget := refreshLossSlot P e event.time event.target
    (omitLoop event.target (if visible.out then fan.out.next else none)) gainBlocker.out
  let adjacentPrevious := refreshWindowPredecessor P e event visible.out fan.out adjacentTarget.out
  obtain ⟨hNewParents,_,hParentSteps⟩ := applyMovingWindow_verified B hGP hX hParents hNe (P.pt e.2) hOld
  obtain ⟨hNewFan,_,_,_,hFanSteps⟩ := editVisibleFan_verified visible.out (eventFanTest P e event visible.out)
    key hFan hSorted hCompare hMembership
  obtain ⟨hGainTarget,_,_,hGainTargetSteps⟩ := refreshGainSlot_verified hNewParents hX e event.time event.target hAgenda
  obtain ⟨hGainBlocker,_,_,hGainBlockerSteps⟩ := refreshGainSlot_verified hNewParents hX e event.time event.blocker hGainTarget
  obtain ⟨hLossTarget,hMinTarget,_,hLossTargetSteps⟩ := refreshLossSlot_verified hX e event.time event.target
    (omitLoop event.target (if visible.out then fan.out.next else none)) (omitLoop_ne _ _) hGainBlocker
  have hPrevious : WindowAgenda.Valid MovingWindowEvent.time adjacentPrevious.out ∧
      WindowAgenda.Earliest MovingWindowEvent.time adjacentPrevious.out adjacentPrevious.out.minimum ∧
      adjacentPrevious.steps ≤ 40*n.log2+244 := by
    cases hPrev : fan.out.previous with
    | none =>
      unfold adjacentPrevious
      simp only [refreshWindowPredecessor,hPrev]
      exact ⟨hLossTarget,hMinTarget,by omega⟩
    | some previous =>
      have verified := refreshLossSlot_verified hX e event.time previous
        (omitLoop previous (if visible.out then some event.target else fan.out.next)) (omitLoop_ne _ _) hLossTarget
      obtain ⟨hValid,hMinimum,_,hSteps⟩ := verified
      unfold adjacentPrevious
      simp only [refreshWindowPredecessor,hPrev]
      exact ⟨hValid,hMinimum,hSteps⟩
  refine ⟨hNewParents,hNewFan,hPrevious.1,hPrevious.2.1,?_⟩
  classical
  have hNodup : state.active.lines.Nodup := List.nodup_iff_pairwise_ne.mpr
    (hSorted.imp (fun h => fun he => lt_irrefl _ (he ▸ h)))
  have hSize := Finset.card_le_univ (s := state.active.lines.toFinset)
  rw [List.toFinset_card_of_nodup hNodup,Fintype.card_fin,← hFan.size_eq] at hSize
  have hLogSize := Nat.mul_le_mul_left 800 (log2_monotone hSize)
  change visible.steps+edit.steps+fan.steps+gainTarget.steps+gainBlocker.steps+adjacentTarget.steps+adjacentPrevious.steps+64 ≤ _
  have hVisSteps : visible.steps = 64 := rfl
  have hPrevSteps := hPrevious.2.2
  change edit.steps ≤ _ at hParentSteps
  change fan.steps ≤ _ at hFanSteps
  change gainTarget.steps ≤ _ at hGainTargetSteps
  change gainBlocker.steps ≤ _ at hGainBlockerSteps
  change adjacentTarget.steps ≤ _ at hLossTargetSteps
  omega

/-- The exact read after a local event. Every slot outside the target,
blocker, and predecessor refreshes retains its old value. -/
def sideWindowPatchedRead (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) (insert : Bool)
    (parents : MovingChildren n) (fan : FanEdit n) (old : SideAgenda n) (j : ℕ) : Option (MovingWindowEvent n) :=
  let gainTarget := if j = event.target.val then (gainSuffixEntry P parents e event.time event.target).out
    else old.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out
  let gainBlocker := if j = event.blocker.val then (gainSuffixEntry P parents e event.time event.blocker).out
    else gainTarget
  let lossTarget := if j = n+event.target.val then
    (lossSuffixEntry P e event.time event.target (omitLoop event.target (if insert then fan.next else none))).out
    else gainBlocker
  match fan.previous with
  | none => lossTarget
  | some previous =>
    if j = n+previous.val then
      (lossSuffixEntry P e event.time previous (omitLoop previous (if insert then some event.target else fan.next))).out
    else lossTarget

theorem applySideWindowEvent_agenda_read {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n)
    {state : SideSweepState n} (event : MovingWindowEvent n) (hParents : state.parents.Valid P)
    (hAgenda : WindowAgenda.Valid MovingWindowEvent.time state.agenda) (hNe : event.target ≠ event.blocker)
    (hOld : state.parents.parent.get event.target = if (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
      then some event.blocker else none) {j : ℕ} (hj : j < 2^(sideAgendaDepth n)) :
    let result := applySideWindowEvent P B e state event
    let insert := (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
    let fan := (editFanForWindow P e event insert state.active).out
    result.out.agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out =
      sideWindowPatchedRead P e event insert result.out.parents fan state.agenda j := by
  let visible := windowVisibilityAfter B event.target event.blocker (P.pt e.2)
  let edit := applyMovingWindow P B state.parents event.target event.blocker (P.pt e.2)
  let fan := editFanForWindow P e event visible.out state.active
  let gainTarget := refreshGainSlot P edit.out e event.time event.target state.agenda
  let gainBlocker := refreshGainSlot P edit.out e event.time event.blocker gainTarget.out
  let adjacentTarget := refreshLossSlot P e event.time event.target
    (omitLoop event.target (if visible.out then fan.out.next else none)) gainBlocker.out
  let adjacentPrevious := refreshWindowPredecessor P e event visible.out fan.out adjacentTarget.out
  obtain ⟨hNewParents,_,_⟩ := applyMovingWindow_verified B hGP hX hParents hNe (P.pt e.2) hOld
  obtain ⟨hGainTarget,_,hGainRead,_⟩ := refreshGainSlot_verified hNewParents hX e event.time event.target hAgenda
  obtain ⟨hGainBlocker,_,hBlockerRead,_⟩ := refreshGainSlot_verified hNewParents hX e event.time event.blocker hGainTarget
  obtain ⟨hLossTarget,_,hLossRead,_⟩ := refreshLossSlot_verified hX e event.time event.target
    (omitLoop event.target (if visible.out then fan.out.next else none)) (omitLoop_ne _ _) hGainBlocker
  change adjacentPrevious.out.get _ = sideWindowPatchedRead P e event visible.out edit.out fan.out state.agenda j
  have hTarget := hGainRead j hj
  have hBlocker := hBlockerRead j hj
  have hLoss := hLossRead j hj
  unfold adjacentPrevious sideWindowPatchedRead refreshWindowPredecessor
  cases hPrev : fan.out.previous with
  | none => rw [hLoss,hBlocker,hTarget]
  | some previous =>
    obtain ⟨_,_,hRead,_⟩ := refreshLossSlot_verified hX e event.time previous
      (omitLoop previous (if visible.out then some event.target else fan.out.next)) (omitLoop_ne _ _) hLossTarget
    rw [hRead j hj,hLoss,hBlocker,hTarget]

end

end ConvexLean.PolygonVisibility.ParentJournal
