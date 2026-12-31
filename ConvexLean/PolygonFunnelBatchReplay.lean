import ConvexLean.PolygonFunnelLossSlotRepair

/-! Iterate the local edits within one phase of a simultaneous batch.
The agenda is exact outside precisely the slots that still await repair. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def windowRemovals (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (pending : List (MovingWindowEvent n)) (j : ℕ) : Prop :=
  ∃ hit ∈ pending, j = eventSlot P e hit (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out

def windowParentBefore {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (hit : MovingWindowEvent n) : Option (Fin n) :=
  if (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out then some hit.blocker else none

def windowParentAfter {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (hit : MovingWindowEvent n) : Option (Fin n) :=
  if (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out then none else some hit.blocker

structure SideReplayInvariant (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) (key : Fin n → ℕ ×ₗ ℝ) (eligible : Fin n → Prop) (state : SideSweepState n)
    (pending : List (MovingWindowEvent n)) : Prop where
  parents : state.parents.Valid P
  fan : BalancedStatus.Balanced P state.active
  order : state.active.lines.Pairwise fun u v => key u < key v
  eligibleActive : ∀ u ∈ state.active.lines, eligible u
  activeParent : ∀ u, u ∈ state.active.lines ↔ state.parents.parent.get u = none
  agenda : SideAgenda.MatchesOutside P state.parents e time state.active.lines state.agenda (windowRemovals P B e pending)
  pendingParent : ∀ event ∈ pending, state.parents.parent.get event.target = windowParentBefore B e event

theorem SideAgenda.MatchesOutside.weaken {state : MovingChildren n} {e : Fin n × Fin n} {time : ℝ}
    {active : List (Fin n)} {agenda : SideAgenda n} {missing more : ℕ → Prop}
    (h : SideAgenda.MatchesOutside P state e time active agenda missing) (hSubset : ∀ j, missing j → more j) :
    SideAgenda.MatchesOutside P state e time active agenda more :=
  ⟨h.valid,fun u hu hNo => h.gain u hu (fun he => hNo (hSubset _ he)),
    fun u hu hNo => h.loss u hu (fun he => hNo (hSubset _ he)),
    fun j hj hNo => h.unlisted j hj (fun he => hNo (hSubset _ he))⟩

private theorem SideReplayInvariant.ordered_distinct {S : PolygonSides P R} {B : S.CyclicBoundary}
    {e : Fin n × Fin n} {time : ℝ} {key : Fin n → ℕ ×ₗ ℝ} {eligible : Fin n → Prop} {state : SideSweepState n}
    {pending : List (MovingWindowEvent n)} (h : SideReplayInvariant P B e time key eligible state pending) :
    state.active.lines.Nodup := List.nodup_iff_pairwise_ne.mpr (h.order.imp (fun hLess => fun he => lt_irrefl _ (he ▸ hLess)))

structure SideReplayBatch {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (time : ℝ) (mode : Bool) (eligible : Fin n → Prop) (events waiting : List (MovingWindowEvent n)) : Prop where
  distinct : (events++waiting).Nodup
  atTime : ∀ hit ∈ events++waiting, hit.time = time
  nonself : ∀ hit ∈ events++waiting, hit.target ≠ hit.blocker
  separated : ∀ u ∈ events++waiting, ∀ v ∈ events++waiting, u ≠ v →
    u.target ≠ v.target ∧ u.target ≠ v.blocker
  phase : ∀ hit ∈ events, (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out = mode
  eligibleTargets : ∀ hit ∈ events, eligible hit.target

private theorem SideReplayBatch.tail {S : PolygonSides P R} {B : S.CyclicBoundary} {e : Fin n × Fin n}
    {time : ℝ} {mode : Bool} {eligible : Fin n → Prop} {event : MovingWindowEvent n} {events waiting : List (MovingWindowEvent n)}
    (h : SideReplayBatch B e time mode eligible (event::events) waiting) : SideReplayBatch B e time mode eligible events waiting :=
  ⟨(List.nodup_cons.mp h.distinct).2,
    fun hit hh => h.atTime hit (List.mem_cons_of_mem _ hh),fun hit hh => h.nonself hit (List.mem_cons_of_mem _ hh),
    fun u hu v hv => h.separated u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv),
    fun hit hh => h.phase hit (List.mem_cons_of_mem _ hh),fun hit hh => h.eligibleTargets hit (List.mem_cons_of_mem _ hh)⟩

private theorem sideReplayBatch_local_member {S : PolygonSides P R} {B : S.CyclicBoundary} {e : Fin n × Fin n}
    {time : ℝ} {key : Fin n → ℕ ×ₗ ℝ} {eligible : Fin n → Prop} {state : SideSweepState n}
    {event : MovingWindowEvent n} {rest : List (MovingWindowEvent n)}
    (h : SideReplayInvariant P B e time key eligible state (event::rest)) :
    if (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
      then event.target ∉ state.active.lines else event.target ∈ state.active.lines := by
  have hOld := h.pendingParent event List.mem_cons_self
  unfold windowParentBefore at hOld
  cases hDecision : (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
  · apply (h.activeParent event.target).mpr
    simpa [hDecision] using hOld
  · intro hLive
    have hNone := (h.activeParent event.target).mp hLive
    rw [show state.parents.parent.get event.target = some event.blocker by simpa [hDecision] using hOld] at hNone
    cases hNone

private theorem event_affected_at_replay {S : PolygonSides P R} {B : S.CyclicBoundary} {e : Fin n × Fin n}
    {state : SideSweepState n} {event : MovingWindowEvent n} (hNe : event.target ≠ event.blocker)
    (hLoss : (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out = false →
      LossSlotNeighbors P e event state.active.lines)
    (hEdit : let mode := (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
      (editFanForWindow P e event mode state.active).out.Neighborhood event.target mode state.active.lines) :
    let mode := (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
    SideWindowAffected event (editFanForWindow P e event mode state.active).out (eventSlot P e event mode) := by
  dsimp only at hEdit ⊢
  cases hDecision : (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
  · have hNeighborhood : (editFanForWindow P e event false state.active).out.Neighborhood event.target false state.active.lines :=
      by simpa only [hDecision] using hEdit
    exact (hLoss hDecision).affected_by_own_loss hNe hNeighborhood
  · exact Or.inr (Or.inl rfl)

theorem applySideWindowList_verified_phase {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (time : ℝ) (mode : Bool) (key : Fin n → ℕ ×ₗ ℝ) (eligible : Fin n → Prop)
    (hKeys : mode = true → ∀ u v, eligible u → eligible v → u ≠ v → key u ≠ key v)
    (hCompare : ∀ event : MovingWindowEvent n, event.time = time → eligible event.target →
      ∀ u, eligible u → (eventFanTest P e event mode u = true ↔ key u < key event.target))
    (events waiting : List (MovingWindowEvent n)) (hBatch : SideReplayBatch B e time mode eligible events waiting)
    {state : SideSweepState n} (h : SideReplayInvariant P B e time key eligible state (events++waiting))
    (hLoss : mode = false → ∀ hit ∈ events, LossSlotNeighbors P e hit state.active.lines) :
    let result := applySideWindowList P B e events state
    SideReplayInvariant P B e time key eligible result.out waiting ∧
    (∀ hit ∈ events, result.out.parents.parent.get hit.target = windowParentAfter B e hit) ∧
    (∀ u, (∀ hit ∈ events, u ≠ hit.target) → result.out.parents.parent.get u = state.parents.parent.get u) ∧
    (mode = false → result.out.active.lines.Sublist state.active.lines) ∧
    result.steps ≤ (2304*n.log2+2708)*events.length+8 := by
  induction events generalizing state with
  | nil => refine ⟨h,?_,?_,?_,?_⟩ <;> simp [applySideWindowList,List.Sublist.refl]
  | cons event events ih =>
    let next := applySideWindowEvent P B e state event
    let insert := (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
    let fan := (editFanForWindow P e event insert state.active).out
    have hTag : insert = mode := hBatch.phase event List.mem_cons_self
    have hTime := hBatch.atTime event List.mem_cons_self
    have hNe := hBatch.nonself event List.mem_cons_self
    have hEligible := hBatch.eligibleTargets event List.mem_cons_self
    have hBefore := h.pendingParent event List.mem_cons_self
    have hMember := sideReplayBatch_local_member h
    have hTest (u : Fin n) (hu : u ∈ state.active.lines) : eventFanTest P e event insert u = true ↔ key u < key event.target := by
      rw [hTag]
      exact hCompare event hTime hEligible u (h.eligibleActive u hu)
    have hEdit : fan.Neighborhood event.target insert state.active.lines :=
      editVisibleFan_neighborhood insert (eventFanTest P e event insert) key h.fan h.order hTest hMember
    have hOrder : fan.tree.lines.Pairwise (fun u v => key u < key v) :=
      editVisibleFan_ordered insert (eventFanTest P e event insert) key h.fan h.order hTest hMember
        (fun hTrue u hu hUne => hKeys (hTag.symm.trans hTrue) u event.target (h.eligibleActive u hu) hEligible hUne)
    have hAffected : SideWindowAffected event fan (eventSlot P e event insert) :=
      event_affected_at_replay hNe (fun hFalse => hLoss (hTag.symm.trans hFalse) event List.mem_cons_self) hEdit
    obtain ⟨hNewParents,hNewFan,hNewAgenda,_,hCost⟩ := applySideWindowEvent_verified B hGP hX e event h.parents h.fan
      h.agenda.valid hNe key h.order hBefore hTest hMember
    have hAgendaAt : SideAgenda.MatchesOutside P state.parents e event.time state.active.lines state.agenda
        (windowRemovals P B e ((event::events)++waiting)) := hTime.symm ▸ h.agenda
    obtain ⟨hLive,hRepair⟩ := applySideWindowEvent_repairs_matching_slots B hGP hX e event h.parents hNe
      h.ordered_distinct h.activeParent hAgendaAt hBefore hEdit hNewAgenda
    have hParent (u : Fin n) : next.out.parents.parent.get u =
        if u = event.target then windowParentAfter B e event else state.parents.parent.get u :=
      (applyMovingWindow_verified B hGP hX h.parents hNe (P.pt e.2) hBefore).2.1 u
    have hOther (hit : MovingWindowEvent n) (hm : hit ∈ events++waiting) : event ≠ hit := by
      intro he
      exact (List.nodup_cons.mp hBatch.distinct).1 (he ▸ hm)
    have hPair (hit : MovingWindowEvent n) (hm : hit ∈ events++waiting) : event.target ≠ hit.target ∧
        event.target ≠ hit.blocker :=
      hBatch.separated event List.mem_cons_self hit (List.mem_cons_of_mem _ hm) (hOther hit hm)
    have hNextAgenda : SideAgenda.MatchesOutside P next.out.parents e time next.out.active.lines next.out.agenda
        (windowRemovals P B e (events++waiting)) := by
      rw [← hTime]
      apply hRepair.weaken
      intro j hh
      obtain ⟨⟨hit,hm,hSlot⟩,hNot⟩ := hh
      rcases List.mem_cons.mp hm with he | hm
      · subst hit
        exact (hNot (hSlot.symm ▸ hAffected)).elim
      · exact ⟨hit,hm,hSlot⟩
    have hNextEligible (u : Fin n) (hu : u ∈ next.out.active.lines) : eligible u := by
      change u ∈ fan.tree.lines at hu
      by_cases he : u = event.target
      · exact he.symm ▸ hEligible
      · exact h.eligibleActive u (by simpa only [hEdit.membership u,ite_eq_right he] using hu)
    have hNext : SideReplayInvariant P B e time key eligible next.out (events++waiting) :=
      ⟨hNewParents,hNewFan,hOrder,hNextEligible,hLive,hNextAgenda,fun hit hm =>
        by rw [hParent,ite_eq_right (hPair hit hm).1.symm]; exact h.pendingParent hit (List.mem_cons_of_mem _ hm)⟩
    have hNextLoss (hf : mode = false) (hit : MovingWindowEvent n) (hm : hit ∈ events) :
        LossSlotNeighbors P e hit next.out.active.lines := by
      have hPair' := hPair hit (List.mem_append_left _ hm)
      have hEdit' : fan.Neighborhood event.target false state.active.lines := hTag.trans hf ▸ hEdit
      exact (hLoss hf hit (List.mem_cons_of_mem _ hm)).preserved_by_other_loss hPair'.1.symm hPair'.2.symm hEdit'
    let tail := applySideWindowList P B e events next.out
    obtain ⟨hTail,hChanged,hPreserved,hSubset,hTailCost⟩ := ih hBatch.tail hNext hNextLoss
    refine ⟨hTail,?_,?_,?_,?_⟩
    · intro hit hm
      rcases List.mem_cons.mp hm with he | hm
      · subst hit
        change tail.out.parents.parent.get event.target = _
        rw [hPreserved event.target (fun hit hh => (hPair hit (List.mem_append_left _ hh)).1),hParent,ite_eq_left rfl]
      · exact hChanged hit hm
    · intro u hu
      change tail.out.parents.parent.get u = _
      rw [hPreserved u (fun hit hh => hu hit (List.mem_cons_of_mem _ hh)),hParent,ite_eq_right (hu event List.mem_cons_self)]
    · intro hf
      have hEdit' : fan.Neighborhood event.target false state.active.lines := hTag.trans hf ▸ hEdit
      exact (hSubset hf).trans hEdit'.erased_sublist
    · change next.steps+tail.steps+8 ≤ _
      change next.steps ≤ _ at hCost
      change tail.steps ≤ _ at hTailCost
      rw [List.length_cons,Nat.mul_succ]
      omega

end

end ConvexLean.PolygonVisibility.ParentJournal
