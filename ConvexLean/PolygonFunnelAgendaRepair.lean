import ConvexLean.PolygonFunnelAgendaTransition
import ConvexLean.PolygonFunnelFanNeighborhood

/-! A local edit restores the exact gain and loss entries that it writes.
All other slot reads keep the meaning they had before the edit. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem gainSlot_unlisted {active : List (Fin n)} {u : Fin n} (hu : u ∉ active) :
    ∀ a ∈ active, u.val ≠ a.val ∧ u.val ≠ n+a.val := by
  intro a ha
  exact ⟨fun he => hu (Fin.ext he ▸ ha),by omega⟩

private theorem lossSlot_unlisted {active : List (Fin n)} {u : Fin n} (hu : u ∉ active) :
    ∀ a ∈ active, n+u.val ≠ a.val ∧ n+u.val ≠ n+a.val := by
  intro a ha
  exact ⟨by omega,fun he => hu (Fin.ext (Nat.add_left_cancel he) ▸ ha)⟩

private theorem SideAgenda.MatchesOutside.readGain {state : MovingChildren n} {e : Fin n × Fin n} {lo : ℝ}
    {active : List (Fin n)} {agenda : SideAgenda n} {missing : ℕ → Prop}
    (h : SideAgenda.MatchesOutside P state e lo active agenda missing)
    (hLive : ∀ u, u ∈ active ↔ state.parent.get u = none) {u : Fin n} (hu : ¬ missing u.val) :
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) u.val).out = (gainSuffixEntry P state e lo u).out := by
  by_cases hMember : u ∈ active
  · exact h.gain u hMember hu
  · rw [h.unlisted u.val (gain_slot_has_capacity u) hu (gainSlot_unlisted hMember)]
    have hHidden : state.parent.get u ≠ none := fun he => hMember ((hLive u).mpr he)
    simp [gainSuffixEntry,hHidden]

private theorem SideAgenda.MatchesOutside.readLoss {state : MovingChildren n} {e : Fin n × Fin n} {lo : ℝ}
    {active : List (Fin n)} {agenda : SideAgenda n} {missing : ℕ → Prop}
    (h : SideAgenda.MatchesOutside P state e lo active agenda missing) {u : Fin n} (hu : ¬ missing (n+u.val)) :
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (n+u.val)).out =
      (lossSuffixEntry P e lo u (visibleSuccessor u active)).out := by
  by_cases hMember : u ∈ active
  · exact h.loss u hMember hu
  · rw [h.unlisted (n+u.val) (loss_slot_has_capacity u) hu (lossSlot_unlisted hMember),
      visibleSuccessor_none_of_not_mem hMember]
    rfl

private theorem SideAgenda.MatchesOutside.of_index_reads {state : MovingChildren n} {e : Fin n × Fin n} {lo : ℝ}
    {active : List (Fin n)} {agenda : SideAgenda n} {missing : ℕ → Prop}
    (hValid : WindowAgenda.Valid MovingWindowEvent.time agenda)
    (hLive : ∀ u, u ∈ active ↔ state.parent.get u = none)
    (hGain : ∀ u : Fin n, ¬ missing u.val → agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) u.val).out =
      (gainSuffixEntry P state e lo u).out)
    (hLoss : ∀ u : Fin n, ¬ missing (n+u.val) → agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (n+u.val)).out =
      (lossSuffixEntry P e lo u (visibleSuccessor u active)).out)
    (hPadding : ∀ j < 2^(sideAgendaDepth n), ¬ missing j → 2*n ≤ j →
      agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = none) :
    SideAgenda.MatchesOutside P state e lo active agenda missing := by
  refine ⟨hValid,fun u _ => hGain u,fun u _ => hLoss u,?_⟩
  intro j hj hKept hUnlisted
  by_cases hGainIdx : j < n
  · let u : Fin n := ⟨j,hGainIdx⟩
    have hAbsent : u ∉ active := fun hu => (hUnlisted u hu).1 rfl
    rw [hGain u hKept]
    have hHidden : state.parent.get u ≠ none := fun he => hAbsent ((hLive u).mpr he)
    simp [gainSuffixEntry,hHidden]
  · by_cases hLossIdx : j < 2*n
    · let u : Fin n := ⟨j-n,by omega⟩
      have hIdx : n+u.val = j := by dsimp [u]; omega
      have hAbsent : u ∉ active := fun hu => (hUnlisted u hu).2 hIdx.symm
      have hu := hLoss u (hIdx ▸ hKept)
      rw [hIdx,visibleSuccessor_none_of_not_mem hAbsent] at hu
      exact hu
    · exact hPadding j hj hKept (le_of_not_gt hLossIdx)

def SideWindowAffected (event : MovingWindowEvent n) (fan : FanEdit n) (j : ℕ) : Prop :=
  j = event.target.val ∨ j = event.blocker.val ∨ j = n+event.target.val ∨
    ∃ u, fan.previous = some u ∧ j = n+u.val

private theorem omitLoop_visibleSuccessor {active : List (Fin n)} (h : active.Nodup) (u : Fin n) :
    omitLoop u (visibleSuccessor u active) = visibleSuccessor u active := by
  unfold omitLoop
  rw [if_neg (fun he => (visibleSuccessor_ne_of_nodup h he) rfl)]

private theorem patched_gain (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) (insert : Bool)
    (parents : MovingChildren n) (fan : FanEdit n) (old : SideAgenda n) (u : Fin n) :
    sideWindowPatchedRead P e event insert parents fan old u.val =
      if u = event.target ∨ u = event.blocker then (gainSuffixEntry P parents e event.time u).out
      else old.get (WindowAgenda.slotAt (sideAgendaDepth n) u.val).out := by
  have hLoss (a : Fin n) : u.val ≠ n+a.val := by omega
  have hRead : sideWindowPatchedRead P e event insert parents fan old u.val =
      (if u = event.blocker then (gainSuffixEntry P parents e event.time event.blocker).out
       else if u = event.target then (gainSuffixEntry P parents e event.time event.target).out
       else old.get (WindowAgenda.slotAt (sideAgendaDepth n) u.val).out) := by
    cases hPrev : fan.previous with
    | none => simp only [sideWindowPatchedRead,hPrev,ite_eq_right (hLoss event.target),Fin.val_inj]
    | some previous =>
      simp only [sideWindowPatchedRead,hPrev,ite_eq_right (hLoss previous),ite_eq_right (hLoss event.target),Fin.val_inj]
  rw [hRead]
  by_cases hBlock : u = event.blocker
  · subst u
    simp
  · by_cases hTarget : u = event.target
    · subst u
      simp [hBlock]
    · simp [hBlock,hTarget]

private theorem patched_loss (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) (insert : Bool)
    (parents : MovingChildren n) {fan : FanEdit n} {oldActive : List (Fin n)}
    (hEdit : fan.Neighborhood event.target insert oldActive) (hOld : oldActive.Nodup) (old : SideAgenda n) (u : Fin n) :
    sideWindowPatchedRead P e event insert parents fan old (n+u.val) =
      if u = event.target ∨ fan.previous = some u then
        (lossSuffixEntry P e event.time u (visibleSuccessor u fan.tree.lines)).out
      else old.get (WindowAgenda.slotAt (sideAgendaDepth n) (n+u.val)).out := by
  have hGain (a : Fin n) : n+u.val ≠ a.val := by omega
  have hBefore : fan.previous ≠ some event.target := by
    obtain ⟨left,_,hFresh,_,_,_,_,hPrev,_⟩ := hEdit.split
    rw [hPrev]
    exact fun he => hFresh (List.mem_of_getLast? he)
  have hEraseLoop := omitLoop_visibleSuccessor (hEdit.nodup hOld) u
  have hSucc := hEdit.successor u
  by_cases hTarget : u = event.target
  · subst u
    rw [if_pos (Or.inl rfl),hSucc,if_pos rfl]
    rw [hSucc,if_pos rfl] at hEraseLoop
    cases hPrev : fan.previous with
    | none => simp [sideWindowPatchedRead,hPrev,hEraseLoop]
    | some v =>
      have hNe : event.target.val ≠ v.val := fun he => hBefore (hPrev.trans (congrArg some (Fin.ext he.symm)))
      simp [sideWindowPatchedRead,hPrev,hNe,hEraseLoop]
  · by_cases hPrevious : fan.previous = some u
    · rw [if_pos (Or.inr hPrevious),hSucc,if_neg hTarget,if_pos hPrevious]
      rw [hSucc,if_neg hTarget,if_pos hPrevious] at hEraseLoop
      simp [sideWindowPatchedRead,hPrevious,hEraseLoop]
    · rw [if_neg (not_or.mpr ⟨hTarget,hPrevious⟩)]
      cases hPrev : fan.previous with
      | none => simp [sideWindowPatchedRead,hPrev,hTarget,hGain,Fin.val_inj]
      | some v =>
        have hNe : u ≠ v := fun he => hPrevious (hPrev.trans (congrArg some he.symm))
        simp [sideWindowPatchedRead,hPrev,hTarget,hGain,hNe,Fin.val_inj]

private theorem patched_padding (P : Input n) (e : Fin n × Fin n) (event : MovingWindowEvent n) (insert : Bool)
    (parents : MovingChildren n) (fan : FanEdit n) (old : SideAgenda n) {j : ℕ} (hj : 2*n ≤ j) :
    sideWindowPatchedRead P e event insert parents fan old j = old.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out := by
  have hGain (u : Fin n) : j ≠ u.val := by omega
  have hLoss (u : Fin n) : j ≠ n+u.val := by omega
  cases hPrev : fan.previous <;> simp [sideWindowPatchedRead,hPrev,hGain,hLoss]

theorem applySideWindowEvent_repairs_matching_slots {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n)
    {state : SideSweepState n} (event : MovingWindowEvent n) (hParents : state.parents.Valid P)
    (hNe : event.target ≠ event.blocker) (hDistinct : state.active.lines.Nodup)
    (hLive : ∀ u, u ∈ state.active.lines ↔ state.parents.parent.get u = none) {missing : ℕ → Prop}
    (hAgenda : SideAgenda.MatchesOutside P state.parents e event.time state.active.lines state.agenda missing)
    (hOld : state.parents.parent.get event.target = if (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
      then some event.blocker else none)
    (hEdit : let insert := (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
      (editFanForWindow P e event insert state.active).out.Neighborhood event.target insert state.active.lines)
    (hValid : WindowAgenda.Valid MovingWindowEvent.time (applySideWindowEvent P B e state event).out.agenda) :
    let result := (applySideWindowEvent P B e state event).out
    let insert := (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
    let fan := (editFanForWindow P e event insert state.active).out
    (∀ u, u ∈ result.active.lines ↔ result.parents.parent.get u = none) ∧
    SideAgenda.MatchesOutside P result.parents e event.time result.active.lines result.agenda
      (fun j => missing j ∧ ¬ SideWindowAffected event fan j) := by
  let result := (applySideWindowEvent P B e state event).out
  let insert := (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out
  let fan := (editFanForWindow P e event insert state.active).out
  obtain ⟨_,hParent,_⟩ := applyMovingWindow_verified B hGP hX hParents hNe (P.pt e.2) hOld
  have hParentRead (u : Fin n) : result.parents.parent.get u =
      if u = event.target then (if insert then none else some event.blocker) else state.parents.parent.get u := hParent u
  have hNewLive (u : Fin n) : u ∈ result.active.lines ↔ result.parents.parent.get u = none := by
    change u ∈ fan.tree.lines ↔ _
    rw [hEdit.membership u,hParentRead]
    by_cases he : u = event.target
    · simp only [he,ite_true]
      change insert = true ↔ (if insert then none else some event.blocker) = none
      cases hDecision : insert <;> simp [hDecision]
    · simpa only [if_neg he] using hLive u
  refine ⟨hNewLive,SideAgenda.MatchesOutside.of_index_reads hValid hNewLive ?_ ?_ ?_⟩
  · intro u hKept
    have hRead := applySideWindowEvent_agenda_read B hGP hX e event hParents hAgenda.valid hNe hOld (gain_slot_has_capacity u)
    change result.agenda.get _ = sideWindowPatchedRead P e event insert result.parents fan state.agenda u.val at hRead
    rw [hRead,patched_gain]
    by_cases hAffected : u = event.target ∨ u = event.blocker
    · rw [if_pos hAffected]
    · obtain ⟨hTarget,hBlocker⟩ := not_or.mp hAffected
      have hMissing : ¬ missing u.val := by
        intro he
        apply hKept ⟨he,?_⟩
        rintro (hSame | hSame | hSame | ⟨v,_,hSame⟩)
        · exact hTarget (Fin.ext hSame)
        · exact hBlocker (Fin.ext hSame)
        · omega
        · omega
      have hSameParent : state.parents.parent.get u = result.parents.parent.get u := by rw [hParentRead,if_neg hTarget]
      have hSameChildren : state.parents.children.get u = result.parents.children.get u :=
        (applyMovingWindow_other_bucket B state.parents event.target event.blocker u (P.pt e.2) hBlocker).symm
      rw [if_neg hAffected,hAgenda.readGain hLive hMissing,gainSuffixEntry_same_index P e event.time u hSameParent hSameChildren]
  · intro u hKept
    have hRead := applySideWindowEvent_agenda_read B hGP hX e event hParents hAgenda.valid hNe hOld (loss_slot_has_capacity u)
    change result.agenda.get _ = sideWindowPatchedRead P e event insert result.parents fan state.agenda (n+u.val) at hRead
    rw [hRead,patched_loss P e event insert result.parents hEdit hDistinct]
    by_cases hAffected : u = event.target ∨ fan.previous = some u
    · rw [if_pos hAffected]
      rfl
    · obtain ⟨hTarget,hPrev⟩ := not_or.mp hAffected
      have hMissing : ¬ missing (n+u.val) := by
        intro he
        apply hKept ⟨he,?_⟩
        rintro (hSame | hSame | hSame | ⟨v,hv,hSame⟩)
        · omega
        · omega
        · exact hTarget (Fin.ext (Nat.add_left_cancel hSame))
        · exact hPrev (hv.trans (congrArg some (Fin.ext (Nat.add_left_cancel hSame).symm)))
      change _ = (lossSuffixEntry P e event.time u (visibleSuccessor u fan.tree.lines)).out
      rw [if_neg hAffected,hAgenda.readLoss hMissing,hEdit.successor u,if_neg hTarget,if_neg hPrev]
  · intro j hj hKept hPadding
    have hRead := applySideWindowEvent_agenda_read B hGP hX e event hParents hAgenda.valid hNe hOld hj
    change result.agenda.get _ = sideWindowPatchedRead P e event insert result.parents fan state.agenda j at hRead
    rw [hRead,patched_padding P e event insert result.parents fan state.agenda hPadding]
    apply hAgenda.unlisted j hj
    · intro he
      apply hKept ⟨he,?_⟩
      rintro (hSame | hSame | hSame | ⟨v,_,hSame⟩) <;> omega
    · intro a _
      exact ⟨by omega,by omega⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
