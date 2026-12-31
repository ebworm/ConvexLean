import ConvexLean.PolygonFunnelSideAgenda
import ConvexLean.PolygonFunnelWindowAgendaIndex

/-! Prepare a side agenda by visiting the current visible fan once.
Gain slots are indexed by blockers and loss slots by left neighbors. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n}

def visibleSuccessor (u : Fin n) : List (Fin n) → Option (Fin n)
  | [] => none
  | v :: tail => if u = v then tail.head? else visibleSuccessor u tail

def populateSideAgenda (P : Input n) (state : MovingChildren n) (e : Fin n × Fin n) (lo : ℝ) :
    List (Fin n) → SideAgenda n → Counted (SideAgenda n)
  | [], agenda => ⟨agenda,8⟩
  | u :: tail, agenda =>
    let gain := refreshGainSlot P state e lo u agenda
    let loss := refreshLossSlot P e lo u tail.head? gain.out
    let rest := populateSideAgenda P state e lo tail loss.out
    ⟨rest.out,gain.steps+loss.steps+rest.steps+8⟩

private theorem side_agenda_slots_disjoint (u v : Fin n) : u.val ≠ n+v.val := by
  have hu := u.isLt
  omega

theorem populateSideAgenda_verified {state : MovingChildren n} (hState : state.Valid P)
    (hX : Function.Injective fun u => (P.pt u).1) (e : Fin n × Fin n) (lo : ℝ)
    {active : List (Fin n)} (hActive : active.Nodup) {agenda : SideAgenda n}
    (h : WindowAgenda.Valid MovingWindowEvent.time agenda) :
    let result := populateSideAgenda P state e lo active agenda
    WindowAgenda.Valid MovingWindowEvent.time result.out ∧
    WindowAgenda.Earliest MovingWindowEvent.time result.out result.out.minimum ∧
    (∀ a ∈ active,
      result.out.get (WindowAgenda.slotAt (sideAgendaDepth n) a.val).out = (gainSuffixEntry P state e lo a).out ∧
      result.out.get (WindowAgenda.slotAt (sideAgendaDepth n) (n+a.val)).out =
        (lossSuffixEntry P e lo a (visibleSuccessor a active)).out) ∧
    (∀ j < 2^(sideAgendaDepth n), (∀ a ∈ active, j ≠ a.val ∧ j ≠ n+a.val) →
      result.out.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out) ∧
    result.steps ≤ (432*n.log2+768)*active.length+8 := by
  induction active generalizing agenda with
  | nil =>
    refine ⟨h,h.minimum_is_earliest,?_,?_,?_⟩
    · intro a ha
      exact (List.not_mem_nil ha).elim
    · intros
      rfl
    · simp [populateSideAgenda]
  | cons u tail ih =>
    let gain := refreshGainSlot P state e lo u agenda
    let loss := refreshLossSlot P e lo u tail.head? gain.out
    let rest := populateSideAgenda P state e lo tail loss.out
    obtain ⟨hFresh,hTail⟩ := List.nodup_cons.mp hActive
    have hDifferent (v : Fin n) (hv : tail.head? = some v) : u ≠ v :=
      fun he => hFresh (he.symm ▸ List.mem_of_head? hv)
    obtain ⟨hGain,_,hGainRead,hGainSteps⟩ := refreshGainSlot_verified hState hX e lo u h
    obtain ⟨hLoss,_,hLossRead,hLossSteps⟩ := refreshLossSlot_verified hX e lo u tail.head? hDifferent hGain
    obtain ⟨hRest,hMinimum,hWrites,hOld,hRestSteps⟩ := ih hTail hLoss
    refine ⟨hRest,hMinimum,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with hEqual | ha
      · subst a
        have hGainFresh (v : Fin n) (hv : v ∈ tail) : u.val ≠ v.val ∧ u.val ≠ n+v.val :=
          ⟨fun he => hFresh ((Fin.ext he).symm ▸ hv),side_agenda_slots_disjoint u v⟩
        have hLossFresh (v : Fin n) (hv : v ∈ tail) : n+u.val ≠ v.val ∧ n+u.val ≠ n+v.val := by
          refine ⟨(side_agenda_slots_disjoint v u).symm,?_⟩
          intro he
          have he' : u.val = v.val := by omega
          exact hFresh ((Fin.ext he').symm ▸ hv)
        have hGainOld := hOld u.val (gain_slot_has_capacity u) hGainFresh
        have hLossOld := hOld (n+u.val) (loss_slot_has_capacity u) hLossFresh
        have hReadGain := hGainRead u.val (gain_slot_has_capacity u)
        have hReadLoss := hLossRead (n+u.val) (loss_slot_has_capacity u)
        have hGainUntouched := hLossRead u.val (gain_slot_has_capacity u)
        refine ⟨?_,?_⟩
        · change rest.out.get (WindowAgenda.slotAt (sideAgendaDepth n) u.val).out = _
          rw [hGainOld,hGainUntouched,ite_eq_right (side_agenda_slots_disjoint u u),hReadGain,ite_eq_left rfl]
        · change rest.out.get (WindowAgenda.slotAt (sideAgendaDepth n) (n+u.val)).out = _
          rw [hLossOld,hReadLoss,ite_eq_left rfl]
          simp [visibleSuccessor]
      · have hNe : a ≠ u := fun he => hFresh (he ▸ ha)
        change rest.out.get (WindowAgenda.slotAt (sideAgendaDepth n) a.val).out = _ ∧
          rest.out.get (WindowAgenda.slotAt (sideAgendaDepth n) (n+a.val)).out = _
        rw [visibleSuccessor,ite_eq_right hNe]
        exact hWrites a ha
    · intro j hj hOther
      change rest.out.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = _
      rw [hOld j hj (fun a ha => hOther a (List.mem_cons_of_mem _ ha)),hLossRead j hj,
        ite_eq_right (hOther u List.mem_cons_self).2,hGainRead j hj,ite_eq_right (hOther u List.mem_cons_self).1]
    · change gain.steps+loss.steps+rest.steps+8 ≤ _
      change gain.steps ≤ _ at hGainSteps
      change loss.steps ≤ _ at hLossSteps
      change rest.steps ≤ _ at hRestSteps
      rw [List.length_cons,Nat.mul_succ]
      omega

def buildSideAgenda (P : Input n) (state : MovingChildren n) (e : Fin n × Fin n) (lo : ℝ)
    (active : List (Fin n)) : Counted (SideAgenda n) :=
  populateSideAgenda P state e lo active (emptySideAgenda n)

structure SideAgenda.Matches (P : Input n) (state : MovingChildren n) (e : Fin n × Fin n) (lo : ℝ)
    (active : List (Fin n)) (agenda : SideAgenda n) : Prop where
  valid : WindowAgenda.Valid MovingWindowEvent.time agenda
  listed : ∀ a ∈ active,
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) a.val).out = (gainSuffixEntry P state e lo a).out ∧
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) (n+a.val)).out =
      (lossSuffixEntry P e lo a (visibleSuccessor a active)).out
  unlisted : ∀ j < 2^(sideAgendaDepth n), (∀ a ∈ active, j ≠ a.val ∧ j ≠ n+a.val) →
    agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = none

theorem buildSideAgenda_verified {state : MovingChildren n} (h : state.Valid P)
    (hX : Function.Injective fun v => (P.pt v).1) (e : Fin n × Fin n) (lo : ℝ) {active : List (Fin n)}
    (hActive : active.Nodup) :
    let result := buildSideAgenda P state e lo active
    SideAgenda.Matches P state e lo active result.out ∧
    result.steps ≤ (432*n.log2+768)*active.length+8 := by
  obtain ⟨hValid,_,hWrites,hOther,hSteps⟩ := populateSideAgenda_verified h hX e lo hActive
    (WindowAgenda.Valid.empty (key := MovingWindowEvent.time) (sideAgendaDepth n))
  exact ⟨⟨hValid,hWrites,fun j hj hMissing => (hOther j hj hMissing).trans (WindowAgenda.empty_slot_get _)⟩,hSteps⟩

theorem visibleSuccessor_of_neighbors {active : List (Fin n)} (h : active.Nodup) {u v : Fin n}
    (hPair : (u,v) ∈ MeetingTree.neighbors active) : visibleSuccessor u active = some v := by
  obtain ⟨before,after,hSplit⟩ := MeetingTree.neighbors_mem.mp hPair
  rw [hSplit] at h ⊢
  have hFresh : u ∉ before := by
    intro hu
    exact (List.nodup_append.mp h).2.2 u hu u (by simp) rfl
  clear h hSplit hPair
  induction before with
  | nil => simp [visibleSuccessor]
  | cons head tail ih =>
    have hNe : u ≠ head := fun he => hFresh (by simp [he])
    have hTail : u ∉ tail := fun h => hFresh (List.mem_cons_of_mem _ h)
    simpa [visibleSuccessor,hNe] using ih hTail

end

end ConvexLean.PolygonVisibility.ParentJournal
