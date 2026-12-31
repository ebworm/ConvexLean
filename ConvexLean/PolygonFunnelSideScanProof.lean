import ConvexLean.PolygonFunnelSideEventIndex
import ConvexLean.PolygonFunnelSideRun

/-! The counted scan traverses the finite event inventory in increasing
time, retaining the exact geometry and the event count. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure SideReady (trees : ∀ v : Fin n, RootPaths P R v) (e : Fin n × Fin n) (time : ℝ) (state : SideSweepState n) : Prop where
  agenda : SideAgenda.Matches P state.parents e time state.active.lines state.agenda
  start : ∀ upper, time < upper → upper ≤ 1 → ∃ sample ∈ Set.Ioo time upper, SideStateAt trees e sample state

theorem sideAgenda_slot_time_bounds (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n}
    {lo : ℝ} (hLo : 0 ≤ lo) (hHi : lo < 1) {state : MovingChildren n} (hState : state.Valid P)
    {active : List (Fin n)} (hDistinct : active.Nodup) (hLive : ∀ u ∈ active, state.parent.get u = none)
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e lo active agenda) {j : ℕ}
    (hj : j < 2^(sideAgendaDepth n)) {hit : MovingWindowEvent n}
    (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) : hit.time ∈ Set.Ioo lo 1 := by
  classical
  have hListed : ∃ u ∈ active, j = u.val ∨ j = n+u.val := by
    by_contra hMissing
    have hUnlisted (u : Fin n) (hu : u ∈ active) : j ≠ u.val ∧ j ≠ n+u.val :=
      ⟨fun he => hMissing ⟨u,hu,Or.inl he⟩,fun he => hMissing ⟨u,hu,Or.inr he⟩⟩
    rw [hAgenda.unlisted j hj hUnlisted] at hRead
    cases hRead
  obtain ⟨u,hu,hIndex | hIndex⟩ := hListed
  · rw [hIndex,(hAgenda.listed u hu).1] at hRead
    have hTurn : 0 < orient (P.pt u) (P.pt e.1) (P.pt e.2) := by
      by_contra! hBad
      rw [gainSuffixEntry_empty_outside_half P state e hHi u hBad] at hRead
      cases hRead
    obtain ⟨_,hParent,hAfter,hRay⟩ := (gainSuffixEntry_absolute_verified hState hX e hLo hHi u (hLive u hu) hTurn).1 hit hRead
    have hDX : (P.pt u).1 ≠ (P.pt hit.target).1 := fun he => hState.noSelf u ((hX he).symm ▸ hParent)
    exact ⟨hAfter,((raySideIntersection_exact hDX).mp hRay).1.2⟩
  · rw [hIndex,(hAgenda.listed u hu).2] at hRead
    cases hNext : visibleSuccessor u active with
    | none => simp [hNext,lossSuffixEntry] at hRead
    | some v =>
      have hNe := visibleSuccessor_ne_of_nodup hDistinct hNext
      rw [hNext] at hRead
      obtain ⟨hRole,hAfter,hRay⟩ := (lossSuffixEntry_absolute_verified hX hNe e hLo hHi).1 hit hRead
      have hDX : (P.pt hit.blocker).1 ≠ (P.pt hit.target).1 := by
        rcases hRole with ⟨hT,hB⟩ | ⟨hT,hB⟩
        · rw [hT,hB]; exact fun he => hNe (hX he).symm
        · rw [hT,hB]; exact fun he => hNe (hX he)
      exact ⟨hAfter,((raySideIntersection_exact hDX).mp hRay).1.2⟩

theorem SideReady.agenda_empty_when_no_events (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo : ℝ} (hLo : 0 ≤ lo) (hHi : lo < 1) {state : SideSweepState n}
    (hReady : SideReady trees e lo state)
    (hNo : ∀ v r, r ∈ Set.Ioo lo 1 → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r)) :
    state.agenda.minimum = none := by
  cases hMin : state.agenda.minimum with
  | none => rfl
  | some hit =>
    obtain ⟨start,hStart,hState⟩ := hReady.start 1 hHi le_rfl
    obtain ⟨j,hj,hRead⟩ := hReady.agenda.valid.minimum_located_at_index hMin
    have hBounds := sideAgenda_slot_time_bounds hX hLo hHi hState.parents hState.nodup
      (fun u hu => (hState.liveParent u).mp hu) hReady.agenda hj hRead
    obtain ⟨_,_,_,_,_,hActual⟩ := side_agenda_slot_is_actual_until_limit trees S hGP hX he hLo le_rfl hStart hState.parents
      hState.nodup (fun u hu => ⟨(hState.visible u).mp hu,(hState.liveParent u).mp hu⟩) hState.hop hReady.agenda hNo hj hRead hBounds.2.le
    exact (hNo hit.target hit.time hBounds hActual).elim

structure SideScanComplete (trees : ∀ v : Fin n, RootPaths P R v) (e : Fin n × Fin n) (origin : ℝ)
    (out : MovingSideRun n) : Prop where
  finalPhase : ∃ time, origin ≤ time ∧ time < 1 ∧
    (∃ sample ∈ Set.Ioo time 1, SideStateAt trees e sample out.state) ∧
    (∀ v r, r ∈ Set.Ioo time 1 → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))

theorem scanMovingSide_verified (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hFinite : (sideVisibilityEvents trees e).Finite) (fuel : ℕ) {lo : ℝ} (hLo : 0 ≤ lo) (hHi : lo < 1)
    {state : SideSweepState n} (hReady : SideReady trees e lo state)
    (hFuel : (sideEventIndex trees e hFinite lo).card ≤ fuel) :
    let result := scanMovingSide P B e fuel lo state
    ∃ out, result.out = some out ∧ SideScanComplete trees e lo out ∧
      out.processed = (sideEventIndex trees e hFinite lo).card ∧
      result.steps ≤ (2344*n.log2+3056)*out.processed+16 := by
  have hEmpty {fuel : ℕ} {lo : ℝ} (hLo : 0 ≤ lo) (hHi : lo < 1) {state : SideSweepState n}
      (hReady : SideReady trees e lo state) (hZero : sideEventIndex trees e hFinite lo = ∅) :
      let result := scanMovingSide P B e fuel lo state
      ∃ out, result.out = some out ∧ SideScanComplete trees e lo out ∧
        out.processed = (sideEventIndex trees e hFinite lo).card ∧
        result.steps ≤ (2344*n.log2+3056)*out.processed+16 := by
    have hNo := (sideEventIndex_isEmpty_iff hLo).mp hZero
    have hMin := SideReady.agenda_empty_when_no_events trees S hGP hX he hLo hHi hReady hNo
    rw [scanMovingSide_empty P B e fuel lo state hMin]
    exact ⟨⟨state,0⟩,rfl,⟨lo,le_rfl,hHi,hReady.start 1 hHi le_rfl,hNo⟩,by simp [hZero],by simp⟩
  induction fuel generalizing lo state with
  | zero => exact hEmpty hLo hHi hReady (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hFuel))
  | succ fuel ih =>
    by_cases hNonempty : (sideEventIndex trees e hFinite lo).Nonempty
    · obtain ⟨hi,hAt,⟨v,hActual⟩,hNoBefore⟩ := sideEventIndex_first hLo hNonempty
      have hHi' : hi ∈ Set.Ioo (0 : ℝ) 1 := ⟨hLo.trans_lt hAt.1,hAt.2⟩
      obtain ⟨start,hStart,hState⟩ := hReady.start hi hAt.1 hAt.2.le
      obtain ⟨best,hMin,hTime,_⟩ := side_agenda_selects_first_actual_event trees S hLeft B hCompact hOutside hGP hX
        he hLo hHi' hStart hState.parents hState.nodup hState.visible (fun u hu => (hState.liveParent u).mp hu)
        hState.hop hState.order hReady.agenda hNoBefore hActual
      obtain ⟨upper,hUpperLo,hUpperHi,hNoAfter⟩ := sideEventIndex_has_gap_above (hFinite := hFinite) hHi'
      let batch := takeSideWindowBatch P B e hi (2*n) state.agenda
      let step := applySideWindowBatch P B e batch.out state
      obtain ⟨_,hMatches,hDistinct,hReal,hCover,hStepCost⟩ := applyFirstWindowBatch_verified trees S hLeft B
        hCompact hOutside hGP hX he hLo hStart hUpperHi hUpperLo hState hReady.agenda hNoBefore hNoAfter hMin hTime
      have hNext : SideReady trees e hi step.out := by
        refine ⟨hMatches,?_⟩
        intro cap hCap hCapHi
        let small := min cap upper
        have hSmall : hi < small := lt_min hCap hUpperLo
        have hSmallHi : small ≤ 1 := (min_le_left _ _).trans hCapHi
        have hRestricted (u : Fin n) (r : ℝ) (hr : r ∈ Set.Ioo hi small) :=
          hNoAfter u r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
        obtain ⟨⟨sample,hSample,hSemantic⟩,_,_,_,_,_⟩ := applyFirstWindowBatch_verified trees S hLeft B
          hCompact hOutside hGP hX he hLo hStart hSmallHi hSmall hState hReady.agenda hNoBefore hRestricted hMin hTime
        exact ⟨sample,⟨hSample.1,hSample.2.trans_le (min_le_left _ _)⟩,hSemantic⟩
      let count := batch.out.gains.length+batch.out.losses.length
      have hCount : (sideEventIndex trees e hFinite lo).card = count+(sideEventIndex trees e hFinite hi).card := by
        simpa only [count,List.length_append,Nat.add_comm batch.out.gains.length batch.out.losses.length] using
          sideEventIndex_step_card trees hGP hX hFinite hAt.1 hHi' hNoBefore (batch.out.losses++batch.out.gains) hDistinct hReal hCover
      have hCountPos : 0 < count := by
        obtain ⟨hit,hMem,_⟩ := hCover v hActual
        have hPositive : 0 < (batch.out.losses++batch.out.gains).length := List.length_pos_of_mem hMem
        rw [List.length_append] at hPositive
        change 0 < batch.out.gains.length+batch.out.losses.length
        rwa [Nat.add_comm]
      have hFuelTail : (sideEventIndex trees e hFinite hi).card ≤ fuel := by omega
      let rest := scanMovingSide P B e fuel hi step.out
      obtain ⟨tail,hTail,hDone,hProcessed,hTailCost⟩ := ih hHi'.1.le hHi'.2 hNext hFuelTail
      have hRun : scanMovingSide P B e (fuel+1) lo state =
          ⟨rest.out.map (fun out => {out with processed := count+out.processed}),
            batch.steps+step.steps+rest.steps+16*count+32⟩ := by
        have hGuard : lo < hi ∧ hi < 1 := hAt
        simp only [scanMovingSide,hMin,hTime,ite_eq_left hGuard,batch,step,rest,count]
      rw [hRun]
      refine ⟨{tail with processed := count+tail.processed},?_,?_,?_,?_⟩
      · change rest.out.map _ = _
        rw [show rest.out = some tail from hTail]
        rfl
      · obtain ⟨time,hTimeLo,hTimeHi,hSample,hNo⟩ := hDone.finalPhase
        exact ⟨time,hAt.1.le.trans hTimeLo,hTimeHi,hSample,hNo⟩
      · change count+tail.processed = _
        rw [hProcessed,hCount]
      · change batch.steps+step.steps+rest.steps+16*count+32 ≤ (2344*n.log2+3056)*(count+tail.processed)+16
        change rest.steps ≤ _ at hTailCost
        have hCost : batch.steps+step.steps ≤ (2344*n.log2+2968)*count+40 := by
          change batch.steps+step.steps ≤ (2344*n.log2+2968)*(batch.out.losses.length+batch.out.gains.length)+40 at hStepCost
          change batch.steps+step.steps ≤ (2344*n.log2+2968)*(batch.out.gains.length+batch.out.losses.length)+40
          rwa [Nat.add_comm batch.out.gains.length batch.out.losses.length]
        have hExtra : 72 ≤ 72*count := by omega
        simp only [Nat.mul_add,Nat.add_mul] at hTailCost hCost ⊢
        omega
    · exact hEmpty hLo hHi hReady (Finset.not_nonempty_iff_eq_empty.mp hNonempty)

theorem runMovingSide_verified (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hFinite : (sideVisibilityEvents trees e).Finite) {state : SideSweepState n} (hReady : SideReady trees e 0 state) :
    let result := runMovingSide P B e state
    ∃ out, result.out = some out ∧ SideScanComplete trees e 0 out ∧
      out.processed = (sideEventIndex trees e hFinite 0).card ∧
      result.steps ≤ (2344*n.log2+3056)*out.processed+16 :=
  scanMovingSide_verified trees S hLeft B hCompact hOutside hGP hX he hFinite (n*n+1) le_rfl zero_lt_one hReady
    ((sideEventIndex_card_le trees S hLeft hCompact hOutside hGP hX he hFinite 0).trans (Nat.le_succ _))

end

end ConvexLean.PolygonVisibility.ParentJournal
