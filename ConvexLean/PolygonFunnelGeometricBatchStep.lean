import ConvexLean.PolygonFunnelWholeBatchReplay
import ConvexLean.PolygonFunnelBatchAfter
import ConvexLean.PolygonFunnelFanPhases

/-! A full kinetic step preserves the semantic shortest-path state,
the angular fan, and the candidate agenda. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure SideStateAt (trees : ∀ v : Fin n, RootPaths P R v) (e : Fin n × Fin n) (sample : ℝ) (state : SideSweepState n) : Prop where
  parents : state.parents.Valid P
  fan : BalancedStatus.Balanced P state.active
  order : state.active.lines.Pairwise fun u v => visibleFanDirectionKey P e (boundarySidePoint P e sample) u <
    visibleFanDirectionKey P e (boundarySidePoint P e sample) v
  visible : ∀ u, u ∈ state.active.lines ↔ Sees R (P.pt u) (boundarySidePoint P e sample)
  liveParent : ∀ u, u ∈ state.active.lines ↔ state.parents.parent.get u = none
  hop : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e sample) ∧ (trees v).anchorHop w = state.parents.parent.get v

theorem SideStateAt.nodup {trees : ∀ v : Fin n, RootPaths P R v} {e : Fin n × Fin n} {sample : ℝ} {state : SideSweepState n}
    (h : SideStateAt trees e sample state) : state.active.lines.Nodup :=
  List.nodup_iff_pairwise_ne.mpr (h.order.imp (fun hLess => fun he => lt_irrefl _ (he ▸ hLess)))

private theorem seen_side_height (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) {e : Fin n × Fin n}
    (he : e ∈ S.sides) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {u : Fin n}
    (h : Sees R (P.pt u) (boundarySidePoint P e t)) : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u) := by
  have hOpen : boundarySidePoint P e t ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) :=
    ⟨1-t,t,sub_pos.mpr ht.2,ht.1,by ring,rfl⟩
  apply side_visible_point_in_left_half S hLeft he hOpen
  rw [Sees,segment_symm]
  exact h

private theorem common_phase_displacement (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {e : Fin n × Fin n} (hE : e.1 ≠ e.2)
    {t : ℝ} (hLo : 0 < t) (hHi : t < 1) : ∃ ε > 0, ∀ d, 0 < d → d < ε → ∀ u v,
      0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u) → 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt v) →
      ((movingFanComparisonBefore P e t u v).out = true ↔
        visibleFanDirectionKey P e (boundarySidePoint P e (t-d)) u < visibleFanDirectionKey P e (boundarySidePoint P e (t-d)) v) ∧
      ((movingFanComparison P e t u v).out = true ↔
        visibleFanDirectionKey P e (boundarySidePoint P e (t+d)) u < visibleFanDirectionKey P e (boundarySidePoint P e (t+d)) v) := by
  let spec (uv : Fin n × Fin n) (d : ℝ) :=
    0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt uv.1) → 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt uv.2) →
      ((movingFanComparisonBefore P e t uv.1 uv.2).out = true ↔
        visibleFanDirectionKey P e (boundarySidePoint P e (t-d)) uv.1 <
          visibleFanDirectionKey P e (boundarySidePoint P e (t-d)) uv.2) ∧
      ((movingFanComparison P e t uv.1 uv.2).out = true ↔
        visibleFanDirectionKey P e (boundarySidePoint P e (t+d)) uv.1 <
          visibleFanDirectionKey P e (boundarySidePoint P e (t+d)) uv.2)
  have hEach (uv : Fin n × Fin n) (_ : uv ∈ (Finset.univ : Finset (Fin n × Fin n))) :
      ∃ ε > 0, ∀ d, 0 < d → d < ε → spec uv d := by
    by_cases hPair : 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt uv.1) ∧ 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt uv.2)
    · obtain ⟨ε,hε,hSpec⟩ := symbolicFanComparisons_realize hGP hX hE hPair.1 hPair.2 hLo hHi
      exact ⟨ε,hε,fun d hd hD _ _ => hSpec d hd hD⟩
    · exact ⟨1,zero_lt_one,fun _ _ _ hU hV => (hPair ⟨hU,hV⟩).elim⟩
  obtain ⟨ε,hε,hSpec⟩ := exists_finite_positive_neighborhood Finset.univ spec hEach
  exact ⟨ε,hε,fun d hd hD u v => hSpec d hd hD (u,v) (Finset.mem_univ _)⟩

private theorem geometric_batch_fan_orders (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo hi start upper before after : ℝ}
    (hLo : 0 ≤ lo) (hStart : start ∈ Set.Ioo lo hi) (hUpper : upper ≤ 1)
    (hBefore : before ∈ Set.Ioo lo hi) (hAfter : after ∈ Set.Ioo hi upper)
    {state : SideSweepState n} (hState : SideStateAt trees e start state) {batch : SideWindowBatch n}
    (hBatch : SideBatchReplayPrerequisites trees B e hi batch state)
    (hCover : ∀ v, (trees v).BoundaryVisibilityEvent (boundarySidePoint P e hi) →
      ∃ hit ∈ batch.losses++batch.gains, hit.target = v)
    (hGainsSeen : ∀ hit ∈ batch.gains, Sees R (P.pt hit.target) (boundarySidePoint P e after))
    (hNoBefore : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    (hNoAfter : ∀ v r, r ∈ Set.Ioo hi upper → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    (hLeftCompare : ∀ u v, 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u) → 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt v) →
      ((movingFanComparisonBefore P e hi u v).out = true ↔
        visibleFanDirectionKey P e (boundarySidePoint P e before) u < visibleFanDirectionKey P e (boundarySidePoint P e before) v))
    (hRightCompare : ∀ u v, 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt u) → 0 ≤ orient (P.pt e.1) (P.pt e.2) (P.pt v) →
      ((movingFanComparison P e hi u v).out = true ↔
        visibleFanDirectionKey P e (boundarySidePoint P e after) u < visibleFanDirectionKey P e (boundarySidePoint P e after) v)) :
    SideBatchFanOrders B e hi batch state (visibleFanDirectionKey P e (boundarySidePoint P e before))
      (visibleFanDirectionKey P e (boundarySidePoint P e after))
      (fun u => Sees R (P.pt u) (boundarySidePoint P e start)) (fun u => Sees R (P.pt u) (boundarySidePoint P e after)) := by
  have hHi : hi ∈ Set.Ioo (0 : ℝ) 1 := ⟨hLo.trans_lt (hStart.1.trans hStart.2),hAfter.1.trans (hAfter.2.trans_le hUpper)⟩
  have hStartOpen : start ∈ Set.Ioo (0 : ℝ) 1 := ⟨hLo.trans_lt hStart.1,hStart.2.trans hHi.2⟩
  have hAfterOpen : after ∈ Set.Ioo (0 : ℝ) 1 := ⟨hHi.1.trans hAfter.1,hAfter.2.trans_le hUpper⟩
  have hBeforeOrder := visible_fan_order_stays_sorted trees S hLeft hGP hX he hLo hHi.2.le hStart hBefore state.active.lines
    (fun u hu => (hState.visible u).mp hu) (fun u _ => hNoBefore u) hState.order
  refine ⟨hBeforeOrder,fun u hu => (hState.visible u).mp hu,?_,hGainsSeen,?_,?_,?_,?_⟩
  · intro hit hh
    apply (hState.visible hit.target).mp ((hState.liveParent hit.target).mpr ?_)
    simpa [windowParentBefore,hBatch.loss hit hh] using hBatch.oldParent hit (List.mem_append_left _ hh)
  · intro u v hu hv hNe
    exact visibleFanDirectionKey_ne_off_event (trees u) (trees v) S hLeft hGP hX he hAfterOpen hNe hu hv
      (hNoAfter u after hAfter) (hNoAfter v after hAfter)
  · intro hit hAt hTarget u hu
    simpa [eventFanTest,hAt] using hLeftCompare u hit.target (seen_side_height S hLeft he hStartOpen hu)
      (seen_side_height S hLeft he hStartOpen hTarget)
  · intro hit hAt hTarget u hu
    simpa [eventFanTest,hAt] using hRightCompare u hit.target (seen_side_height S hLeft he hAfterOpen hu)
      (seen_side_height S hLeft he hAfterOpen hTarget)
  · intro rays hSubset hNotLost
    have hOriginal (u : Fin n) (hu : u ∈ rays) := (hState.visible u).mp (hSubset.subset hu)
    have hNo (u : Fin n) (hu : u ∈ rays) (r : ℝ) (hr : r ∈ Set.Ioo lo upper) :
        ¬ (trees u).BoundaryVisibilityEvent (boundarySidePoint P e r) := by
      rcases lt_trichotomy r hi with hLt | hEq | hGt
      · exact hNoBefore u r ⟨hr.1,hLt⟩
      · subst r
        intro hEvent
        obtain ⟨hit,hh,hTarget⟩ := hCover u hEvent
        rcases List.mem_append.mp hh with hl | hg
        · exact hNotLost u hu hit hl hTarget.symm
        · have hParent : state.parents.parent.get hit.target = some hit.blocker := by
            simpa [windowParentBefore,hBatch.gain hit hg] using hBatch.oldParent hit hh
          have hNone := (hState.liveParent u).mp (hSubset.subset hu)
          rw [hTarget,hNone] at hParent
          cases hParent
      · exact hNoAfter u r ⟨hGt,hr.2⟩
    have hStartWide : start ∈ Set.Ioo lo upper := ⟨hStart.1,hStart.2.trans (hAfter.1.trans hAfter.2)⟩
    have hAfterWide : after ∈ Set.Ioo lo upper := ⟨(hStart.1.trans hStart.2).trans hAfter.1,hAfter.2⟩
    refine ⟨visible_fan_order_stays_sorted trees S hLeft hGP hX he hLo hUpper hStartWide hAfterWide rays hOriginal hNo
      (hState.order.sublist hSubset),?_⟩
    intro u hu
    exact (trees u).visible_along_event_free_prefix S hGP he hLo hUpper hStartWide (hOriginal u hu) (hNo u hu)
      after ⟨hAfterWide.1.le,hAfterWide.2.le⟩

theorem applyFirstWindowBatch_verified (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start upper : ℝ} (hLo : 0 ≤ lo) (hStart : start ∈ Set.Ioo lo hi) (hUpper : upper ≤ 1)
    (hRight : hi < upper) {state : SideSweepState n} (hState : SideStateAt trees e start state)
    (hAgenda : SideAgenda.Matches P state.parents e lo state.active.lines state.agenda)
    (hNoBefore : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    (hNoAfter : ∀ v r, r ∈ Set.Ioo hi upper → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    {best : MovingWindowEvent n} (hMin : state.agenda.minimum = some best) (hTime : best.time = hi) :
    let drained := takeSideWindowBatch P B e hi (2*n) state.agenda
    let batch := drained.out
    let result := applySideWindowBatch P B e batch state
    (∃ sample ∈ Set.Ioo hi upper, SideStateAt trees e sample result.out) ∧
    SideAgenda.Matches P result.out.parents e hi result.out.active.lines result.out.agenda ∧
    (batch.losses++batch.gains).Nodup ∧
    (∀ hit ∈ batch.losses++batch.gains, RealizedSideWindow trees e hi hit) ∧
    (∀ v, (trees v).BoundaryVisibilityEvent (boundarySidePoint P e hi) →
      ∃ hit ∈ batch.losses++batch.gains, hit.target = v) ∧
    drained.steps+result.steps ≤ (2344*n.log2+2968)*(batch.losses.length+batch.gains.length)+40 := by
  classical
  let drained := takeSideWindowBatch P B e hi (2*n) state.agenda
  let batch := drained.out
  let result := applySideWindowBatch P B e batch state
  have hHi : hi ∈ Set.Ioo (0 : ℝ) 1 := ⟨hLo.trans_lt (hStart.1.trans hStart.2),hRight.trans_le hUpper⟩
  have hActiveRoot (v : Fin n) (hv : v ∈ state.active.lines) := (hState.liveParent v).mp hv
  have hActiveInfo (v : Fin n) (hv : v ∈ state.active.lines) :
      Sees R (P.pt v) (boundarySidePoint P e start) ∧ state.parents.parent.get v = none :=
    ⟨(hState.visible v).mp hv,hActiveRoot v hv⟩
  obtain ⟨hDistinct,hReal,hCover,hPending⟩ := takeSideWindowBatch_realizes_first_events trees S hLeft B hCompact hOutside
    hGP hX he hLo hHi hStart hState.parents hState.nodup hState.visible hActiveRoot hState.hop hState.order hAgenda hNoBefore hMin hTime
  obtain ⟨_,_,hGain,hLoss,hDrainSteps⟩ := takeSideWindowBatch_verified B e hi (2*n) hAgenda.valid
  obtain ⟨ε,hε,hPhases⟩ := common_phase_displacement hGP hX (S.distinctEndpoints e he) hHi.1 hHi.2
  let nearUpper := min upper (hi+ε/2)
  have hSmallRight : hi < nearUpper := lt_min hRight (lt_add_of_pos_right _ (half_pos hε))
  have hSmallLe : nearUpper ≤ upper := min_le_left _ _
  have hRestricted (v : Fin n) (r : ℝ) (hr : r ∈ Set.Ioo hi nearUpper) := hNoAfter v r ⟨hr.1,hr.2.trans_le hSmallLe⟩
  obtain ⟨after,hAfterNear,hMoved,hStable⟩ := realized_batch_has_semantic_after trees S hLeft B hCompact hOutside hGP hX he
    hLo hStart hSmallRight (hSmallLe.trans hUpper) state.parents.parent.get hState.hop (batch.losses++batch.gains)
    (fun hit hh => ⟨(hReal hit hh).distinct,(hReal hit hh).hit,(hReal hit hh).targetSeesBlocker,(hReal hit hh).blockerSeesEvent⟩)
    hCover hNoBefore hRestricted
  have hAfter : after ∈ Set.Ioo hi upper := ⟨hAfterNear.1,hAfterNear.2.trans_le hSmallLe⟩
  have hReps (j : ℕ) (hj : j < 2^(sideAgendaDepth n)) (hit : MovingWindowEvent n)
      (hRead : state.agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) (hAt : hit.time = hi) :=
    side_agenda_locates_first_batch_slot trees S hLeft B hCompact hOutside hGP hX he hLo hHi.2 hStart hState.parents
      hState.nodup hActiveInfo hState.hop hState.order hAgenda hNoBefore hj hRead hAt
  obtain ⟨_,hReadLoss,_,_⟩ := takeSideWindowBatch_captured_from_slot B e hi (2*n) hAgenda.valid hReps
  have hPrerequisites : SideBatchReplayPrerequisites trees B e hi batch state :=
    ⟨hDistinct,hReal,fun hit hh => (hLoss hit hh).2,fun hit hh => (hGain hit hh).2,
      fun hit hh => (hMoved hit hh).1,
      fun hit hh => lossSlotNeighbors_of_read hX hLo ((hStart.1.trans hStart.2).trans hHi.2) hState.nodup hAgenda
        (hReadLoss hit hh),hPending⟩
  let dLeft := min ε (hi-lo)/2
  let before := hi-dLeft
  have hPositiveLeft : 0 < min ε (hi-lo) := lt_min hε (sub_pos.mpr (hStart.1.trans hStart.2))
  have hDL : 0 < dLeft := half_pos hPositiveLeft
  have hDLsmall : dLeft < ε := (half_lt_self hPositiveLeft).trans_le (min_le_left _ _)
  have hDLrange : dLeft < hi-lo := (half_lt_self hPositiveLeft).trans_le (min_le_right _ _)
  have hBefore : before ∈ Set.Ioo lo hi := ⟨by dsimp [before]; linarith,sub_lt_self _ hDL⟩
  have hAfterOffset : after-hi < ε := by
    have hNear : after < hi+ε/2 := hAfterNear.2.trans_le (min_le_right _ _)
    linarith
  have hGainsSeen (hit : MovingWindowEvent n) (hh : hit ∈ batch.gains) :
      Sees R (P.pt hit.target) (boundarySidePoint P e after) :=
    (hMoved hit (List.mem_append_right _ hh)).2.1.mpr (hPrerequisites.gain hit hh)
  have hOrders := geometric_batch_fan_orders trees S hLeft B hGP hX he hLo hStart hUpper hBefore hAfter hState
    hPrerequisites hCover hGainsSeen hNoBefore hNoAfter
    (fun u v hu hv => (hPhases dLeft hDL hDLsmall u v hu hv).1)
    (fun u v hu hv => by simpa only [show hi+(after-hi) = after by ring] using
      (hPhases (after-hi) (sub_pos.mpr hAfter.1) hAfterOffset u v hu hv).2)
  obtain ⟨hParents,hFan,hOrder,hLive,hNewAgenda,hChanged,hUnchanged,hApplySteps⟩ := applySideWindowBatch_verified_replay
    trees B e hGP hX hi batch hState.parents hState.fan hState.liveParent hPrerequisites _ _ _ _ hOrders
  refine ⟨⟨after,hAfter,⟨hParents,hFan,hOrder,?_,hLive,?_⟩⟩,hNewAgenda,hDistinct,hReal,hCover,?_⟩
  · intro u
    rw [hLive u]
    by_cases hHit : ∃ event ∈ batch.losses++batch.gains, event.target = u
    · obtain ⟨hit,hh,rfl⟩ := hHit
      rw [hChanged hit hh,(hMoved hit hh).2.1]
      cases hDecision : (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out <;> simp [windowParentAfter,hDecision]
    · have hNoHit : ∀ hit ∈ batch.losses++batch.gains, hit.target ≠ u := fun hit hh he => hHit ⟨hit,hh,he⟩
      rw [hUnchanged u (fun hit hh => (hNoHit hit hh).symm),(hStable u hNoHit).1,← hState.visible u, hState.liveParent u]
  · intro u
    by_cases hHit : ∃ event ∈ batch.losses++batch.gains, event.target = u
    · obtain ⟨hit,hh,rfl⟩ := hHit
      change ∃ w, (trees hit.target).IsAnchor w (boundarySidePoint P e after) ∧
        (trees hit.target).anchorHop w = result.out.parents.parent.get hit.target
      rw [hChanged hit hh]
      exact (hMoved hit hh).2.2
    · have hNoHit : ∀ hit ∈ batch.losses++batch.gains, hit.target ≠ u := fun hit hh he => hHit ⟨hit,hh,he⟩
      rw [hUnchanged u (fun hit hh => (hNoHit hit hh).symm)]
      exact (hStable u hNoHit).2
  · change drained.steps+result.steps ≤ _
    change drained.steps ≤ (40*n.log2+260)*(batch.gains.length+batch.losses.length)+16 at hDrainSteps
    change result.steps ≤ _ at hApplySteps
    calc
      _ ≤ (40*n.log2+260)*(batch.losses.length+batch.gains.length)+16+
          ((2304*n.log2+2708)*(batch.losses.length+batch.gains.length)+24) := by
        rw [Nat.add_comm batch.gains.length batch.losses.length] at hDrainSteps
        exact Nat.add_le_add hDrainSteps hApplySteps
      _ = _ := by ring

end

end ConvexLean.PolygonVisibility.ParentJournal
