import ConvexLean.PolygonFunnelBatchReplay

/-! Apply the losses in the old ray order, then the gains in the new
ray order. The transition repairs every drained agenda slot. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem windowRemovals_iff_clears {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (batch : SideWindowBatch n)
    (hLoss : ∀ event ∈ batch.losses, (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out = false)
    (hGain : ∀ event ∈ batch.gains, (windowVisibilityAfter B event.target event.blocker (P.pt e.2)).out = true)
    (j : ℕ) : windowRemovals P B e (batch.losses++batch.gains) j ↔ batch.clears P e j := by
  constructor
  · rintro ⟨hit,hh,hSlot⟩
    rcases List.mem_append.mp hh with h | h
    · exact Or.inr ⟨hit,h,by simpa only [hLoss hit h] using hSlot⟩
    · exact Or.inl ⟨hit,h,by simpa only [hGain hit h] using hSlot⟩
  · rintro (⟨hit,hh,hSlot⟩ | ⟨hit,hh,hSlot⟩)
    · exact ⟨hit,List.mem_append_right _ hh,by simpa only [hGain hit hh] using hSlot⟩
    · exact ⟨hit,List.mem_append_left _ hh,by simpa only [hLoss hit hh] using hSlot⟩

structure SideBatchReplayPrerequisites (trees : ∀ v : Fin n, RootPaths P R v) {S : PolygonSides P R}
    (B : S.CyclicBoundary) (e : Fin n × Fin n) (time : ℝ) (batch : SideWindowBatch n) (state : SideSweepState n) : Prop where
  distinct : (batch.losses++batch.gains).Nodup
  realized : ∀ hit ∈ batch.losses++batch.gains, RealizedSideWindow trees e time hit
  loss : ∀ hit ∈ batch.losses, (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out = false
  gain : ∀ hit ∈ batch.gains, (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out = true
  oldParent : ∀ hit ∈ batch.losses++batch.gains, state.parents.parent.get hit.target = windowParentBefore B e hit
  lossNeighbors : ∀ hit ∈ batch.losses, LossSlotNeighbors P e hit state.active.lines
  agenda : SideAgenda.MatchesOutside P state.parents e time state.active.lines batch.remaining (batch.clears P e)

structure SideBatchFanOrders {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n) (time : ℝ)
    (batch : SideWindowBatch n) (state : SideSweepState n) (before after : Fin n → ℕ ×ₗ ℝ)
    (leftEligible rightEligible : Fin n → Prop) : Prop where
  oldOrder : state.active.lines.Pairwise fun u v => before u < before v
  oldEligible : ∀ u ∈ state.active.lines, leftEligible u
  lossEligible : ∀ hit ∈ batch.losses, leftEligible hit.target
  gainEligible : ∀ hit ∈ batch.gains, rightEligible hit.target
  afterDistinct : ∀ u v, rightEligible u → rightEligible v → u ≠ v → after u ≠ after v
  compareBefore : ∀ hit : MovingWindowEvent n, hit.time = time → leftEligible hit.target →
    ∀ u, leftEligible u → (eventFanTest P e hit false u = true ↔ before u < before hit.target)
  compareAfter : ∀ hit : MovingWindowEvent n, hit.time = time → rightEligible hit.target →
    ∀ u, rightEligible u → (eventFanTest P e hit true u = true ↔ after u < after hit.target)
  transfer : ∀ rays : List (Fin n), rays.Sublist state.active.lines →
    (∀ u ∈ rays, ∀ hit ∈ batch.losses, u ≠ hit.target) →
    (rays.Pairwise fun u v => after u < after v) ∧ ∀ u ∈ rays, rightEligible u

theorem applySideWindowBatch_verified_replay (trees : ∀ v : Fin n, RootPaths P R v)
    {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (time : ℝ) (batch : SideWindowBatch n) {state : SideSweepState n}
    (hParents : state.parents.Valid P) (hFan : BalancedStatus.Balanced P state.active)
    (hLive : ∀ u, u ∈ state.active.lines ↔ state.parents.parent.get u = none)
    (hBatch : SideBatchReplayPrerequisites trees B e time batch state)
    (before after : Fin n → ℕ ×ₗ ℝ) (leftEligible rightEligible : Fin n → Prop)
    (hOrders : SideBatchFanOrders B e time batch state before after leftEligible rightEligible) :
    let result := applySideWindowBatch P B e batch state
    result.out.parents.Valid P ∧ BalancedStatus.Balanced P result.out.active ∧
    result.out.active.lines.Pairwise (fun u v => after u < after v) ∧
    (∀ u, u ∈ result.out.active.lines ↔ result.out.parents.parent.get u = none) ∧
    SideAgenda.Matches P result.out.parents e time result.out.active.lines result.out.agenda ∧
    (∀ hit ∈ batch.losses++batch.gains, result.out.parents.parent.get hit.target = windowParentAfter B e hit) ∧
    (∀ u, (∀ hit ∈ batch.losses++batch.gains, u ≠ hit.target) →
      result.out.parents.parent.get u = state.parents.parent.get u) ∧
    result.steps ≤ (2304*n.log2+2708)*(batch.losses.length+batch.gains.length)+24 := by
  let drained : SideSweepState n := {state with agenda := batch.remaining}
  let losses := applySideWindowList P B e batch.losses drained
  let gains := applySideWindowList P B e batch.gains losses.out
  have hSeparate (u : MovingWindowEvent n) (hu : u ∈ batch.losses++batch.gains)
      (v : MovingWindowEvent n) (hv : v ∈ batch.losses++batch.gains) (hne : u ≠ v) :
      u.target ≠ v.target ∧ u.target ≠ v.blocker := by
    obtain ⟨hTarget,hBlocker,_,_⟩ := RealizedSideWindow.disjoint trees hGP hX hne (hBatch.realized u hu) (hBatch.realized v hv)
    exact ⟨hTarget,hBlocker⟩
  have hInitial : SideReplayInvariant P B e time before leftEligible drained (batch.losses++batch.gains) :=
    ⟨hParents,hFan,hOrders.oldOrder,hOrders.oldEligible,hLive,
      hBatch.agenda.weaken (fun j => (windowRemovals_iff_clears B e batch hBatch.loss hBatch.gain j).mpr),hBatch.oldParent⟩
  have hLossBatch : SideReplayBatch B e time false leftEligible batch.losses batch.gains :=
    ⟨hBatch.distinct,fun hit hh => (hBatch.realized hit hh).atTime,fun hit hh => (hBatch.realized hit hh).distinct,
      hSeparate,hBatch.loss,hOrders.lossEligible⟩
  obtain ⟨hLoss, hLossRow, hLossUnchanged, hLossSubset, hLossCost⟩ :=
    applySideWindowList_verified_phase B e hGP hX time false before leftEligible
      (fun hFalse => Bool.noConfusion hFalse) hOrders.compareBefore batch.losses batch.gains hLossBatch hInitial
      (fun _ => hBatch.lossNeighbors)
  have hLoseInactive (u : Fin n) (hu : u ∈ losses.out.active.lines) (hit : MovingWindowEvent n) (hh : hit ∈ batch.losses) :
      u ≠ hit.target := by
    intro he
    subst u
    have hSome : losses.out.parents.parent.get hit.target = some hit.blocker := by
      simpa [windowParentAfter,hBatch.loss hit hh] using hLossRow hit hh
    have hNone := (hLoss.activeParent hit.target).mp hu
    rw [hSome] at hNone
    cases hNone
  obtain ⟨hSwitched,hEligible⟩ := hOrders.transfer losses.out.active.lines (hLossSubset rfl) hLoseInactive
  have hGainsInitial : SideReplayInvariant P B e time after rightEligible losses.out (batch.gains++[]) :=
    ⟨hLoss.parents,hLoss.fan,hSwitched,hEligible,hLoss.activeParent,
      by simpa only [List.append_nil] using hLoss.agenda,by simpa only [List.append_nil] using hLoss.pendingParent⟩
  have hGainNodup := (List.nodup_append.mp hBatch.distinct).2.1
  have hGainBatch : SideReplayBatch B e time true rightEligible batch.gains [] := by
    refine ⟨by simpa using hGainNodup,?_,?_,?_,hBatch.gain,hOrders.gainEligible⟩
    · intro hit hh
      exact (hBatch.realized hit (List.mem_append_right _ (by simpa only [List.append_nil] using hh))).atTime
    · intro hit hh
      exact (hBatch.realized hit (List.mem_append_right _ (by simpa only [List.append_nil] using hh))).distinct
    · intro u hu v hv
      exact hSeparate u (List.mem_append_right _ (by simpa only [List.append_nil] using hu))
        v (List.mem_append_right _ (by simpa only [List.append_nil] using hv))
  obtain ⟨hGain,hGainRow,hGainUnchanged,_,hGainCost⟩ := applySideWindowList_verified_phase B e hGP hX time true after
    rightEligible (fun _ => hOrders.afterDistinct) hOrders.compareAfter batch.gains [] hGainBatch hGainsInitial
    (fun hTrue => Bool.noConfusion hTrue)
  refine ⟨hGain.parents,hGain.fan,hGain.order,hGain.activeParent,hGain.agenda.matches ?_,?_,?_,?_⟩
  · intro j
    simp [windowRemovals]
  · intro hit hh
    rcases List.mem_append.mp hh with hl | hg
    · have hDistinct : ∀ u ∈ batch.gains, hit.target ≠ u.target := by
        intro u hu
        have hNe : hit ≠ u := (List.nodup_append.mp hBatch.distinct).2.2 hit hl u hu
        exact (hSeparate hit (List.mem_append_left _ hl) u (List.mem_append_right _ hu) hNe).1
      exact (hGainUnchanged hit.target hDistinct).trans (hLossRow hit hl)
    · exact hGainRow hit hg
  · intro u hu
    exact (hGainUnchanged u (fun hit hh => hu hit (List.mem_append_right _ hh))).trans
      (hLossUnchanged u (fun hit hh => hu hit (List.mem_append_left _ hh)))
  · change losses.steps+gains.steps+8 ≤ _
    change losses.steps ≤ _ at hLossCost
    change gains.steps ≤ _ at hGainCost
    rw [Nat.mul_add]
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal
