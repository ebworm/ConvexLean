import ConvexLean.AreaUpperSampleReplay

/-! Every piece in the actual assembled directory contains an ordinary
strict support sample between its predecessor cap and its own cap. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

def UpperOrdinaryStrictSample {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (tape : List (UpperMergeMarker n)) (i : Fin n) (y : ℝ) : Prop :=
  (∀ m ∈ tape, m.ordinate ≠ y) ∧ ∃ x, StrictSupport (lift '' (block : Set (Fin n))) (lift i) (x, y)

set_option maxHeartbeats 900000 in
theorem assembledUpperRows_samples {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (hTurn : ∀ a b w, a ∈ L → b ∈ R → w ∈ L ∪ R → w ≠ a → w ≠ b → orient (lift a).1 (lift b).1 (lift w).1 ≠ 0)
    (isLeft : Fin n → Bool) (hLeft : ∀ i ∈ L, isLeft i = true) (hRight : ∀ i ∈ R, isLeft i = false)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (leftCaps rightCaps : List (UpperMergeMarker n))
    (hClosedLeft : ClosedUpperBoundaryDirectory lift L rows) (hClosedRight : ClosedUpperBoundaryDirectory lift R rows)
    (hCapLeft : UpperChildCapTape lift L rows leftCaps) (hCapRight : UpperChildCapTape lift R rows rightCaps)
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate) (last : BridgeSegment n)
    (hLast : seam.sweep.segments.getLast? = some last) (hEnd : last.top = none)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift seam t)))
    (i : Fin n) (hi : i ∈ L ∪ R) (witness : Point)
    (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift i) witness) :
    let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
    let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
    let result := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out
    UpperReversedSamples (UpperOrdinaryStrictSample lift (L ∪ R) tape i) (result.rows.getD i.val (emptyBoundaryCursor _)).remaining.reverse := by
  let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
  let caps := (mergeUpperMarkers leftCaps rightCaps).out
  let good := UpperOrdinaryStrictSample lift (L ∪ R) tape i
  let S := lift '' (↑(L ∪ R) : Set (Fin n))
  have hSwitchOrd := (seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right).1
  obtain ⟨hTapeOrd, hMember, _, _⟩ := prepareUpperMergeTape_verified leftCaps rightCaps switches hCapLeft.sorted
    hCapRight.sorted hSwitchOrd
  obtain ⟨hCapsOrd, hCapsMem, _, _⟩ := mergeUpperMarkers_verified leftCaps rightCaps hCapLeft.sorted hCapRight.sorted
  have hCaps (m : UpperMergeMarker n) (hm : m ∈ caps) : m.job.isSeam = false := by
    rcases (hCapsMem m).mp hm with hm | hm
    · obtain ⟨owner, _, hJob⟩ := hCapLeft.owners m hm
      simp [hJob, UpperMergeJob.isSeam]
    · obtain ⟨owner, _, hJob⟩ := hCapRight.owners m hm
      simp [hJob, UpperMergeJob.isSeam]
  have hSlope : Set.InjOn (fun w : Lift => w.1.1) S := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ he
    exact congrArg lift (hX.injective he)
  have hInSites : lift i ∈ S := ⟨i, hi, rfl⟩
  have hInitial : (initialUpperObservation lift isLeft rows seam.seed.left seam.seed.right i).isSome = true →
      ∀ upper, ∃ y < upper, good y := by
    intro hPresent upper
    obtain ⟨lo, hlo, hClear⟩ := upperTape_clear_left tape upper hTapeOrd
    have hNone (m : UpperMergeMarker n) (hm : m ∈ tape) (ht : m.ordinate < lo) : False := ht.not_ge (hClear m hm)
    cases hPick : initialUpperObservation lift isLeft rows seam.seed.left seam.seed.right i with
    | none => simp [hPick] at hPresent
    | some p =>
      have hExact (y : ℝ) (hy : y < lo) : BoundarySlice lift S i p y := by
        have hAt := initialUpperObservation_on_window lift hX sites L R hSet hSep hTurn isLeft hLeft hRight rows leftCaps rightCaps
          hClosedLeft hClosedRight hCapLeft hCapRight seam hChain last hLast hEnd hValid i hi witness hWitness lo y hy
          (fun m hm ht => (hNone m ((hMember m).mpr (Or.inr (Or.inr hm))) ht).elim)
          (fun t ht hm => hNone _ ((hMember _).mpr (Or.inl hm)) ht)
          (fun t ht hm => hNone _ ((hMember _).mpr (Or.inr (Or.inl hm))) ht)
        rwa [hPick] at hAt
      have hWidth := initialUpperObservation_some_width lift isLeft rows seam.seed.left seam.seed.right i p hPick
      obtain ⟨t, ht, hStrict⟩ := upperObservation_strict_negative lift S i hInSites hSlope p lo hWidth hExact
      exact ⟨t, ht.trans_le hlo, fun m hm he => hNone m hm (he.symm ▸ ht), hStrict⟩
  have hNear (before : List (UpperMergeMarker n)) (marker : UpperMergeMarker n) (after : List (UpperMergeMarker n))
      (hTape : tape = (before ++ [marker]) ++ after) (_ : marker.job.mentions i) :
      let outgoing := marker.job.outgoingPair (logicalOutgoingPair before (seam.seed.left, seam.seed.right))
      (upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate).isSome = true →
      ∀ upper > marker.ordinate, ∃ y ∈ Set.Ioo marker.ordinate upper, good y := by
    dsimp only
    intro hPresent upper hUpper
    let outgoing := marker.job.outgoingPair (logicalOutgoingPair before (seam.seed.left, seam.seed.right))
    obtain ⟨stop, hStop, hClear⟩ := upperTape_clear_right tape marker.ordinate hTapeOrd
    let limit := min stop upper
    have hLimit : marker.ordinate < limit := lt_min hStop hUpper
    have hNone (m : UpperMergeMarker n) (hm : m ∈ tape) (ht : m.ordinate ∈ Set.Ioo marker.ordinate limit) : False :=
      hClear m hm ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hTapeSplit : (mergeUpperMarkers switches caps).out = (before ++ [marker]) ++ after := hTape
    have hFixed := physicalUpperMarker_pair_near lift seam hChain last hLast hEnd caps before after marker hCaps hCapsOrd hTapeSplit
    have hStrip := fullUpperBridge_markerStrip lift hX sites L R hSet hSep seam hChain last hLast hEnd hValid hTurn
      i outgoing.1 outgoing.2 marker.ordinate limit hLimit
      (fun m hm ht => (hNone m ((hMember m).mpr (Or.inr (Or.inr hm))) ht).elim) hFixed
    have hAt := upperRowObservation_on_window lift hX L R hSep isLeft hLeft hRight rows leftCaps rightCaps
      hClosedLeft hClosedRight hCapLeft hCapRight (fullUpperBridgeAt lift seam) i outgoing.1 outgoing.2 marker.ordinate limit
      hLimit hStrip hi (fun t ht hm => hNone _ ((hMember _).mpr (Or.inl hm)) ht)
      (fun t ht hm => hNone _ ((hMember _).mpr (Or.inr (Or.inl hm))) ht) witness hWitness
    cases hPick : upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate with
    | none => simp [outgoing, hPick] at hPresent
    | some p =>
      rw [hPick] at hAt
      obtain ⟨hWidth, hPassed⟩ := upperRowObservation_some_widthEnd lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate p hPick
      obtain ⟨t, ht, hStrict⟩ := upperObservation_strict_near lift S i hInSites hSlope p marker.ordinate limit
        hLimit hPassed hWidth hAt
      exact ⟨t, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, fun m hm he => hNone m hm (he.symm ▸ ht), hStrict⟩
  have hSamples := initialLogicalUpperRow_samples lift isLeft rows i tape seam.seed.left seam.seed.right good hTapeOrd hInitial hNear
  have hRow := assembleUpperRows_lookup lift isLeft rows hRows leftCaps rightCaps seam tape rfl hTapeOrd i
  dsimp only
  rw [hRow]
  exact hSamples

end ConvexLean.AreaEnvelope
