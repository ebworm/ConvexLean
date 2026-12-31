import ConvexLean.AreaUpperAssembledReplay
import ConvexLean.AreaUpperPhysicalObservation

/-! Read an actual output row at an ordinary query after its first
marker. The returned piece has the exact weak feasible slice and
the incident labels inherited from the geometric observation. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

set_option maxHeartbeats 700000 in
theorem assembledUpperRows_after_touch {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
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
    (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift i) witness) (y x : ℝ)
    (hOpt : ∀ w ∈ lift '' (↑(L ∪ R) : Set (Fin n)), value (x, y) w ≤ value (x, y) (lift i)) :
    let switches := seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments
    let tape := (prepareUpperMergeTape leftCaps rightCaps switches.out).out
    (∀ m ∈ tape, m.ordinate ≠ y) → (∃ m ∈ tape, m.ordinate ≤ y ∧ m.job.mentions i) →
    let result := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out
    ∃ p, (advanceBoundary y (result.rows.getD i.val (emptyBoundaryCursor _)).remaining).out.head? = some p ∧
      BoundarySlice lift (lift '' (↑(L ∪ R) : Set (Fin n))) i p y := by
  let switches := seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches.out).out
  let caps := (mergeUpperMarkers leftCaps rightCaps).out
  let result := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out
  have hSwitchOrd := (seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right).1
  obtain ⟨hTapeOrd, hMember, _, _⟩ := prepareUpperMergeTape_verified leftCaps rightCaps switches.out hCapLeft.sorted
    hCapRight.sorted hSwitchOrd
  obtain ⟨hCapsOrd, hCapsMem, _, _⟩ := mergeUpperMarkers_verified leftCaps rightCaps hCapLeft.sorted hCapRight.sorted
  have hCaps (m : UpperMergeMarker n) (hm : m ∈ caps) : m.job.isSeam = false := by
    rcases (hCapsMem m).mp hm with hm | hm
    · obtain ⟨owner, _, hJob⟩ := hCapLeft.owners m hm
      simp [hJob, UpperMergeJob.isSeam]
    · obtain ⟨owner, _, hJob⟩ := hCapRight.owners m hm
      simp [hJob, UpperMergeJob.isSeam]
  dsimp only
  intro hy hSeen
  rcases upperTape_owner_window tape i y hTapeOrd hy with hNever | hFound
  · obtain ⟨upper, hu, hNever⟩ := hNever
    obtain ⟨m, hm, hTime, hMentions⟩ := hSeen
    exact (hNever m hm (hTime.trans_lt hu) hMentions).elim
  obtain ⟨before, marker, quiet, after, upper, hTape, hLo, hHi, hMark, hBefore, hQuiet, hAfter, hGap⟩ := hFound
  let outgoing := marker.job.outgoingPair (logicalOutgoingPair before (seam.seed.left, seam.seed.right))
  have hTapeSplit : (mergeUpperMarkers switches.out caps).out = (before ++ [marker]) ++ (quiet ++ after) := by
    change tape = _
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hTape
  have hNear := physicalUpperMarker_pair_near lift seam hChain last hLast hEnd caps before (quiet ++ after) marker
    hCaps hCapsOrd hTapeSplit
  have hStrip := fullUpperBridge_markerStrip lift hX sites L R hSet hSep seam hChain last hLast hEnd hValid hTurn
    i outgoing.1 outgoing.2 marker.ordinate upper (hLo.trans hHi) (fun m hm hY => hGap m ((hMember m).mpr (Or.inr (Or.inr hm))) hY)
    hNear
  have hNoLeft (t : ℝ) (ht : t ∈ Set.Ioo marker.ordinate upper) :
      (⟨t, .childCap i⟩ : UpperMergeMarker n) ∉ leftCaps := by
    intro hMem
    exact hGap _ ((hMember _).mpr (Or.inl hMem)) ht rfl
  have hNoRight (t : ℝ) (ht : t ∈ Set.Ioo marker.ordinate upper) :
      (⟨t, .childCap i⟩ : UpperMergeMarker n) ∉ rightCaps := by
    intro hMem
    exact hGap _ ((hMember _).mpr (Or.inr (Or.inl hMem))) ht rfl
  have hObservation := upperRowObservation_on_window lift hX L R hSep isLeft hLeft hRight rows leftCaps rightCaps
    hClosedLeft hClosedRight hCapLeft hCapRight (fullUpperBridgeAt lift seam) i outgoing.1 outgoing.2 marker.ordinate upper
    (hLo.trans hHi) hStrip hi hNoLeft hNoRight witness hWitness y ⟨hLo, hHi⟩
  cases hPick : upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate with
  | none =>
    rw [hPick] at hObservation
    exact (hObservation x hOpt).elim
  | some picked =>
    rw [hPick] at hObservation
    have hPiece : BoundarySlice lift (lift '' (↑(L ∪ R) : Set (Fin n))) i picked y := hObservation
    have hp := ((hPiece.exactAt x).mpr hOpt).1
    have hOrder : ((before ++ marker :: quiet) ++ after).Pairwise (fun a b => a.ordinate ≤ b.ordinate) := hTape ▸ hTapeOrd
    obtain ⟨p, hRead, hSame⟩ := logicalUpperRow_read_touch_chronology lift isLeft rows i before quiet after marker
      seam.seed.left seam.seed.right y hMark hQuiet hAfter hOrder hBefore picked hPick
    have hRow := assembleUpperRows_lookup lift isLeft rows hRows leftCaps rightCaps seam tape rfl hTapeOrd i
    rw [hTape] at hRow
    have hHead : (advanceBoundary y (result.rows.getD i.val (emptyBoundaryCursor _)).remaining).out.head? = some p := by
      rw [hRow]
      exact hRead
    have hCursor : (boundaryCursorAt result.rows y i).remaining.head? = some p := by
      let row := result.rows.getD i.val (emptyBoundaryCursor _)
      have hRemain : (boundaryCursorAt result.rows y i).remaining = (advanceBoundary y row.remaining).out :=
        (advanceBoundaryWithPrevious_remaining y row.remaining row.previous).1
      rwa [hRemain]
    exact ⟨p, hHead, hPiece.transfer_bounds lift _ i picked p y hSame hp (boundaryCursorAt_head_end result.rows i y p hCursor)⟩

end ConvexLean.AreaEnvelope
