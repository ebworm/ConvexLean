import ConvexLean.AreaUpperPhysicalSamples
import ConvexLean.AreaUpperInactiveObservation

/-! If a site has no strict upper support, every physical observation
is empty and the finalized row has no stored pieces. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

private theorem boundaryCursor_head_end_near {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n)
    (start : ℝ) (p : BoundaryPiece (Fin n)) (hRead : (boundaryCursorAt rows start i).remaining.head? = some p) :
    ∃ radius > 0, ∀ y ∈ Set.Ioo start (start + radius), WithinEnd p.endsAt y := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  have hRemain : (boundaryCursorAt rows start i).remaining = (advanceBoundary start row.remaining).out :=
    (advanceBoundaryWithPrevious_remaining start row.remaining row.previous).1
  have hPassed := (advanceBoundary_spec start row.remaining).2.1 p (hRemain ▸ hRead)
  cases he : p.endsAt with
  | none => exact ⟨1, zero_lt_one, by simp [WithinEnd]⟩
  | some cap =>
    have hCap : start < cap := lt_of_not_ge (by simpa [BoundaryPiece.passed, he] using hPassed)
    refine ⟨cap - start, sub_pos.mpr hCap, fun y hy => ?_⟩
    simpa [WithinEnd, he] using (show y ≤ cap by linarith only [hy.2])

theorem upperRowObservation_rejected_of_noStrict {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (isLeft : Fin n → Bool) (hLeft : ∀ i ∈ L, isLeft i = true) (hRight : ∀ i ∈ R, isLeft i = false)
    (rows : Array (BoundaryCursorData (Fin n))) (hClosedLeft : ClosedUpperBoundaryDirectory lift L rows)
    (hClosedRight : ClosedUpperBoundaryDirectory lift R rows) (left right owner : Fin n) (hl : left ∈ L) (hr : right ∈ R)
    (hi : owner ∈ L ∪ R) (lo radius : ℝ) (hRadius : 0 < radius)
    (hSeam : ∀ y ∈ Set.Ioo lo (lo + radius), upperPairAt lift (L ∪ R) left right y)
    (hNo : ∀ q : Point, ¬ StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) q) :
    upperRowObservation lift isLeft rows left right owner lo = none := by
  cases hp : (boundaryCursorAt rows lo owner).remaining.head? with
  | none => simp [upperRowObservation, chooseUpperRowAfter, hp]
  | some p =>
    obtain ⟨endRadius, hEndRadius, hEnd⟩ := boundaryCursor_head_end_near rows owner lo p hp
    let width := min radius endRadius
    have hWidth : 0 < width := lt_min hRadius hEndRadius
    have hSeam' (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + width)) : upperPairAt lift (L ∪ R) left right y :=
      hSeam y ⟨hy.1, hy.2.trans_le (by dsimp [width]; linarith only [min_le_left radius endRadius])⟩
    have hEnd' (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + width)) : WithinEnd p.endsAt y :=
      hEnd y ⟨hy.1, hy.2.trans_le (by dsimp [width]; linarith only [min_le_right radius endRadius])⟩
    rcases Finset.mem_union.mp hi with hOL | hOR
    · have hChild (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + width)) : WithinEnd p.endsAt y ∧
          BoundarySlice lift (lift '' (L : Set (Fin n))) owner p y :=
        ⟨hEnd' y hy, hClosedLeft.closed owner hOL lo p hp y hy.1.le (hEnd' y hy)⟩
      simpa only [upperRowObservation, chooseUpperRowAfter, hp, hLeft owner hOL, ite_true] using
        rejectLeftMarkerWrite lift hX L R hSep left right owner hl hr hOL p lo width hWidth hChild hSeam' (fun y _ x => hNo (x, y))
    · have hChild (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + width)) : WithinEnd p.endsAt y ∧
          BoundarySlice lift (lift '' (R : Set (Fin n))) owner p y :=
        ⟨hEnd' y hy, hClosedRight.closed owner hOR lo p hp y hy.1.le (hEnd' y hy)⟩
      simpa only [upperRowObservation, chooseUpperRowAfter, hp, hRight owner hOR, Bool.false_eq_true, ite_false] using
        rejectRightMarkerWrite lift hX L R hSep left right owner hl hr hOR p lo width hWidth hChild hSeam' (fun y _ x => hNo (x, y))

private theorem fullUpper_valid_constant_pair {n : Nat} (lift : Fin n → Lift) (sites : List (Fin n)) (L R : Finset (Fin n))
    (hSet : sites.toFinset = L ∪ R) (run : FullUpperSweep n)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift run t)))
    (left right : Fin n) (lo radius : ℝ) (hRadius : 0 < radius)
    (hPair : ∀ y ∈ Set.Ioo lo (lo + radius), ((fullUpperBridgeAt lift run y).left, (fullUpperBridgeAt lift run y).right) = (left, right)) :
    left ∈ L ∧ right ∈ R ∧ ∀ y ∈ Set.Ioo lo (lo + radius), upperPairAt lift (L ∪ R) left right y := by
  have hAt (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + radius)) :
      left ∈ L ∧ right ∈ R ∧ upperPairAt lift (L ∪ R) left right y := by
    obtain ⟨hl, hr, _, hMax⟩ := hValid y
    have hL : (fullUpperBridgeAt lift run y).left = left := congrArg Prod.fst (hPair y hy)
    have hR : (fullUpperBridgeAt lift run y).right = right := congrArg Prod.snd (hPair y hy)
    rw [fullUpperBridgeAt_line, hL, hR] at hMax
    exact ⟨hL ▸ hl, hR ▸ hr, fun w hw => hMax w (List.mem_toFinset.mp (hSet.symm ▸ hw))⟩
  obtain ⟨hl, hr, _⟩ := hAt (lo + radius / 2) ⟨by linarith, by linarith⟩
  exact ⟨hl, hr, fun y hy => (hAt y hy).2.2⟩

theorem logicalUpperRow_all_empty {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (tape : List (UpperMergeMarker n)) (initial : Fin n × Fin n)
    (hNone : ∀ before marker after, tape = (before ++ [marker]) ++ after →
      let outgoing := marker.job.outgoingPair (logicalOutgoingPair before initial)
      upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate = none) :
    logicalUpperRow lift isLeft rows i tape initial (emptyUpperMergedRow n) = emptyUpperMergedRow n := by
  induction tape generalizing initial with
  | nil => rfl
  | cons marker tail ih =>
    let next := marker.job.outgoingPair initial
    have hEmpty : upperRowObservation lift isLeft rows next.1 next.2 i marker.ordinate = none := hNone [] marker tail rfl
    have hNext (before : List (UpperMergeMarker n)) (m : UpperMergeMarker n) (after : List (UpperMergeMarker n))
        (hTape : tail = (before ++ [m]) ++ after) :
        let pair := m.job.outgoingPair (logicalOutgoingPair before next)
        upperRowObservation lift isLeft rows pair.1 pair.2 i m.ordinate = none :=
      hNone (marker :: before) m after (congrArg (List.cons marker) hTape)
    have hIf : (if marker.job.mentions i then (appendUpperMergedRow (emptyUpperMergedRow n) marker.ordinate none).out.1
        else emptyUpperMergedRow n) = emptyUpperMergedRow n := by split <;> rfl
    change logicalUpperRow lift isLeft rows i tail next
      (if marker.job.mentions i then (appendUpperMergedRow (emptyUpperMergedRow n) marker.ordinate
        (upperRowObservation lift isLeft rows next.1 next.2 i marker.ordinate)).out.1 else emptyUpperMergedRow n) = _
    rw [hEmpty, hIf]
    exact ih next hNext

set_option maxHeartbeats 750000 in
theorem assembledUpperRows_inactive_empty {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (isLeft : Fin n → Bool) (hLeft : ∀ i ∈ L, isLeft i = true) (hRight : ∀ i ∈ R, isLeft i = false)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (leftCaps rightCaps : List (UpperMergeMarker n))
    (hClosedLeft : ClosedUpperBoundaryDirectory lift L rows) (hClosedRight : ClosedUpperBoundaryDirectory lift R rows)
    (hCapLeft : UpperChildCapTape lift L rows leftCaps) (hCapRight : UpperChildCapTape lift R rows rightCaps)
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate) (last : BridgeSegment n)
    (hLast : seam.sweep.segments.getLast? = some last) (hEnd : last.top = none)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift seam t)))
    (i : Fin n) (hi : i ∈ L ∪ R)
    (hNo : ∀ q : Point, ¬ StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift i) q) :
    (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out.rows.getD i.val (emptyBoundaryCursor _) = emptyBoundaryCursor _ := by
  let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
  let caps := (mergeUpperMarkers leftCaps rightCaps).out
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
  have hReject (left right : Fin n) (lo : ℝ)
      (hNear : ∃ r > 0, ∀ y ∈ Set.Ioo lo (lo + r),
        ((fullUpperBridgeAt lift seam y).left, (fullUpperBridgeAt lift seam y).right) = (left, right)) :
      upperRowObservation lift isLeft rows left right i lo = none := by
    obtain ⟨r, hr, hNear⟩ := hNear
    obtain ⟨hl, hr', hSeam⟩ := fullUpper_valid_constant_pair lift sites L R hSet seam hValid left right lo r hr hNear
    exact upperRowObservation_rejected_of_noStrict lift hX L R hSep isLeft hLeft hRight rows hClosedLeft hClosedRight
      left right i hl hr' hi lo r hr hSeam hNo
  have hInitial : initialUpperObservation lift isLeft rows seam.seed.left seam.seed.right i = none := by
    obtain ⟨lower, hAgree⟩ := initialUpperObservation_agrees lift isLeft rows seam.seed.left seam.seed.right i
    obtain ⟨early, hEarly, hClear⟩ := upperTape_clear_left tape (min lower seam.seed.ordinate) hTapeOrd
    let lo := early - 1
    have hlo : lo < early := by dsimp [lo]; linarith
    have hSeed : lo < seam.seed.ordinate := hlo.trans_le (hEarly.trans (min_le_right _ _))
    have hLower : lo < lower := hlo.trans_le (hEarly.trans (min_le_left _ _))
    have hCursor : boundaryCursorAt rows lo i = rows.getD i.val (emptyBoundaryCursor _) := by
      rcases Finset.mem_union.mp hi with hOL | hOR
      · apply hCapLeft.cursor_before_first lift L rows leftCaps i hOL lo
        intro t ht hMem
        exact (ht.trans_lt hlo).not_ge (hClear _ ((hMember _).mpr (Or.inl hMem)))
      · apply hCapRight.cursor_before_first lift R rows rightCaps i hOR lo
        intro t ht hMem
        exact (ht.trans_lt hlo).not_ge (hClear _ ((hMember _).mpr (Or.inr (Or.inl hMem))))
    have hEmpty := hReject seam.seed.left seam.seed.right lo (by
      refine ⟨seam.seed.ordinate - lo, sub_pos.mpr hSeed, fun y hy => ?_⟩
      have hY : y ≤ seam.seed.ordinate := by linarith only [hy.2]
      simp [fullUpperBridgeAt, hY])
    rw [hAgree lo hLower hCursor] at hEmpty
    exact hEmpty
  have hStart : initializeUpperMergedRow lift isLeft rows seam.seed.left seam.seed.right i = emptyUpperMergedRow n := by
    let picked := initialUpperObservation lift isLeft rows seam.seed.left seam.seed.right i
    change (⟨[], picked.map (fun p => {p with endsAt := none}), none, picked.isSome⟩ : UpperMergedRow n) = _
    have hPicked : picked = none := hInitial
    rw [hPicked]
    rfl
  have hNone (before : List (UpperMergeMarker n)) (marker : UpperMergeMarker n) (after : List (UpperMergeMarker n))
      (hTape : tape = (before ++ [marker]) ++ after) :
      let outgoing := marker.job.outgoingPair (logicalOutgoingPair before (seam.seed.left, seam.seed.right))
      upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate = none := by
    let outgoing := marker.job.outgoingPair (logicalOutgoingPair before (seam.seed.left, seam.seed.right))
    exact hReject outgoing.1 outgoing.2 marker.ordinate
      (physicalUpperMarker_pair_near lift seam hChain last hLast hEnd caps before after marker hCaps hCapsOrd hTape)
  have hEmpty := logicalUpperRow_all_empty lift isLeft rows i tape (seam.seed.left, seam.seed.right) hNone
  have hRead := assembleUpperRows_lookup lift isLeft rows hRows leftCaps rightCaps seam tape rfl hTapeOrd i
  rw [hRead, hStart, hEmpty]
  rfl

end ConvexLean.AreaEnvelope
