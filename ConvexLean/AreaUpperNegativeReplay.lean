import ConvexLean.AreaUpperPhysicalObservation
import ConvexLean.AreaUpperAssembledReplay

/-! The unbounded initialization is the limit of the same physical
observation used at finite markers. A sufficiently negative surrogate
ordinate lets the exact owner-window theorem handle initialization. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical
open AreaBuckets (StrictSupport)

private theorem negative_eq_after_eventually {X : Type*} (ordinary after : ℝ → X) (negative : X)
    (hTail : ∃ lower, ∀ t < lower, negative = ordinary t)
    (hAfter : ∀ y, ∃ radius > 0, ∀ t ∈ Set.Ioo y (y + radius), after y = ordinary t) :
    ∃ lower, ∀ y < lower, after y = negative := by
  obtain ⟨lower, hTail⟩ := hTail
  refine ⟨lower, fun y hy => ?_⟩
  obtain ⟨r, hr, hNear⟩ := hAfter y
  let d := min r (lower - y)
  have hd : 0 < d := lt_min hr (sub_pos.mpr hy)
  let t := y + d / 2
  have ht : t ∈ Set.Ioo y (y + r) :=
    ⟨by dsimp [t]; linarith only [hd], by dsimp [t, d]; linarith only [min_le_left r (lower - y), hd]⟩
  have ht' : t < lower := by dsimp [t, d]; linarith only [min_le_right r (lower - y), hd]
  exact (hNear t ht).trans (hTail t ht').symm

theorem positiveWidthNegative_eq_after_eventually {V : Type*} (p : BoundaryPiece V) :
    ∃ lower, ∀ y < lower, positiveWidthAfter p y = positiveWidthNegative p := by
  apply negative_eq_after_eventually (fun t => decide (positiveWidthAt p t))
  · obtain ⟨lower, hTail⟩ := positiveWidthNegative_spec p
    exact ⟨lower, fun t ht => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hTail t ht)⟩
  · intro y
    obtain ⟨radius, hRadius, hNear⟩ := positiveWidthAfter_spec p y
    exact ⟨radius, hRadius, fun t ht => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hNear t ht)⟩

def initialUpperObservation {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right owner : Fin n) : Option (BoundaryPiece (Fin n)) :=
  let line := bridgeLine (lift left) (lift right)
  let child := rows.getD owner.val (emptyBoundaryCursor _)
  let negative := child.remaining.head?.bind fun p =>
    if isLeft owner then (classifySeamLeftNegative p right line).out else (classifySeamRightNegative p left line).out
  negative.filter positiveWidthNegative

theorem initialUpperObservation_open {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right owner : Fin n) (p : BoundaryPiece (Fin n))
    (hp : initialUpperObservation lift isLeft rows left right owner = some p) :
    let row := initializeUpperMergedRow lift isLeft rows left right owner
    ∃ q, row.openPiece = some q ∧ sameHorizontalBounds q p := by
  refine ⟨{p with endsAt := none}, ?_, rfl, rfl⟩
  change (initialUpperObservation lift isLeft rows left right owner).map (fun q => {q with endsAt := none}) = _
  rw [hp]
  rfl

private theorem upperFilteredNegative_eq_after {V : Type*} (ordinary after : ℝ → Option (BoundaryPiece V))
    (negative : Option (BoundaryPiece V))
    (hTail : ∃ lower, ∀ t < lower, negative = ordinary t)
    (hAfter : ∀ y, ∃ radius > 0, ∀ t ∈ Set.Ioo y (y + radius), after y = ordinary t) :
    ∃ lower, ∀ y < lower, (after y).filter (fun q => positiveWidthAfter q y) = negative.filter positiveWidthNegative := by
  obtain ⟨lower, hPiece⟩ := negative_eq_after_eventually ordinary after negative hTail hAfter
  cases negative with
  | none => exact ⟨lower, fun y hy => by rw [hPiece y hy]; rfl⟩
  | some p =>
    obtain ⟨width, hWidth⟩ := positiveWidthNegative_eq_after_eventually p
    refine ⟨min lower width, fun y hy => ?_⟩
    rw [hPiece y (hy.trans_le (min_le_left _ _))]
    simp only [Option.filter, hWidth y (hy.trans_le (min_le_right _ _))]

theorem initialUpperObservation_agrees {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right owner : Fin n) :
    ∃ lower, ∀ y < lower, boundaryCursorAt rows y owner = rows.getD owner.val (emptyBoundaryCursor _) →
      upperRowObservation lift isLeft rows left right owner y = initialUpperObservation lift isLeft rows left right owner := by
  let child := rows.getD owner.val (emptyBoundaryCursor _)
  let line := bridgeLine (lift left) (lift right)
  cases he : child.remaining.head? with
  | none =>
    refine ⟨0, fun y hy hCursor => ?_⟩
    have hHead : (rows.getD owner.val (emptyBoundaryCursor _)).remaining.head? = none := he
    simp only [upperRowObservation, chooseUpperRowAfter, initialUpperObservation, hCursor, hHead, Option.bind_none, Option.filter_none]
  | some p =>
    by_cases hSide : isLeft owner = true
    · obtain ⟨lower, hEq⟩ := upperFilteredNegative_eq_after
        (fun y => (classifySeamLeft p right line y).out) (fun y => (classifySeamLeftAfter p right line y).out)
        (classifySeamLeftNegative p right line).out (classifySeamLeftNegative_spec p right line)
        (classifySeamLeftAfter_spec p right line)
      refine ⟨lower, fun y hy hCursor => ?_⟩
      simpa only [upperRowObservation, chooseUpperRowAfter, initialUpperObservation, hCursor,
        ← show child = rows.getD owner.val (emptyBoundaryCursor _) from rfl, he, hSide, ite_true, Option.bind_some] using hEq y hy
    · have hFalse : isLeft owner = false := Bool.eq_false_of_not_eq_true hSide
      obtain ⟨lower, hEq⟩ := upperFilteredNegative_eq_after
        (fun y => (classifySeamRight p left line y).out) (fun y => (classifySeamRightAfter p left line y).out)
        (classifySeamRightNegative p left line).out (classifySeamRightNegative_spec p left line)
        (classifySeamRightAfter_spec p left line)
      refine ⟨lower, fun y hy hCursor => ?_⟩
      simpa only [upperRowObservation, chooseUpperRowAfter, initialUpperObservation, hCursor,
        ← show child = rows.getD owner.val (emptyBoundaryCursor _) from rfl, he, hFalse, Bool.false_eq_true, ite_false,
        Option.bind_some] using hEq y hy

set_option maxHeartbeats 650000 in
theorem initialUpperObservation_on_window {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (hTurn : ∀ a b w, a ∈ L → b ∈ R → w ∈ L ∪ R → w ≠ a → w ≠ b → orient (lift a).1 (lift b).1 (lift w).1 ≠ 0)
    (isLeft : Fin n → Bool) (hLeft : ∀ i ∈ L, isLeft i = true) (hRight : ∀ i ∈ R, isLeft i = false)
    (rows : Array (BoundaryCursorData (Fin n))) (leftCaps rightCaps : List (UpperMergeMarker n))
    (hClosedLeft : ClosedUpperBoundaryDirectory lift L rows) (hClosedRight : ClosedUpperBoundaryDirectory lift R rows)
    (hCapLeft : UpperChildCapTape lift L rows leftCaps) (hCapRight : UpperChildCapTape lift R rows rightCaps)
    (run : FullUpperSweep n) (hChain : BridgeChain run.sweep.segments run.seed.ordinate) (last : BridgeSegment n)
    (hLast : run.sweep.segments.getLast? = some last) (hEnd : last.top = none)
    (hValid : ∀ t, SpatialBridge.Valid lift t sites L R (some (fullUpperBridgeAt lift run t)))
    (owner : Fin n) (hOwner : owner ∈ L ∪ R) (witness : Point)
    (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) witness) (upper y : ℝ) (hy : y < upper)
    (hGap : ∀ m ∈ (seamSwitchMarkers run.seed.left run.seed.right run.sweep.segments).out, m.ordinate < upper → ¬m.job.mentions owner)
    (hNoLeft : ∀ t < upper, (⟨t, .childCap owner⟩ : UpperMergeMarker n) ∉ leftCaps)
    (hNoRight : ∀ t < upper, (⟨t, .childCap owner⟩ : UpperMergeMarker n) ∉ rightCaps) :
    UpperSliceObservation lift (lift '' (↑(L ∪ R) : Set (Fin n))) owner
      (initialUpperObservation lift isLeft rows run.seed.left run.seed.right owner) y := by
  obtain ⟨lower, hAgree⟩ := initialUpperObservation_agrees lift isLeft rows run.seed.left run.seed.right owner
  let lo := min (min lower run.seed.ordinate) y - 1
  have hMin : lo < min (min lower run.seed.ordinate) y := by dsimp [lo]; linarith
  have hlo : lo < y := hMin.trans_le (min_le_right _ _)
  have hLow : lo < lower := hMin.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hSeed : lo < run.seed.ordinate := hMin.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hBefore := hlo.trans hy
  have hCursor : boundaryCursorAt rows lo owner = rows.getD owner.val (emptyBoundaryCursor _) := by
    rcases Finset.mem_union.mp hOwner with hOL | hOR
    · exact hCapLeft.cursor_before_first lift L rows leftCaps owner hOL lo (fun z hz => hNoLeft z (hz.trans_lt hBefore))
    · exact hCapRight.cursor_before_first lift R rows rightCaps owner hOR lo (fun z hz => hNoRight z (hz.trans_lt hBefore))
  have hPair : ∃ radius > 0, ∀ t ∈ Set.Ioo lo (lo + radius),
      ((fullUpperBridgeAt lift run t).left, (fullUpperBridgeAt lift run t).right) = (run.seed.left, run.seed.right) := by
    refine ⟨run.seed.ordinate - lo, sub_pos.mpr hSeed, fun t ht => ?_⟩
    have ht' : t ≤ run.seed.ordinate := by linarith only [ht.2]
    simp [fullUpperBridgeAt, ht']
  have hStrip := fullUpperBridge_markerStrip lift hX sites L R hSet hSep run hChain last hLast hEnd hValid hTurn owner
    run.seed.left run.seed.right lo upper hBefore (fun m hm ht => hGap m hm ht.2) hPair
  have hAt := upperRowObservation_on_window lift hX L R hSep isLeft hLeft hRight rows leftCaps rightCaps
    hClosedLeft hClosedRight hCapLeft hCapRight (fullUpperBridgeAt lift run) owner run.seed.left run.seed.right lo upper
    hBefore hStrip hOwner (fun t ht => hNoLeft t ht.2) (fun t ht => hNoRight t ht.2) witness hWitness y ⟨hlo, hy⟩
  rwa [hAgree lo hLow hCursor] at hAt

theorem logicalUpperRow_read_before_touch {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (before after : List (UpperMergeMarker n)) (left right : Fin n)
    (y : ℝ) (hSorted : (before ++ after).Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hBefore : ∀ m ∈ before, m.ordinate ≤ y) (hNo : ∀ m ∈ before, ¬m.job.mentions i)
    (hAfter : ∀ m ∈ after, y < m.ordinate) (p : BoundaryPiece (Fin n))
    (hp : initialUpperObservation lift isLeft rows left right i = some p) :
    let initial := initializeUpperMergedRow lift isLeft rows left right i
    let assembled := logicalUpperRow lift isLeft rows i (before ++ after) (left, right) initial
    ∃ piece, (advanceBoundary y (assembled.closedRev.reverse ++ assembled.openPiece.toList)).out.head? = some piece ∧
      sameHorizontalBounds piece p := by
  let initial := initializeUpperMergedRow lift isLeft rows left right i
  let assembled := logicalUpperRow lift isLeft rows i (before ++ after) (left, right) initial
  have hChron := initialLogicalUpperRow_chronology lift isLeft rows i before left right y
    (List.pairwise_append.mp hSorted).1 hBefore
  obtain ⟨q, hOpen, hSame⟩ := initialUpperObservation_open lift isLeft rows left right i p hp
  have hOpenAt : (logicalUpperRow lift isLeft rows i before (left, right) initial).openPiece = some q := by
    rw [logicalUpperRow_unchanged lift isLeft rows i before (left, right) initial hNo]
    exact hOpen
  have hObserved := logicalUpperRow_open_at_split lift isLeft rows i before after (left, right) initial y q hChron hOpenAt hAfter
  have hFinal : ∃ finish, ∀ m ∈ before ++ after, m.ordinate ≤ finish := by
    by_cases he : before ++ after = []
    · refine ⟨y, ?_⟩
      simp [he]
    · let marks := (before ++ after).toFinset
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil (before ++ after) he
      obtain ⟨last, _, hLast⟩ := marks.exists_max_image UpperMergeMarker.ordinate ⟨m, List.mem_toFinset.mpr hm⟩
      exact ⟨last.ordinate, fun k hk => hLast k (List.mem_toFinset.mpr hk)⟩
  obtain ⟨finish, hFinish⟩ := hFinal
  have hEnd := initialLogicalUpperRow_chronology lift isLeft rows i (before ++ after) left right finish hSorted hFinish
  obtain ⟨piece, hRead, hFit⟩ := upperRowObserved_read assembled y q hEnd.openEnd hObserved
  exact ⟨piece, hRead, hFit.1.trans hSame.1, hFit.2.trans hSame.2⟩

end ConvexLean.AreaEnvelope
