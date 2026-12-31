import ConvexLean.AreaUpperNegativeReplay
import ConvexLean.AreaUpperWriteSamples

/-! A physical observation that survives its width test contains a
strictly feasible ordinary point arbitrarily near its starting side. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

private theorem upperOptionFilter_some {V : Type*} (candidate : Option V) (test : V → Bool) (p : V)
    (hp : candidate.filter test = some p) : candidate = some p ∧ test p = true := by
  cases candidate with
  | none => simp at hp
  | some q =>
    cases he : test q with
    | false => simp [Option.filter, he] at hp
    | true =>
      have hq : q = p := Option.some.inj (by simpa [Option.filter, he] using hp)
      exact ⟨congrArg some hq, hq ▸ he⟩

theorem upperRowObservation_some_widthEnd {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right owner : Fin n) (lo : ℝ) (p : BoundaryPiece (Fin n))
    (hp : upperRowObservation lift isLeft rows left right owner lo = some p) :
    positiveWidthAfter p lo = true ∧ p.passed lo = false := by
  let row := rows.getD owner.val (emptyBoundaryCursor _)
  let cursor := boundaryCursorAt rows lo owner
  let line := bridgeLine (lift left) (lift right)
  obtain ⟨hPick, hWidth⟩ := upperOptionFilter_some _ _ p hp
  change (chooseUpperRowAfter lift isLeft left right owner lo cursor).out = some p at hPick
  refine ⟨hWidth, ?_⟩
  cases he : cursor.remaining.head? with
  | none => simp [chooseUpperRowAfter, he] at hPick
  | some q =>
    have hRemain : cursor.remaining = (advanceBoundary lo row.remaining).out :=
      (advanceBoundaryWithPrevious_remaining lo row.remaining row.previous).1
    have hPassed := (advanceBoundary_spec lo row.remaining).2.1 q (hRemain ▸ he)
    have hEnd : p.endsAt = q.endsAt := by
      by_cases hSide : isLeft owner = true
      · simp only [chooseUpperRowAfter, he, hSide, ite_true] at hPick
        exact classifySeamLeftAfter_preserves_end q p right line lo hPick
      · simp only [chooseUpperRowAfter, he, ite_eq_right hSide] at hPick
        exact classifySeamRightAfter_preserves_end q p left line lo hPick
    cases hCap : q.endsAt with
    | none => simp [BoundaryPiece.passed, hEnd, hCap]
    | some cap => simpa only [BoundaryPiece.passed, hEnd, hCap] using (show decide (cap ≤ lo) = false by
        simpa only [BoundaryPiece.passed, hCap] using hPassed)

theorem initialUpperObservation_some_width {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right owner : Fin n) (p : BoundaryPiece (Fin n))
    (hp : initialUpperObservation lift isLeft rows left right owner = some p) : positiveWidthNegative p = true :=
  (upperOptionFilter_some _ _ p hp).2

theorem BoundarySlice.strict_point_of_positiveWidth {V : Type*} (lift : V → Lift) (S : Set Lift) (owner : V)
    (hOwner : lift owner ∈ S) (hSlope : Set.InjOn (fun w : Lift => w.1.1) S)
    (p : BoundaryPiece V) (y : ℝ) (h : BoundarySlice lift S owner p y) (hEnd : WithinEnd p.endsAt y)
    (hWidth : positiveWidthAt p y) : ∃ x, StrictSupport S (lift owner) (x, y) := by
  obtain ⟨a, b, hab, hA, hB⟩ := p.separated_of_positiveWidth y hEnd hWidth
  exact ⟨_, strictSupport_of_separatedWeak S (lift owner) hOwner hSlope y a b hab ((h.exactAt a).mp hA) ((h.exactAt b).mp hB)⟩

theorem upperObservation_strict_near {V : Type*} (lift : V → Lift) (S : Set Lift) (owner : V)
    (hOwner : lift owner ∈ S) (hSlope : Set.InjOn (fun w : Lift => w.1.1) S)
    (p : BoundaryPiece V) (lo upper : ℝ) (hSpan : lo < upper) (hPassed : p.passed lo = false)
    (hWidth : positiveWidthAfter p lo = true) (hExact : ∀ y ∈ Set.Ioo lo upper, BoundarySlice lift S owner p y) :
    ∃ y ∈ Set.Ioo lo upper, ∃ x, StrictSupport S (lift owner) (x, y) := by
  obtain ⟨δ, hδ, hNear⟩ := positiveWidthAfter_spec p lo
  have hEnd : ∃ e > lo, ∀ y < e, WithinEnd p.endsAt y := by
    cases he : p.endsAt with
    | none => exact ⟨lo + 1, by linarith, by simp [WithinEnd]⟩
    | some cap =>
      have hCap : lo < cap := lt_of_not_ge (by simpa [BoundaryPiece.passed, he] using hPassed)
      exact ⟨cap, hCap, fun y hy => by simpa [WithinEnd, he] using hy.le⟩
  obtain ⟨e, he, hBefore⟩ := hEnd
  let far := min upper (min e (lo + δ))
  have hFar : lo < far := lt_min hSpan (lt_min he (by linarith only [hδ]))
  let y := (lo + far) / 2
  have hy : lo < y := by dsimp [y]; linarith only [hFar]
  have hy' : y < far := by dsimp [y]; linarith only [hFar]
  have hAbove : y ∈ Set.Ioo lo upper := ⟨hy, hy'.trans_le (min_le_left _ _)⟩
  have hSmall : y ∈ Set.Ioo lo (lo + δ) := ⟨hy, hy'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hInside : WithinEnd p.endsAt y := hBefore y (hy'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  exact ⟨y, hAbove, (hExact y hAbove).strict_point_of_positiveWidth lift S owner hOwner hSlope p y hInside ((hNear y hSmall).mp hWidth)⟩

theorem upperObservation_strict_negative {V : Type*} (lift : V → Lift) (S : Set Lift) (owner : V)
    (hOwner : lift owner ∈ S) (hSlope : Set.InjOn (fun w : Lift => w.1.1) S)
    (p : BoundaryPiece V) (upper : ℝ) (hWidth : positiveWidthNegative p = true)
    (hExact : ∀ y < upper, BoundarySlice lift S owner p y) :
    ∃ y < upper, ∃ x, StrictSupport S (lift owner) (x, y) := by
  obtain ⟨low, hLow⟩ := positiveWidthNegative_spec p
  let y := min upper (min low (p.endsAt.getD low)) - 1
  have hy : y < min upper (min low (p.endsAt.getD low)) := by dsimp [y]; linarith
  have hUpper : y < upper := hy.trans_le (min_le_left _ _)
  have hWidth' : positiveWidthAt p y := (hLow y (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).mp hWidth
  have hEnd : WithinEnd p.endsAt y := by
    cases he : p.endsAt with
    | none => simp [WithinEnd]
    | some cap =>
      have hCap : y ≤ p.endsAt.getD low := (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
      simpa [WithinEnd, he] using hCap
  exact ⟨y, hUpper, (hExact y hUpper).strict_point_of_positiveWidth lift S owner hOwner hSlope p y hEnd hWidth'⟩

end ConvexLean.AreaEnvelope
