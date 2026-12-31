import ConvexLean.AreaUpperCapTapeSpec
import ConvexLean.AreaClosedBoundaryStep
import ConvexLean.AreaUpperOwnerWindow

/-! The original child cursor describes the whole owner window until
its next cap. It supplies exact labels and its original finite end. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem boundaryCursorAt_head_end {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (y : ℝ)
    (p : BoundaryPiece (Fin n)) (hHead : (boundaryCursorAt rows y i).remaining.head? = some p) :
    WithinEnd p.endsAt y := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  have hRemain : (boundaryCursorAt rows y i).remaining = (advanceBoundary y row.remaining).out :=
    (advanceBoundaryWithPrevious_remaining y row.remaining row.previous).1
  have hPassed := (advanceBoundary_spec y row.remaining).2.1 p (hRemain ▸ hHead)
  cases he : p.endsAt with
  | none => simp [WithinEnd]
  | some cap =>
    have hAfter : ¬ cap ≤ y := by simpa [BoundaryPiece.passed, he] using hPassed
    simpa [WithinEnd, he] using (lt_of_not_ge hAfter).le

theorem ClosedUpperBoundaryDirectory.cursor_window {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) (tape : List (UpperMergeMarker n))
    (hClosed : ClosedUpperBoundaryDirectory lift block rows) (hTape : UpperChildCapTape lift block rows tape)
    (i : Fin n) (hi : i ∈ block) (lo upper : ℝ)
    (hGap : ∀ y ∈ Set.Ioo lo upper, (⟨y, .childCap i⟩ : UpperMergeMarker n) ∉ tape) :
    match (boundaryCursorAt rows lo i).remaining.head? with
    | none => ∀ y ∈ Set.Ioo lo upper, ∀ x, ¬ ∀ w ∈ lift '' (block : Set (Fin n)), value (x, y) w ≤ value (x, y) (lift i)
    | some p => ∀ y ∈ Set.Ioo lo upper, WithinEnd p.endsAt y ∧ BoundarySlice lift (lift '' (block : Set (Fin n))) i p y := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  have hSame (y : ℝ) (hy : y ∈ Set.Ioo lo upper) : boundaryCursorAt rows lo i = boundaryCursorAt rows y i :=
    hTape.cursor_right_of_marker lift block rows tape i hi lo upper y ⟨hy.1.le, hy.2⟩ hGap
  cases hHead : (boundaryCursorAt rows lo i).remaining.head? with
  | none =>
    intro y hy x hOpt
    obtain ⟨p, hp, _⟩ := hClosed.cover i hi y x hOpt
    have hRemain : (boundaryCursorAt rows y i).remaining = (advanceBoundary y row.remaining).out :=
      (advanceBoundaryWithPrevious_remaining y row.remaining row.previous).1
    rw [hSame y hy, hRemain, hp] at hHead
    cases hHead
  | some p =>
    intro y hy
    have hRead : (boundaryCursorAt rows y i).remaining.head? = some p := by rwa [← hSame y hy]
    have hEnd := boundaryCursorAt_head_end rows i y p hRead
    exact ⟨hEnd, hClosed.closed i hi y p hRead y le_rfl hEnd⟩

theorem ClosedUpperBoundaryDirectory.cursor_before_window {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) (tape : List (UpperMergeMarker n))
    (hClosed : ClosedUpperBoundaryDirectory lift block rows) (hTape : UpperChildCapTape lift block rows tape)
    (i : Fin n) (hi : i ∈ block) (upper : ℝ)
    (hGap : ∀ y < upper, (⟨y, .childCap i⟩ : UpperMergeMarker n) ∉ tape) :
    match (rows.getD i.val (emptyBoundaryCursor _)).remaining.head? with
    | none => ∀ y < upper, ∀ x, ¬ ∀ w ∈ lift '' (block : Set (Fin n)), value (x, y) w ≤ value (x, y) (lift i)
    | some p => ∀ y < upper, WithinEnd p.endsAt y ∧ BoundarySlice lift (lift '' (block : Set (Fin n))) i p y := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  have hSame (y : ℝ) (hy : y < upper) : boundaryCursorAt rows y i = row :=
    hTape.cursor_before_first lift block rows tape i hi y (fun z hz => hGap z (hz.trans_lt hy))
  cases hHead : row.remaining.head? with
  | none =>
    intro y hy x hOpt
    obtain ⟨p, hp, _⟩ := hClosed.cover i hi y x hOpt
    have hRemain : (boundaryCursorAt rows y i).remaining = (advanceBoundary y row.remaining).out :=
      (advanceBoundaryWithPrevious_remaining y row.remaining row.previous).1
    rw [← hSame y hy, hRemain, hp] at hHead
    cases hHead
  | some p =>
    intro y hy
    have hRead : (boundaryCursorAt rows y i).remaining.head? = some p := by rwa [hSame y hy]
    have hEnd := boundaryCursorAt_head_end rows i y p hRead
    exact ⟨hEnd, hClosed.closed i hi y p hRead y le_rfl hEnd⟩

end ConvexLean.AreaEnvelope
