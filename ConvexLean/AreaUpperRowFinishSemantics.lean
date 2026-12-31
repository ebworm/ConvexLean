import ConvexLean.AreaUpperReadBack
import ConvexLean.AreaUpperRowHistory

/-! A query between two marks reads the bounds of the preceding open
piece after all later marks have been replayed. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private theorem advanceBoundary_all_passed {V : Type*} (pieces : List (BoundaryPiece V)) (y : ℝ)
    (h : ∀ p ∈ pieces, p.passed y = true) : (advanceBoundary y pieces).out = [] := by
  induction pieces with
  | nil => rfl
  | cons p tail ih =>
    have hp := h p List.mem_cons_self
    simp only [advanceBoundary, ite_eq_left hp]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem UpperWriteChronology.observe_open {n : Nat} {r : UpperMergedRow n} {current y : ℝ}
    (h : UpperWriteChronology r current) (hTime : current ≤ y) (p : BoundaryPiece (Fin n)) (hp : r.openPiece = some p) :
    UpperRowObserved r y p := by
  apply Or.inr
  refine ⟨?_, fun t ht => (h.began t ht).trans hTime, p, hp, rfl, rfl⟩
  apply advanceBoundary_all_passed
  intro q hq
  obtain ⟨cap, hCap, hLe⟩ := h.previous q (List.mem_reverse.mp hq)
  cases he : r.began with
  | none => simp [h.noEarlier he] at hq
  | some first => simp [BoundaryPiece.passed, hCap, (hLe first he).trans ((h.began first he).trans hTime)]

def logicalOutgoingPair {n : Nat} : List (UpperMergeMarker n) → (Fin n × Fin n) → Fin n × Fin n
  | [], pair => pair
  | marker :: tail, pair => logicalOutgoingPair tail (marker.job.outgoingPair pair)

theorem logicalUpperRow_append {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) (before after : List (UpperMergeMarker n))
    (pair : Fin n × Fin n) (row : UpperMergedRow n) :
    logicalUpperRow lift isLeft original i (before ++ after) pair row =
      logicalUpperRow lift isLeft original i after (logicalOutgoingPair before pair)
        (logicalUpperRow lift isLeft original i before pair row) := by
  induction before generalizing pair row with
  | nil => rfl
  | cons marker tail ih =>
    simp only [List.cons_append, logicalUpperRow, logicalOutgoingPair]
    exact ih _ _

theorem logicalUpperRow_preserves_observed {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) (later : List (UpperMergeMarker n))
    (pair : Fin n × Fin n) (row : UpperMergedRow n) (y : ℝ) (bound : BoundaryPiece (Fin n))
    (h : UpperRowObserved row y bound) (hLater : ∀ m ∈ later, y < m.ordinate) :
    UpperRowObserved (logicalUpperRow lift isLeft original i later pair row) y bound := by
  induction later generalizing pair row with
  | nil => exact h
  | cons marker tail ih =>
    let next := marker.job.outgoingPair pair
    let picked := upperRowObservation lift isLeft original next.1 next.2 i marker.ordinate
    simp only [logicalUpperRow]
    by_cases he : marker.job.mentions i
    · rw [ite_eq_left he]
      exact ih next _ (appendUpperMergedRow_observed row y marker.ordinate (hLater _ List.mem_cons_self) bound picked h)
        (fun m hm => hLater m (List.mem_cons_of_mem _ hm))
    · rw [ite_eq_right he]
      exact ih next row h (fun m hm => hLater m (List.mem_cons_of_mem _ hm))

theorem logicalUpperRow_open_at_split {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) (before after : List (UpperMergeMarker n))
    (pair : Fin n × Fin n) (row : UpperMergedRow n) (y : ℝ) (p : BoundaryPiece (Fin n))
    (hChron : UpperWriteChronology (logicalUpperRow lift isLeft original i before pair row) y)
    (hOpen : (logicalUpperRow lift isLeft original i before pair row).openPiece = some p)
    (hAfter : ∀ m ∈ after, y < m.ordinate) :
    UpperRowObserved (logicalUpperRow lift isLeft original i (before ++ after) pair row) y p := by
  rw [logicalUpperRow_append]
  exact logicalUpperRow_preserves_observed lift isLeft original i after _ _ y p
    (hChron.observe_open le_rfl p hOpen) hAfter

theorem logicalUpperRow_unchanged {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) (tape : List (UpperMergeMarker n))
    (pair : Fin n × Fin n) (row : UpperMergedRow n)
    (hNo : ∀ marker ∈ tape, ¬marker.job.mentions i) :
    logicalUpperRow lift isLeft original i tape pair row = row := by
  induction tape generalizing pair with
  | nil => rfl
  | cons marker tail ih =>
    have h := hNo marker List.mem_cons_self
    simp only [logicalUpperRow, ite_eq_right h]
    exact ih _ (fun m hm => hNo m (List.mem_cons_of_mem _ hm))

theorem appendUpperMergedRow_open {n : Nat} (row : UpperMergedRow n) (y : ℝ) (picked : BoundaryPiece (Fin n)) :
    ∃ piece, (appendUpperMergedRow row y (some picked)).out.1.openPiece = some piece ∧
      sameHorizontalBounds piece picked := by
  cases hOpen : row.openPiece with
  | none => exact ⟨{picked with endsAt := none}, by simp [appendUpperMergedRow, hOpen], rfl, rfl⟩
  | some old =>
    by_cases hEq : picked.west = old.west ∧ picked.east = old.east
    · exact ⟨old, by simp [appendUpperMergedRow, hOpen, hEq], hEq.1.symm, hEq.2.symm⟩
    · have hNext : (appendUpperMergedRow row y (some picked)).out.1.openPiece = some {picked with endsAt := none} := by
        simp only [appendUpperMergedRow, hOpen, ite_eq_right hEq]
        split <;> rfl
      exact ⟨_, hNext, rfl, rfl⟩

theorem logicalUpperRow_last_touch {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) (before gap : List (UpperMergeMarker n))
    (marker : UpperMergeMarker n) (pair : Fin n × Fin n) (row : UpperMergedRow n)
    (hMarker : marker.job.mentions i) (hGap : ∀ m ∈ gap, ¬ m.job.mentions i)
    (picked : BoundaryPiece (Fin n))
    (hPicked : let outgoing := marker.job.outgoingPair (logicalOutgoingPair before pair)
      upperRowObservation lift isLeft original outgoing.1 outgoing.2 i marker.ordinate = some picked) :
    ∃ piece, (logicalUpperRow lift isLeft original i (before ++ marker :: gap) pair row).openPiece = some piece ∧
      sameHorizontalBounds piece picked := by
  rw [logicalUpperRow_append]
  simp only [logicalUpperRow, ite_eq_left hMarker, hPicked]
  rw [logicalUpperRow_unchanged lift isLeft original i gap _ _ hGap]
  exact appendUpperMergedRow_open _ _ picked

theorem logicalUpperRow_read_last_touch {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) (before gap after : List (UpperMergeMarker n))
    (marker : UpperMergeMarker n) (pair : Fin n × Fin n) (row : UpperMergedRow n) (y : ℝ)
    (hMarker : marker.job.mentions i) (hGap : ∀ m ∈ gap, ¬ m.job.mentions i)
    (hAfter : ∀ m ∈ after, y < m.ordinate)
    (picked : BoundaryPiece (Fin n))
    (hPicked : let outgoing := marker.job.outgoingPair (logicalOutgoingPair before pair)
      upperRowObservation lift isLeft original outgoing.1 outgoing.2 i marker.ordinate = some picked)
    (hChron : UpperWriteChronology (logicalUpperRow lift isLeft original i (before ++ marker :: gap) pair row) y)
    (hFinal : UpperWriteChronology (logicalUpperRow lift isLeft original i ((before ++ marker :: gap) ++ after) pair row) y) :
    let assembled := logicalUpperRow lift isLeft original i ((before ++ marker :: gap) ++ after) pair row
    ∃ piece, (advanceBoundary y (assembled.closedRev.reverse ++ assembled.openPiece.toList)).out.head? = some piece ∧
      sameHorizontalBounds piece picked := by
  obtain ⟨p, hP, hBounds⟩ := logicalUpperRow_last_touch lift isLeft original i before gap marker pair row hMarker hGap picked hPicked
  have hObserved := logicalUpperRow_open_at_split lift isLeft original i (before ++ marker :: gap) after pair row y p
    hChron hP hAfter
  obtain ⟨piece, hRead, hSame⟩ := upperRowObserved_read _ y p hFinal.openEnd hObserved
  exact ⟨piece, hRead, hSame.1.trans hBounds.1, hSame.2.trans hBounds.2⟩

end ConvexLean.AreaEnvelope
