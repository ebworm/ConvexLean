import ConvexLean.AreaUpperAssemblyOrder
import ConvexLean.AreaUpperRowFinishSemantics
import ConvexLean.AreaUpperCursorWindow

/-! Read the literal assembled array through its logical row replay.
Future writes preserve an earlier read even when their final timestamp
is later than the queried ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem initializeUpperRowMerge_lookup {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right owner : Fin n) :
    (initializeUpperRowMerge lift isLeft rows left right).out.output.getD owner.val (emptyUpperMergedRow n) =
      initializeUpperMergedRow lift isLeft rows left right owner := by
  change (Array.ofFn (initializeUpperMergedRow lift isLeft rows left right)).getD owner.val _ = _
  have hFin : owner.val < (Array.ofFn (initializeUpperMergedRow lift isLeft rows left right)).size := by simp
  rw [← Array.getElem_eq_getD (h := hFin)]
  simp

theorem finishUpperMergedRows_lookup {n : Nat} (rows : Array (UpperMergedRow n)) (hSize : rows.size = n) (i : Fin n) :
    let history := rows.getD i.val (emptyUpperMergedRow n)
    ((finishUpperMergedRows rows.toList).out.toArray.getD i.val (emptyBoundaryCursor _)) =
      ⟨none, history.closedRev.reverse ++ history.openPiece.toList⟩ := by
  have hi : i.val < rows.size := i.isLt.trans_eq hSize.symm
  have hList : i.val < (finishUpperMergedRows rows.toList).out.toArray.size := by
    simpa only [finishUpperMergedRows_map, List.size_toArray, List.length_map, Array.length_toList] using hi
  dsimp only
  rw [← Array.getElem_eq_getD (h := hList), ← Array.getElem_eq_getD (h := hi)]
  simp [finishUpperMergedRows_map, List.getElem_map]

theorem assembleUpperRows_lookup {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (leftCaps rightCaps : List (UpperMergeMarker n)) (seam : FullUpperSweep n)
    (tape : List (UpperMergeMarker n))
    (hTape : (prepareUpperMergeTape leftCaps rightCaps
      (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out).out = tape)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) (i : Fin n) :
    let history := logicalUpperRow lift isLeft rows i tape (seam.seed.left, seam.seed.right)
      (initializeUpperMergedRow lift isLeft rows seam.seed.left seam.seed.right i)
    let result := (assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out
    result.rows.getD i.val (emptyBoundaryCursor _) = ⟨none, history.closedRev.reverse ++ history.openPiece.toList⟩ := by
  let start := (initializeUpperRowMerge lift isLeft rows seam.seed.left seam.seed.right).out
  let visited := (runUpperMergeTape lift isLeft tape start).out
  obtain ⟨hChild, hOut⟩ := initializeUpperRowMerge_shape lift isLeft rows seam.seed.left seam.seed.right
  have hChildSize : start.child.size = n := (congrArg Array.size hChild).trans hSize
  have hVisit : visited.output.size = n := (runUpperMergeTape_work lift isLeft start tape hChildSize).2.1.trans hOut
  have hRead := finishUpperMergedRows_lookup visited.output hVisit i
  have hLogical := runUpperMergeTape_projection lift isLeft rows i tape start hChildSize hOut hSorted
    (fun marker _ => congrArg (fun r => boundaryCursorAt r marker.ordinate i) hChild)
  dsimp only
  simp only [assembleUpperRows, hTape]
  change (finishUpperMergedRows visited.output.toList).out.toArray.getD i.val (emptyBoundaryCursor _) = _
  dsimp only at hRead
  have hInit : start.output.getD i.val (emptyUpperMergedRow n) =
      initializeUpperMergedRow lift isLeft rows seam.seed.left seam.seed.right i :=
    initializeUpperRowMerge_lookup lift isLeft rows seam.seed.left seam.seed.right i
  rw [hRead, hLogical, hInit]
  rfl

theorem logicalUpperRow_chronology {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (owner : Fin n) (tape : List (UpperMergeMarker n))
    (pair : Fin n × Fin n) (row : UpperMergedRow n) (a b : ℝ) (hab : a ≤ b)
    (hRow : UpperWriteChronology row a) (hSorted : tape.Pairwise (fun m k => m.ordinate ≤ k.ordinate))
    (hBounds : ∀ m ∈ tape, m.ordinate ∈ Set.Icc a b) :
    UpperWriteChronology (logicalUpperRow lift isLeft rows owner tape pair row) b := by
  induction tape generalizing a pair row with
  | nil => exact hRow.time hab
  | cons m rest ih =>
    obtain ⟨hSortedHead, hSortedTail⟩ := List.pairwise_cons.mp hSorted
    have hOrdinal := hBounds m List.mem_cons_self
    have hTailBounds (k : UpperMergeMarker n) (hk : k ∈ rest) : k.ordinate ∈ Set.Icc m.ordinate b :=
      ⟨hSortedHead k hk, (hBounds k (List.mem_cons_of_mem _ hk)).2⟩
    simp only [logicalUpperRow]
    by_cases hm : m.job.mentions owner
    · rw [ite_eq_left hm]
      exact ih _ _ m.ordinate hOrdinal.2 (appendUpperMergedRow_chronology _ _ _ (hRow.time hOrdinal.1)) hSortedTail hTailBounds
    · rw [ite_eq_right hm]
      exact ih _ _ m.ordinate hOrdinal.2 (hRow.time hOrdinal.1) hSortedTail hTailBounds

theorem initialLogicalUpperRow_chronology {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (owner : Fin n) (tape : List (UpperMergeMarker n))
    (left right : Fin n) (finish : ℝ) (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hFinish : ∀ m ∈ tape, m.ordinate ≤ finish) :
    UpperWriteChronology (logicalUpperRow lift isLeft rows owner tape (left, right)
      (initializeUpperMergedRow lift isLeft rows left right owner)) finish := by
  have hStart (start : ℝ) : UpperWriteChronology (initializeUpperMergedRow lift isLeft rows left right owner) start := by
    have h := initializeUpperRowMerge_chronology lift isLeft rows left right start owner
    rwa [initializeUpperRowMerge_lookup] at h
  cases tape with
  | nil => exact hStart finish
  | cons head tail =>
    have hTime := hFinish head List.mem_cons_self
    refine logicalUpperRow_chronology lift isLeft rows owner (head :: tail) (left, right) _ head.ordinate finish hTime
      (hStart head.ordinate) hSorted (fun m hm => ⟨?_, hFinish m hm⟩)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_rfl
    · exact (List.pairwise_cons.mp hSorted).1 m hm

theorem logicalUpperRow_read_touch_chronology {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) (before gap after : List (UpperMergeMarker n))
    (marker : UpperMergeMarker n) (left right : Fin n) (y : ℝ)
    (hMarker : marker.job.mentions i) (hGap : ∀ m ∈ gap, ¬m.job.mentions i) (hAfter : ∀ m ∈ after, y < m.ordinate)
    (hSorted : ((before ++ marker :: gap) ++ after).Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hBefore : ∀ m ∈ before ++ marker :: gap, m.ordinate ≤ y) (picked : BoundaryPiece (Fin n))
    (hPicked : let outgoing := marker.job.outgoingPair (logicalOutgoingPair before (left, right))
      upperRowObservation lift isLeft original outgoing.1 outgoing.2 i marker.ordinate = some picked) :
    let initial := initializeUpperMergedRow lift isLeft original left right i
    let assembled := logicalUpperRow lift isLeft original i ((before ++ marker :: gap) ++ after) (left, right) initial
    ∃ piece, (advanceBoundary y (assembled.closedRev.reverse ++ assembled.openPiece.toList)).out.head? = some piece ∧
      sameHorizontalBounds piece picked := by
  let initial := initializeUpperMergedRow lift isLeft original left right i
  let all := (before ++ marker :: gap) ++ after
  let assembled := logicalUpperRow lift isLeft original i all (left, right) initial
  have hChron := initialLogicalUpperRow_chronology lift isLeft original i (before ++ marker :: gap) left right y
    (List.pairwise_append.mp hSorted).1 hBefore
  have hAt : ∃ finish, ∀ m ∈ all, m.ordinate ≤ finish := by
    let marks := all.toFinset
    have hMarkerAll : marker ∈ marks := List.mem_toFinset.mpr (by simp [all])
    obtain ⟨last, _, hLast⟩ := marks.exists_max_image UpperMergeMarker.ordinate ⟨marker, hMarkerAll⟩
    exact ⟨last.ordinate, fun m hm => hLast m (List.mem_toFinset.mpr hm)⟩
  obtain ⟨finish, hFinish⟩ := hAt
  have hFinal := initialLogicalUpperRow_chronology lift isLeft original i all left right finish hSorted hFinish
  obtain ⟨p, hP, hSame⟩ := logicalUpperRow_last_touch lift isLeft original i before gap marker (left, right) initial hMarker hGap picked hPicked
  have hObserved := logicalUpperRow_open_at_split lift isLeft original i (before ++ marker :: gap) after (left, right) initial y p
    hChron hP hAfter
  obtain ⟨actual, hRead, hBounds⟩ := upperRowObserved_read assembled y p hFinal.openEnd hObserved
  exact ⟨actual, hRead, hBounds.1.trans hSame.1, hBounds.2.trans hSame.2⟩

theorem BoundarySlice.transfer_bounds {V : Type*} (lift : V → Lift) (S : Set Lift) (i : V)
    (p q : BoundaryPiece V) (y : ℝ) (h : BoundarySlice lift S i p y)
    (hSame : sameHorizontalBounds q p) (hp : WithinEnd p.endsAt y) (hq : WithinEnd q.endsAt y) :
    BoundarySlice lift S i q y := by
  refine ⟨fun x => ?_, fun limit he => h.westLabel limit (hSame.1.symm.trans he),
    fun limit he => h.eastLabel limit (hSame.2.symm.trans he)⟩
  have hAllows : q.allows y x ↔ p.allows y x := by
    simp [BoundaryPiece.allows, BoundaryPiece.westAllows, BoundaryPiece.eastAllows, hp, hq, hSame.1, hSame.2]
  exact hAllows.trans (h.exactAt x)

end ConvexLean.AreaEnvelope
