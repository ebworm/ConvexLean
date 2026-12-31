import ConvexLean.AreaUpperMergeAssembly
import ConvexLean.AreaUpperWriteChronology

/-! The actual assembled child-directory rows are ordered even when
several child caps and seam changes occur at the same ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem initializeUpperRowMerge_chronology {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right : Fin n) (y : ℝ) :
    UpperRowsChronology (initializeUpperRowMerge lift isLeft rows left right).out y := by
  intro i
  have hi : i.val < (Array.ofFn (initializeUpperMergedRow lift isLeft rows left right)).size := by simp
  have hAt : (Array.ofFn (initializeUpperMergedRow lift isLeft rows left right)).getD i.val (emptyUpperMergedRow n) =
      initializeUpperMergedRow lift isLeft rows left right i := by
    rw [← Array.getElem_eq_getD (h := hi)]
    simp
  change UpperWriteChronology ((Array.ofFn (initializeUpperMergedRow lift isLeft rows left right)).getD i.val (emptyUpperMergedRow n)) y
  rw [hAt]
  refine ⟨by simp [initializeUpperMergedRow], by simp [initializeUpperMergedRow], by simp [initializeUpperMergedRow],
    by simp [initializeUpperMergedRow], ?_⟩
  intro p hp
  have hMap (candidate : Option (BoundaryPiece (Fin n)))
      (h : candidate.map (fun piece => {piece with endsAt := none}) = some p) : p.endsAt = none := by
    cases candidate with
    | none => simp at h
    | some piece =>
      have hEq : ({piece with endsAt := none} : BoundaryPiece (Fin n)) = p := Option.some.inj h
      exact hEq ▸ rfl
  exact hMap _ hp

theorem finishUpperMergedRows_map {n : Nat} (rows : List (UpperMergedRow n)) :
    (finishUpperMergedRows rows).out = rows.map (fun row => ⟨none, row.closedRev.reverse ++ row.openPiece.toList⟩) := by
  induction rows with
  | nil => rfl
  | cons row tail ih => simp [finishUpperMergedRows, ih]

theorem assembledUpperRows_order {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (leftCaps rightCaps : List (UpperMergeMarker n)) (seam : FullUpperSweep n)
    (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate)
    (hLeft : leftCaps.Pairwise (fun p q => p.ordinate ≤ q.ordinate))
    (hRight : rightCaps.Pairwise (fun p q => p.ordinate ≤ q.ordinate)) (i : Fin n) :
    let result := assembleUpperRows lift isLeft rows leftCaps rightCaps seam
    (result.out.rows.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore := by
  let start := initializeUpperRowMerge lift isLeft rows seam.seed.left seam.seed.right
  let switches := seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments
  let tape := prepareUpperMergeTape leftCaps rightCaps switches.out
  let visited := runUpperMergeTape lift isLeft tape.out start.out
  let finish := finishUpperMergedRows visited.out.output.toList
  obtain ⟨hInitial, hOutput⟩ := initializeUpperRowMerge_shape lift isLeft rows seam.seed.left seam.seed.right
  have hChild : start.out.child.size = n := (congrArg Array.size hInitial).trans hSize
  obtain ⟨hSorted, _, _, _⟩ := seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right
  have hTapeSorted := (prepareUpperMergeTape_verified leftCaps rightCaps switches.out hLeft hRight hSorted).1
  have hOutputFinal : visited.out.output.size = n := (runUpperMergeTape_work lift isLeft start.out tape.out hChild).2.1.trans hOutput
  have hObserve : ∃ y, UpperRowsChronology visited.out y := by
    by_cases he : tape.out = []
    · refine ⟨0, ?_⟩
      have h : visited.out = start.out := by simp [visited, he, runUpperMergeTape]
      rw [h]
      exact initializeUpperRowMerge_chronology lift isLeft rows seam.seed.left seam.seed.right 0
    · let marks := tape.out.toFinset
      have hMarks : marks.Nonempty := by
        obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil tape.out he
        exact ⟨m, List.mem_toFinset.mpr hm⟩
      obtain ⟨first, hFirst, hLo⟩ := marks.exists_min_image UpperMergeMarker.ordinate hMarks
      obtain ⟨last, hLast, hHi⟩ := marks.exists_max_image UpperMergeMarker.ordinate hMarks
      refine ⟨last.ordinate, ?_⟩
      exact runUpperMergeTape_chronology lift isLeft tape.out start.out first.ordinate last.ordinate hChild hOutput
        (initializeUpperRowMerge_chronology lift isLeft rows seam.seed.left seam.seed.right first.ordinate) hTapeSorted
        (hLo last hLast) (fun m hm => ⟨hLo m (List.mem_toFinset.mpr hm), hHi m (List.mem_toFinset.mpr hm)⟩)
  obtain ⟨y, hAt⟩ := hObserve
  have hi : i.val < visited.out.output.size := i.isLt.trans_eq hOutputFinal.symm
  have hList : i.val < visited.out.output.toList.length := by simpa using hi
  have hRead := finishedUpperMergedRow_order (visited.out.output.getD i.val (emptyUpperMergedRow n)) y (hAt i)
  have hSizeFinish : finish.out.length = n := (finishUpperMergedRows_work visited.out.output.toList).1.trans
    ((Array.length_toList).trans hOutputFinal)
  have hFin : i.val < finish.out.toArray.size := by simp [hSizeFinish]
  change (finish.out.toArray.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore
  rw [← Array.getElem_eq_getD (h := hFin)]
  rw [← Array.getElem_eq_getD (h := hi)] at hRead
  simpa [finish, finishUpperMergedRows_map, List.getElem_map] using hRead

end ConvexLean.AreaEnvelope
