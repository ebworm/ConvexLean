import ConvexLean.AreaUpperPhysicalSamples

/-! A sampled ordinate lies in the strict interior of the interval
that selects its piece in the finalized forward order. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

theorem UpperWriteChronology.finished_prefix_caps {n : Nat} {row : UpperMergedRow n} {time : ℝ}
    (h : UpperWriteChronology row time) (before after : List (BoundaryPiece (Fin n))) (p : BoundaryPiece (Fin n))
    (hSplit : row.closedRev.reverse ++ row.openPiece.toList = before ++ p :: after) :
    ∀ q ∈ before, ∃ cap, q.endsAt = some cap := by
  have hLength := congrArg List.length hSplit
  have hTail : row.openPiece.toList.length ≤ 1 := by cases row.openPiece <;> simp
  have hBefore : before.length ≤ row.closedRev.reverse.length := by
    simp only [List.length_append, List.length_cons] at hLength
    omega
  intro q hq
  obtain ⟨j, hj, hAt⟩ := List.mem_iff_getElem.mp hq
  have hj' : j < row.closedRev.reverse.length := hj.trans_le hBefore
  have hRead : (row.closedRev.reverse ++ row.openPiece.toList)[j]? = some q := by
    rw [hSplit, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hAt]
  rw [List.getElem?_append_left hj'] at hRead
  obtain ⟨cap, hCap, _⟩ := h.previous q (List.mem_reverse.mp (List.mem_of_getElem? hRead))
  exact ⟨cap, hCap⟩

private theorem advanceBoundary_skip_prefix {V : Type*} (before after : List (BoundaryPiece V)) (p : BoundaryPiece V) (y : ℝ)
    (hPassed : ∀ q ∈ before, q.passed y = true) (hp : p.passed y = false) :
    (advanceBoundary y (before ++ p :: after)).out.head? = some p := by
  induction before with
  | nil => simp [advanceBoundary, hp]
  | cons head tail ih =>
    simp only [List.cons_append, advanceBoundary, ite_eq_left (hPassed head List.mem_cons_self)]
    exact ih (fun q hq => hPassed q (List.mem_cons_of_mem _ hq))

theorem advanceBoundary_select_interval {V : Type*} (before after : List (BoundaryPiece V)) (p : BoundaryPiece V) (y : ℝ)
    (hOrder : before.Pairwise BoundaryPiece.endsBefore) (hCaps : ∀ q ∈ before, ∃ cap, q.endsAt = some cap)
    (hLo : StrictlyAfterCap (before.getLast?.bind BoundaryPiece.endsAt) y) (hHi : StrictlyBeforeCap p.endsAt y) :
    (advanceBoundary y (before ++ p :: after)).out.head? = some p := by
  have hAll (q : BoundaryPiece V) (hq : q ∈ before) : q.passed y = true := by
    obtain ⟨cap, hCap⟩ := hCaps q hq
    have hLast : ∃ last, before.getLast? = some last := by
      cases he : before.getLast? with
      | none => simp [List.getLast?_eq_none_iff.mp he] at hq
      | some last => exact ⟨last, rfl⟩
    obtain ⟨last, hLast⟩ := hLast
    obtain ⟨endY, hEnd⟩ := hCaps last (List.mem_of_getLast? hLast)
    have hBefore : endY < y := hLo endY (by simp [hLast, hEnd])
    have hCapLe : cap ≤ endY := by
      obtain ⟨head, hHead⟩ := List.getLast?_eq_some_iff.mp hLast
      rw [hHead] at hOrder hq
      rcases List.mem_append.mp hq with hFront | hLastOnly
      · exact ((List.pairwise_append.mp hOrder).2.2 q hFront last (by simp) cap endY hCap hEnd).le
      · have hSame : q = last := by simpa using hLastOnly
        exact (Option.some.inj (hCap.symm.trans ((congrArg BoundaryPiece.endsAt hSame).trans hEnd))).le
    simp [BoundaryPiece.passed, hCap, (hCapLe.trans hBefore.le)]
  have hCurrent : p.passed y = false := by
    cases hEnd : p.endsAt with
    | none => simp [BoundaryPiece.passed, hEnd]
    | some cap => simp [BoundaryPiece.passed, hEnd, (hHi cap hEnd).not_ge]
  exact advanceBoundary_skip_prefix before after p y hAll hCurrent

theorem assembledUpperRows_prefix_caps {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (leftCaps rightCaps : List (UpperMergeMarker n))
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate)
    (hLeft : leftCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hRight : rightCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) (i : Fin n)
    (before after : List (BoundaryPiece (Fin n))) (p : BoundaryPiece (Fin n))
    (hSplit : ((assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out.rows.getD i.val (emptyBoundaryCursor _)).remaining =
      before ++ p :: after) : ∀ q ∈ before, ∃ cap, q.endsAt = some cap := by
  let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
  let history := logicalUpperRow lift isLeft rows i tape (seam.seed.left, seam.seed.right)
    (initializeUpperMergedRow lift isLeft rows seam.seed.left seam.seed.right i)
  have hSwitchOrd := (seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right).1
  have hSorted := (prepareUpperMergeTape_verified leftCaps rightCaps switches hLeft hRight hSwitchOrd).1
  have hRow := assembleUpperRows_lookup lift isLeft rows hRows leftCaps rightCaps seam tape rfl hSorted i
  have hEnd : ∃ t, ∀ m ∈ tape, m.ordinate ≤ t := by
    by_cases he : tape = []
    · exact ⟨0, by simp [he]⟩
    · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil tape he
      obtain ⟨last, _, hLast⟩ := tape.toFinset.exists_max_image UpperMergeMarker.ordinate ⟨m, List.mem_toFinset.mpr hm⟩
      exact ⟨last.ordinate, fun a ha => hLast a (List.mem_toFinset.mpr ha)⟩
  obtain ⟨t, ht⟩ := hEnd
  have hChron : UpperWriteChronology history t :=
    initialLogicalUpperRow_chronology lift isLeft rows i tape seam.seed.left seam.seed.right t hSorted ht
  rw [hRow] at hSplit
  exact hChron.finished_prefix_caps before after p hSplit

end ConvexLean.AreaEnvelope
