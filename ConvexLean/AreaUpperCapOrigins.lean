import ConvexLean.AreaUpperAssembledReplay
import ConvexLean.AreaUpperCapRequests

/-! Every finite stored cap was written by an original tape job at
that ordinate which addressed the row. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem appendUpperMergedRow_cap_origin {n : Nat} (row : UpperMergedRow n) (ordinate : ℝ)
    (picked : Option (BoundaryPiece (Fin n))) (p : BoundaryPiece (Fin n))
    (hMem : p ∈ (appendUpperMergedRow row ordinate picked).out.1.closedRev) :
    p ∈ row.closedRev ∨ p.endsAt = some ordinate := by
  cases picked with
  | none => exact Or.inl hMem
  | some q =>
    cases he : row.openPiece with
    | none => exact Or.inl (by simpa only [appendUpperMergedRow, he] using hMem)
    | some old =>
      simp only [appendUpperMergedRow, he] at hMem
      split at hMem
      · exact Or.inl hMem
      · split at hMem
        · exact Or.inl hMem
        · rcases List.mem_cons.mp hMem with rfl | hm
          · exact Or.inr rfl
          · exact Or.inl hm

theorem logicalUpperRow_cap_origin {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) (tape : List (UpperMergeMarker n))
    (pair : Fin n × Fin n) (row : UpperMergedRow n) (p : BoundaryPiece (Fin n)) (cap : ℝ)
    (hMem : p ∈ (logicalUpperRow lift isLeft rows i tape pair row).closedRev) (hCap : p.endsAt = some cap) :
    p ∈ row.closedRev ∨ ∃ marker ∈ tape, marker.ordinate = cap ∧ marker.job.mentions i := by
  induction tape generalizing pair row with
  | nil => exact Or.inl hMem
  | cons marker tail ih =>
    let outgoing := marker.job.outgoingPair pair
    let picked := upperRowObservation lift isLeft rows outgoing.1 outgoing.2 i marker.ordinate
    simp only [logicalUpperRow] at hMem
    by_cases he : marker.job.mentions i
    · rw [ite_eq_left he] at hMem
      rcases ih outgoing (appendUpperMergedRow row marker.ordinate picked).out.1 hMem with hWritten | ⟨m, hm, hy, hMentions⟩
      · rcases appendUpperMergedRow_cap_origin row marker.ordinate picked p hWritten with hOld | hNew
        · exact Or.inl hOld
        · exact Or.inr ⟨marker, List.mem_cons_self, Option.some.inj (hNew.symm.trans hCap), he⟩
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hy, hMentions⟩
    · rw [ite_eq_right he] at hMem
      rcases ih outgoing row hMem with hOld | ⟨m, hm, hy, hMentions⟩
      · exact Or.inl hOld
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hy, hMentions⟩

theorem assembledUpperRows_cap_requested {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (leftCaps rightCaps : List (UpperMergeMarker n))
    (seam : FullUpperSweep n) (hChain : BridgeChain seam.sweep.segments seam.seed.ordinate)
    (hLeft : leftCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hRight : rightCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) (i : Fin n) (p : BoundaryPiece (Fin n)) (cap : ℝ)
    (hMem : p ∈ ((assembleUpperRows lift isLeft rows leftCaps rightCaps seam).out.rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hCap : p.endsAt = some cap) :
    let tape := (prepareUpperMergeTape leftCaps rightCaps
      (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out).out
    (cap, i) ∈ (expandUpperCapRequests tape).out := by
  classical
  let switches := (seamSwitchMarkers seam.seed.left seam.seed.right seam.sweep.segments).out
  let tape := (prepareUpperMergeTape leftCaps rightCaps switches).out
  let initial := initializeUpperMergedRow lift isLeft rows seam.seed.left seam.seed.right i
  let history := logicalUpperRow lift isLeft rows i tape (seam.seed.left, seam.seed.right) initial
  have hSwitchOrd := (seamSwitchMarkers_verified seam.sweep.segments seam.seed.ordinate hChain seam.seed.left seam.seed.right).1
  have hSorted := (prepareUpperMergeTape_verified leftCaps rightCaps switches hLeft hRight hSwitchOrd).1
  have hRead := assembleUpperRows_lookup lift isLeft rows hRows leftCaps rightCaps seam tape rfl hSorted i
  have hFinal : ∃ t, UpperWriteChronology history t := by
    by_cases hEmpty : tape = []
    · exact ⟨0, initialLogicalUpperRow_chronology lift isLeft rows i tape seam.seed.left seam.seed.right 0 hSorted (by simp [hEmpty])⟩
    · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil tape hEmpty
      obtain ⟨last, _, hMax⟩ := tape.toFinset.exists_max_image UpperMergeMarker.ordinate ⟨m, List.mem_toFinset.mpr hm⟩
      exact ⟨last.ordinate, initialLogicalUpperRow_chronology lift isLeft rows i tape seam.seed.left seam.seed.right
        last.ordinate hSorted (fun k hk => hMax k (List.mem_toFinset.mpr hk))⟩
  obtain ⟨t, hChron⟩ := hFinal
  rw [hRead] at hMem
  have hClosed : p ∈ history.closedRev := by
    rcases List.mem_append.mp hMem with hIn | hOpen
    · exact List.mem_reverse.mp hIn
    · have hOpen' : history.openPiece = some p := by simpa only [Option.mem_toList] using hOpen
      have hBad : (none : Option ℝ) = some cap := (hChron.openEnd p hOpen').symm.trans hCap
      cases hBad
  have hSource := logicalUpperRow_cap_origin lift isLeft rows i tape (seam.seed.left, seam.seed.right) initial p cap hClosed hCap
  have hInitial : initial.closedRev = [] := rfl
  rw [hInitial] at hSource
  exact ((expandUpperCapRequests_verified tape hSorted).2.1 (cap, i)).mpr (hSource.resolve_left List.not_mem_nil)

end ConvexLean.AreaEnvelope
