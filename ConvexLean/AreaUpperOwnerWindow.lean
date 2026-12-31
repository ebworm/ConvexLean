import ConvexLean.AreaUpperTapeCut
import ConvexLean.AreaSeamMarkerCoverage

/-! Between its last visit and the next tape ordinate, a row has no
child cap or change of seam role. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem upperTape_owner_window {n : Nat} (tape : List (UpperMergeMarker n)) (owner : Fin n) (y : ℝ)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hOrdinary : ∀ m ∈ tape, m.ordinate ≠ y) :
    (∃ upper > y, ∀ m ∈ tape, m.ordinate < upper → ¬m.job.mentions owner) ∨
      ∃ before marker quiet after upper, tape = (before ++ marker :: quiet) ++ after ∧
        marker.ordinate < y ∧ y < upper ∧ marker.job.mentions owner ∧
        (∀ m ∈ before ++ marker :: quiet, m.ordinate ≤ y) ∧
        (∀ m ∈ quiet, ¬m.job.mentions owner) ∧
        (∀ m ∈ after, y < m.ordinate) ∧
        ∀ m ∈ tape, m.ordinate ∈ Set.Ioo marker.ordinate upper → ¬m.job.mentions owner := by
  obtain ⟨hCut, hBefore, hAfter⟩ := upperTape_cut tape y hSorted
  let front := upperTapeBefore tape y
  let tail := upperTapeAfter tape y
  have hTailOrd : tail.Pairwise (fun a b => a.ordinate ≤ b.ordinate) :=
    (List.pairwise_append.mp (hCut ▸ hSorted)).2.1
  have hUpper : ∃ upper > y, ∀ m ∈ tail, upper ≤ m.ordinate := by
    cases he : tail with
    | nil => exact ⟨y + 1, by linarith, by simp⟩
    | cons first rest =>
      have hFirst : first ∈ tail := he ▸ List.mem_cons_self
      have hNext := List.pairwise_cons.mp (he ▸ hTailOrd)
      refine ⟨first.ordinate, hAfter first hFirst, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact le_rfl
      · exact hNext.1 m hm
  obtain ⟨upper, hUpper, hAbove⟩ := hUpper
  rcases upperTape_last_touch front owner with hNever | ⟨before, marker, quiet, hFront, hMark, hQuiet⟩
  · refine Or.inl ⟨upper, hUpper, fun m hm ht => ?_⟩
    rw [hCut] at hm
    rcases List.mem_append.mp hm with hIn | hIn
    · exact hNever m hIn
    · exact False.elim (ht.not_ge (hAbove m hIn))
  · have hTape : tape = (before ++ marker :: quiet) ++ tail := hCut.trans (congrArg (· ++ tail) hFront)
    have hFirst : marker ∈ front := by rw [hFront]; simp
    have hTapeMark : marker ∈ tape := by rw [hCut]; exact List.mem_append_left _ hFirst
    have hMarkerLt := (hBefore marker hFirst).lt_of_ne (hOrdinary marker hTapeMark)
    have hOrdHead := (List.pairwise_append.mp (hTape ▸ hSorted)).1
    have hHead := (List.pairwise_append.mp hOrdHead).2.2
    refine Or.inr ⟨before, marker, quiet, tail, upper, hTape, hMarkerLt, hUpper, hMark, ?_, hQuiet, hAfter, ?_⟩
    · exact fun m hm => hBefore m (show m ∈ front from hFront.symm ▸ hm)
    · intro m hm hSpan
      rw [hTape] at hm
      rcases List.mem_append.mp hm with hIn | hIn
      · rcases List.mem_append.mp hIn with hEarly | hLater
        · exact False.elim (hSpan.1.not_ge (hHead m hEarly marker List.mem_cons_self))
        · rcases List.mem_cons.mp hLater with rfl | hQuietMem
          · exact False.elim (lt_irrefl _ hSpan.1)
          · exact hQuiet m hQuietMem
      · exact False.elim (hSpan.2.not_ge (hAbove m hIn))

theorem fullUpperRole_on_owner_window {n : Nat} (lift : Fin n → Lift) (run : FullUpperSweep n)
    (hChain : BridgeChain run.sweep.segments run.seed.ordinate) (last : BridgeSegment n)
    (hLast : run.sweep.segments.getLast? = some last) (hEnd : last.top = none)
    (site : Fin n) (lo hi a b : ℝ) (ha : a ∈ Set.Ioo lo hi) (hb : b ∈ Set.Ioo lo hi)
    (hGap : ∀ m ∈ (seamSwitchMarkers run.seed.left run.seed.right run.sweep.segments).out,
      m.ordinate ∈ Set.Ioo lo hi → ¬m.job.mentions site) :
    seamRole (fullUpperBridgeAt lift run a).left (fullUpperBridgeAt lift run a).right site =
      seamRole (fullUpperBridgeAt lift run b).left (fullUpperBridgeAt lift run b).right site := by
  by_cases hab : a ≤ b
  · exact fullUpperBridgeAt_role_const lift run hChain last hLast hEnd site a b hab
      (fun m hm h => hGap m hm ⟨ha.1.trans_le h.1, h.2.trans_lt hb.2⟩)
  · exact (fullUpperBridgeAt_role_const lift run hChain last hLast hEnd site b a (le_of_not_ge hab)
      (fun m hm h => hGap m hm ⟨hb.1.trans_le h.1, h.2.trans_lt ha.2⟩)).symm

end ConvexLean.AreaEnvelope
