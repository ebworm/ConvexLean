import ConvexLean.AreaUpperRowFinishSemantics

/-! Cut a sorted tape at a query ordinate, then locate the last marker in
the prefix that addressed a given row. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def upperTapeBefore {n : Nat} (tape : List (UpperMergeMarker n)) (y : ℝ) : List (UpperMergeMarker n) :=
  tape.takeWhile fun m => decide (m.ordinate ≤ y)

def upperTapeAfter {n : Nat} (tape : List (UpperMergeMarker n)) (y : ℝ) : List (UpperMergeMarker n) :=
  tape.dropWhile fun m => decide (m.ordinate ≤ y)

theorem upperTape_cut {n : Nat} (tape : List (UpperMergeMarker n)) (y : ℝ)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) :
    tape = upperTapeBefore tape y ++ upperTapeAfter tape y ∧
      (∀ m ∈ upperTapeBefore tape y, m.ordinate ≤ y) ∧ (∀ m ∈ upperTapeAfter tape y, y < m.ordinate) := by
  induction tape with
  | nil => simp [upperTapeBefore, upperTapeAfter]
  | cons a tail ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    by_cases he : a.ordinate ≤ y
    · obtain ⟨hParts, hBefore, hAfter⟩ := ih hTail
      refine ⟨?_, ?_, ?_⟩
      · simp only [upperTapeBefore, upperTapeAfter, List.takeWhile_cons, List.dropWhile_cons, decide_eq_true_eq, he, ite_true]
        exact congrArg (List.cons a) hParts
      · intro m hm
        simp only [upperTapeBefore, List.takeWhile_cons, decide_eq_true_eq, he, ite_true] at hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact he
        · exact hBefore m hm
      · simpa only [upperTapeAfter, List.dropWhile_cons, decide_eq_true_eq, he, ite_true] using hAfter
    · simp only [upperTapeBefore, upperTapeAfter, List.takeWhile_cons, List.dropWhile_cons, decide_eq_true_eq, he, ite_false,
        List.nil_append, List.not_mem_nil, false_implies, implies_true, true_and]
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact lt_of_not_ge he
      · exact (lt_of_not_ge he).trans_le (hHead m hm)

theorem upperTape_last_touch {n : Nat} (tape : List (UpperMergeMarker n)) (i : Fin n) :
    (∀ m ∈ tape, ¬m.job.mentions i) ∨
      ∃ before marker gap, tape = before ++ marker :: gap ∧ marker.job.mentions i ∧ ∀ m ∈ gap, ¬m.job.mentions i := by
  induction tape with
  | nil => exact Or.inl (by simp)
  | cons marker tail ih =>
    rcases ih with hNo | ⟨before, last, gap, he, hMention, hGap⟩
    · by_cases h : marker.job.mentions i
      · exact Or.inr ⟨[], marker, tail, rfl, h, hNo⟩
      · exact Or.inl fun m hm => (List.mem_cons.mp hm).elim (fun he => he.symm ▸ h) (hNo m)
    · exact Or.inr ⟨marker :: before, last, gap, congrArg (List.cons marker) he, hMention, hGap⟩

end ConvexLean.AreaEnvelope
