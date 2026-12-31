import ConvexLean.AreaBoundaryEventRows

/-! On either side of an event, an ordered boundary cursor reads either
the current piece or its stored predecessor. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

def BoundaryPiece.endsBefore {V : Type*} (a b : BoundaryPiece V) : Prop :=
  ∀ x z : ℝ, a.endsAt = some x → b.endsAt = some z → x < z

private theorem boundary_not_passed_near {V : Type*} (center : ℝ) (p : BoundaryPiece V)
    (hNot : p.passed center = false) :
    ∃ δ > 0, ∀ y, |y - center| < δ → p.passed y = false := by
  cases he : p.endsAt with
  | none => exact ⟨1, zero_lt_one, fun y _ => by simp [BoundaryPiece.passed, he]⟩
  | some endY =>
    have hEdge : center < endY := lt_of_not_ge (by simpa [BoundaryPiece.passed, he] using hNot)
    refine ⟨endY - center, sub_pos.mpr hEdge, fun y hy => ?_⟩
    have hUpper := (abs_lt.mp hy).2
    have hY : y < endY := by linarith
    simp [BoundaryPiece.passed, he, hY.not_ge]

private theorem adjacent_when_head_ends {V : Type*} (center : ℝ) (first : BoundaryPiece V)
    (tail : List (BoundaryPiece V)) (hOrder : (first :: tail).Pairwise BoundaryPiece.endsBefore)
    (before : Option (BoundaryPiece V)) (hAtCenter : first.endsAt = some center) :
    let cursor := (advanceBoundaryWithPrevious center (first :: tail) before).out
    ∃ δ > 0, ∀ y, |y - center| < δ → ∀ p,
      (advanceBoundary y (first :: tail)).out.head? = some p → cursor.previous = some p ∨ cursor.remaining.head? = some p := by
  have hPast : first.passed center = true := by simp [BoundaryPiece.passed, hAtCenter]
  cases tail with
  | nil =>
    refine ⟨1, zero_lt_one, fun y _ p hp => ?_⟩
    by_cases hy : center ≤ y
    · have hGone : first.passed y = true := by simp [BoundaryPiece.passed, hAtCenter, hy]
      simp [advanceBoundary, hGone] at hp
    · have hKeep : first.passed y = false := by simp [BoundaryPiece.passed, hAtCenter, hy]
      refine Or.inl ?_
      simpa [advanceBoundaryWithPrevious, hPast, advanceBoundary, hKeep] using hp
  | cons second rest =>
    have hSecond : second.passed center = false := by
      cases hs : second.endsAt with
      | none => simp [BoundaryPiece.passed, hs]
      | some z =>
        have hStrict := (List.pairwise_cons.mp hOrder).1 second List.mem_cons_self center z hAtCenter hs
        simp [BoundaryPiece.passed, hs, hStrict.not_ge]
    obtain ⟨δ, hδ, hNear⟩ := boundary_not_passed_near center second hSecond
    refine ⟨δ, hδ, fun y hy p hp => ?_⟩
    by_cases hAfter : center ≤ y
    · have hGone : first.passed y = true := by simp [BoundaryPiece.passed, hAtCenter, hAfter]
      have hKeep := hNear y hy
      refine Or.inr ?_
      simpa [advanceBoundaryWithPrevious, hPast, hSecond, advanceBoundary, hGone, hKeep] using hp
    · have hKeep : first.passed y = false := by simp [BoundaryPiece.passed, hAtCenter, hAfter]
      refine Or.inl ?_
      simpa [advanceBoundaryWithPrevious, hPast, hSecond, advanceBoundary, hKeep] using hp

theorem boundary_cursor_adjacent_pieces {V : Type*} (center : ℝ) (pieces : List (BoundaryPiece V))
    (hOrder : pieces.Pairwise BoundaryPiece.endsBefore) (before : Option (BoundaryPiece V)) :
    let cursor := (advanceBoundaryWithPrevious center pieces before).out
    ∃ δ > 0, ∀ y, |y - center| < δ → ∀ p,
      (advanceBoundary y pieces).out.head? = some p → cursor.previous = some p ∨ cursor.remaining.head? = some p := by
  induction pieces generalizing before with
  | nil => exact ⟨1, zero_lt_one, fun _ _ _ h => by simp [advanceBoundary] at h⟩
  | cons first tail ih =>
    by_cases hAtCenter : first.endsAt = some center
    · exact adjacent_when_head_ends center first tail hOrder before hAtCenter
    by_cases hPassed : first.passed center = true
    · obtain ⟨e, he, hEarly⟩ : ∃ e, first.endsAt = some e ∧ e < center := by
        cases h : first.endsAt with
        | none => simp [BoundaryPiece.passed, h] at hPassed
        | some e =>
          have hLe : e ≤ center := by simpa [BoundaryPiece.passed, h] using hPassed
          exact ⟨e, rfl, hLe.lt_of_ne (fun he => hAtCenter (h.trans (congrArg some he)))⟩
      obtain ⟨δ, hδ, hTail⟩ := ih hOrder.of_cons (some first)
      refine ⟨min δ (center - e), lt_min hδ (sub_pos.mpr hEarly), fun y hy p hp => ?_⟩
      have hyNear := hy.trans_le (min_le_left _ _)
      have hyLater := (abs_lt.mp (hy.trans_le (min_le_right _ _))).1
      have hY : e ≤ y := by linarith
      have hGone : first.passed y = true := by simp [BoundaryPiece.passed, he, hY]
      simp only [advanceBoundary, ite_eq_left hGone] at hp
      simpa only [advanceBoundaryWithPrevious, ite_eq_left hPassed] using hTail y hyNear p hp
    · have hStill : first.passed center = false := Bool.eq_false_iff.mpr hPassed
      obtain ⟨δ, hδ, hNear⟩ := boundary_not_passed_near center first hStill
      refine ⟨δ, hδ, fun y hy p hp => Or.inr ?_⟩
      simpa [advanceBoundaryWithPrevious, hStill, advanceBoundary, hNear y hy] using hp

def adjacentBoundarySlices_of_directory {n : Nat} (lift : Fin n → Lift) (S : Set Lift) (owner : Fin n)
    (center : ℝ) (pieces : List (BoundaryPiece (Fin n))) (before : Option (BoundaryPiece (Fin n)))
    (hOrder : pieces.Pairwise BoundaryPiece.endsBefore)
    (hDirectory : ∀ y x, (∀ w ∈ S, value (x, y) w ≤ value (x, y) (lift owner)) →
      ∃ piece, (advanceBoundary y pieces).out.head? = some piece ∧ BoundarySlice lift S owner piece y) :
    AdjacentBoundarySlices lift S owner (advanceBoundaryWithPrevious center pieces before).out center := by
  have hWitness := boundary_cursor_adjacent_pieces center pieces hOrder before
  let δ := Classical.choose hWitness
  have hNear := Classical.choose_spec hWitness
  refine ⟨δ, hNear.1, fun y _ hy x hBest => ?_⟩
  obtain ⟨piece, hp, hSlice⟩ := hDirectory y x hBest
  exact ⟨piece, hNear.2 y hy piece hp, hSlice⟩

end ConvexLean.AreaEnvelope
