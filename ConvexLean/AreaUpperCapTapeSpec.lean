import ConvexLean.AreaUpperMergeTape
import ConvexLean.AreaStrictOrdinateDomain
import ConvexLean.AreaIndexedBoundaryReads

/-! Away from a site's cap markers, its child cursor and the feasibility
of its vertical slice are constant. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

structure UpperChildCapTape {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) (tape : List (UpperMergeMarker n)) : Prop where
  sorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)
  owners : ∀ m ∈ tape, ∃ i ∈ block, m.job = .childCap i
  pieceCap : ∀ i ∈ block, ∀ p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining, ∀ y,
    p.endsAt = some y → (⟨y, .childCap i⟩ : UpperMergeMarker n) ∈ tape
  domainCap : ∀ i ∈ block, ∀ y ∈ frontier (upperOrdinateDomain (lift '' (block : Set (Fin n))) (lift i)),
    (⟨y, .childCap i⟩ : UpperMergeMarker n) ∈ tape

private theorem advanceBoundaryWithoutCaps {V : Type*} (pieces : List (BoundaryPiece V)) (previous : Option (BoundaryPiece V))
    (a b : ℝ) (hSame : ∀ p ∈ pieces, p.passed a = p.passed b) :
    (advanceBoundaryWithPrevious a pieces previous).out = (advanceBoundaryWithPrevious b pieces previous).out := by
  induction pieces generalizing previous with
  | nil => rfl
  | cons p tail ih =>
    have hp := hSame p List.mem_cons_self
    have hTail := fun q hq => hSame q (List.mem_cons_of_mem _ hq)
    by_cases he : p.passed a = true
    · simp only [advanceBoundaryWithPrevious, ite_eq_left he, ite_eq_left (hp.symm.trans he)]
      exact ih (some p) hTail
    · have hn : ¬ p.passed b = true := fun h => he (hp.trans h)
      simp only [advanceBoundaryWithPrevious, ite_eq_right he, ite_eq_right hn]

theorem UpperChildCapTape.cursor_gap {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) (tape : List (UpperMergeMarker n))
    (hTape : UpperChildCapTape lift block rows tape) (i : Fin n) (hi : i ∈ block) (lo high : ℝ)
    (hNo : ∀ y ∈ Set.Ioo lo high, (⟨y, .childCap i⟩ : UpperMergeMarker n) ∉ tape)
    (a b : ℝ) (ha : a ∈ Set.Ioo lo high) (hb : b ∈ Set.Ioo lo high) :
    boundaryCursorAt rows a i = boundaryCursorAt rows b i := by
  apply advanceBoundaryWithoutCaps
  intro p hp
  cases he : p.endsAt with
  | none => simp [BoundaryPiece.passed, he]
  | some y =>
    have hOut : y ∉ Set.Ioo lo high := fun h => hNo y h (hTape.pieceCap i hi p hp y he)
    by_cases hLow : y ≤ lo
    · simp [BoundaryPiece.passed, he, hLow.trans ha.1.le, hLow.trans hb.1.le]
    · have hHigh : high ≤ y := le_of_not_gt (fun h => hOut ⟨lt_of_not_ge hLow, h⟩)
      simp [BoundaryPiece.passed, he, (ha.2.trans_le hHigh).not_ge, (hb.2.trans_le hHigh).not_ge]

theorem UpperChildCapTape.domain_gap {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) (tape : List (UpperMergeMarker n))
    (hTape : UpperChildCapTape lift block rows tape) (i : Fin n) (hi : i ∈ block) (lo high : ℝ)
    (hNo : ∀ y ∈ Set.Ioo lo high, (⟨y, .childCap i⟩ : UpperMergeMarker n) ∉ tape) :
    Set.Ioo lo high ⊆ upperOrdinateDomain (lift '' (block : Set (Fin n))) (lift i) ∨
      Disjoint (Set.Ioo lo high) (upperOrdinateDomain (lift '' (block : Set (Fin n))) (lift i)) :=
  upperOrdinateDomain_constant_off_frontier _ _ ((Finset.finite_toSet block).image lift)
    (Set.disjoint_left.mpr fun y hy hFront => hNo y hy (hTape.domainCap i hi y hFront))

theorem UpperChildCapTape.cursor_right_of_marker {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) (tape : List (UpperMergeMarker n))
    (hTape : UpperChildCapTape lift block rows tape) (i : Fin n) (hi : i ∈ block) (start stop y : ℝ)
    (hy : y ∈ Set.Ico start stop)
    (hNo : ∀ z ∈ Set.Ioo start stop, (⟨z, .childCap i⟩ : UpperMergeMarker n) ∉ tape) :
    boundaryCursorAt rows start i = boundaryCursorAt rows y i := by
  apply advanceBoundaryWithoutCaps
  intro p hp
  cases he : p.endsAt with
  | none => simp [BoundaryPiece.passed, he]
  | some z =>
    by_cases hEarly : z ≤ start
    · simp [BoundaryPiece.passed, he, hEarly, hEarly.trans hy.1]
    · have hLate : stop ≤ z := le_of_not_gt fun h =>
        hNo z ⟨lt_of_not_ge hEarly, h⟩ (hTape.pieceCap i hi p hp z he)
      simp [BoundaryPiece.passed, he, hEarly, (hy.2.trans_le hLate).not_ge]

theorem UpperChildCapTape.cursor_before_first {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) (tape : List (UpperMergeMarker n))
    (hTape : UpperChildCapTape lift block rows tape) (i : Fin n) (hi : i ∈ block) (y : ℝ)
    (hNo : ∀ z ≤ y, (⟨z, .childCap i⟩ : UpperMergeMarker n) ∉ tape) :
    boundaryCursorAt rows y i = rows.getD i.val (emptyBoundaryCursor _) := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  change (advanceBoundaryWithPrevious y row.remaining row.previous).out = row
  cases he : row.remaining with
  | nil => simpa only [advanceBoundaryWithPrevious, he] using (show (⟨row.previous, row.remaining⟩ : BoundaryCursorData _) = row by cases row; rfl)
  | cons p tail =>
    have hp : p ∈ row.remaining := he ▸ List.mem_cons_self
    have hPass : p.passed y = false := by
      cases hEnd : p.endsAt with
      | none => simp [BoundaryPiece.passed, hEnd]
      | some z =>
        have hAfter : ¬z ≤ y := fun h => hNo z h (hTape.pieceCap i hi p hp z hEnd)
        simp [BoundaryPiece.passed, hEnd, hAfter]
    simp only [advanceBoundaryWithPrevious, hPass, Bool.false_eq_true, ite_false]
    rw [← he]

end ConvexLean.AreaEnvelope
