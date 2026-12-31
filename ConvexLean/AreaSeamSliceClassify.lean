import ConvexLean.AreaSeamBoundary

/-! Classify a child's slice at an ordinate of the seam. The constant
work update either discards the slice, retains it verbatim, or inserts
the opposite site's label. Only the active seam contacts need the last
operation away from tied events. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def classifySeamLeft {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ) :
    Counted (Option (BoundaryPiece V)) :=
  let x := line.eval y
  if ¬ p.westAllows y x then ⟨none, 24⟩
  else if p.east.any (fun bound => decide (bound.line.eval y ≤ x)) then ⟨some p, 32⟩
  else ⟨some (seamLeftBoundary p other line).out, 44⟩

def classifySeamRight {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ) :
    Counted (Option (BoundaryPiece V)) :=
  let x := line.eval y
  if ¬ p.eastAllows y x then ⟨none, 24⟩
  else if p.west.any (fun bound => decide (x ≤ bound.line.eval y)) then ⟨some p, 32⟩
  else ⟨some (seamRightBoundary p other line).out, 44⟩

def optionalSliceAllows {V : Type*} (y x : ℝ) : Option (BoundaryPiece V) → Prop
  | none => False
  | some p => p.allows y x

theorem classifySeamLeft_exact {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y x : ℝ) :
    optionalSliceAllows y x (classifySeamLeft p other line y).out ↔ p.allows y x ∧ x ≤ line.eval y := by
  by_cases hWest : p.westAllows y (line.eval y)
  · simp only [classifySeamLeft, hWest, not_true_eq_false, ite_false]
    cases he : p.east with
    | none =>
      simp [he, optionalSliceAllows, seamLeftBoundary, BoundaryPiece.allows, BoundaryPiece.eastAllows,
        BoundaryPiece.westAllows, and_assoc]
    | some bound =>
      by_cases hb : bound.line.eval y ≤ line.eval y
      · simp only [Option.any_some, decide_eq_true_eq, hb, ite_true, optionalSliceAllows]
        constructor
        · intro h
          exact ⟨h, (show x ≤ bound.line.eval y by simpa [BoundaryPiece.eastAllows, he] using h.2.2).trans hb⟩
        · exact And.left
      · have hRe : line.eval y ≤ bound.line.eval y := (lt_of_not_ge hb).le
        simp only [Option.any_some, decide_eq_true_eq, hb, ite_false, optionalSliceAllows]
        change WithinEnd p.endsAt y ∧ p.westAllows y x ∧ x ≤ line.eval y ↔ _
        constructor
        · rintro ⟨hEnd, hW, hx⟩
          exact ⟨⟨hEnd, hW, by simpa [BoundaryPiece.eastAllows, he] using hx.trans hRe⟩, hx⟩
        · rintro ⟨⟨hEnd, hW, _⟩, hx⟩
          exact ⟨hEnd, hW, hx⟩
  · simp only [classifySeamLeft, ite_eq_left hWest, optionalSliceAllows, false_iff]
    rintro ⟨hAllow, hx⟩
    apply hWest
    cases hw : p.west with
    | none => simp [BoundaryPiece.westAllows, hw]
    | some bound =>
      have h : bound.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, hw] using hAllow.2.1
      simpa [BoundaryPiece.westAllows, hw] using h.trans hx

theorem classifySeamRight_exact {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y x : ℝ) :
    optionalSliceAllows y x (classifySeamRight p other line y).out ↔ p.allows y x ∧ line.eval y ≤ x := by
  by_cases hEast : p.eastAllows y (line.eval y)
  · simp only [classifySeamRight, hEast, not_true_eq_false, ite_false]
    cases hw : p.west with
    | none =>
      simp only [Option.any_none, Bool.false_eq_true, ite_false, optionalSliceAllows]
      change WithinEnd p.endsAt y ∧ line.eval y ≤ x ∧ p.eastAllows y x ↔ _
      simp [BoundaryPiece.allows, BoundaryPiece.westAllows, hw]
      tauto
    | some bound =>
      by_cases hb : line.eval y ≤ bound.line.eval y
      · simp only [Option.any_some, decide_eq_true_eq, hb, ite_true, optionalSliceAllows]
        constructor
        · intro h
          exact ⟨h, hb.trans (show bound.line.eval y ≤ x by simpa [BoundaryPiece.westAllows, hw] using h.2.1)⟩
        · exact And.left
      · have hRe : bound.line.eval y ≤ line.eval y := (lt_of_not_ge hb).le
        simp only [Option.any_some, decide_eq_true_eq, hb, ite_false, optionalSliceAllows]
        change WithinEnd p.endsAt y ∧ line.eval y ≤ x ∧ p.eastAllows y x ↔ _
        constructor
        · rintro ⟨hEnd, hx, hE⟩
          exact ⟨⟨hEnd, by simpa [BoundaryPiece.westAllows, hw] using hRe.trans hx, hE⟩, hx⟩
        · rintro ⟨⟨hEnd, _, hE⟩, hx⟩
          exact ⟨hEnd, hx, hE⟩
  · simp only [classifySeamRight, ite_eq_left hEast, optionalSliceAllows, false_iff]
    rintro ⟨hAllow, hx⟩
    apply hEast
    cases he : p.east with
    | none => simp [BoundaryPiece.eastAllows, he]
    | some bound =>
      have h : x ≤ bound.line.eval y := by simpa [BoundaryPiece.eastAllows, he] using hAllow.2.2
      simpa [BoundaryPiece.eastAllows, he] using hx.trans h

theorem classifySeamLeft_misses {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ)
    (hEnd : WithinEnd p.endsAt y) (hMiss : ¬ p.allows y (line.eval y)) :
    (classifySeamLeft p other line y).out = none ∨ (classifySeamLeft p other line y).out = some p := by
  unfold classifySeamLeft
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hWest
    split
    · exact Or.inr rfl
    · rename_i hEast
      apply False.elim
      apply hMiss
      refine ⟨hEnd, not_not.mp hWest, ?_⟩
      cases he : p.east with
      | none => simp [BoundaryPiece.eastAllows, he]
      | some bound =>
        have h : ¬ bound.line.eval y ≤ line.eval y := by simpa [he] using hEast
        simpa [BoundaryPiece.eastAllows, he] using (lt_of_not_ge h).le

theorem classifySeamRight_misses {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ)
    (hEnd : WithinEnd p.endsAt y) (hMiss : ¬ p.allows y (line.eval y)) :
    (classifySeamRight p other line y).out = none ∨ (classifySeamRight p other line y).out = some p := by
  unfold classifySeamRight
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hEast
    split
    · exact Or.inr rfl
    · rename_i hWest
      apply False.elim
      apply hMiss
      refine ⟨hEnd, ?_, not_not.mp hEast⟩
      cases hw : p.west with
      | none => simp [BoundaryPiece.westAllows, hw]
      | some bound =>
        have h : ¬ line.eval y ≤ bound.line.eval y := by simpa [hw] using hWest
        simpa [BoundaryPiece.westAllows, hw] using (lt_of_not_ge h).le

end ConvexLean.AreaEnvelope
