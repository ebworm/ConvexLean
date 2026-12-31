import ConvexLean.AreaUpperWriteChronology

/-! Later row writes preserve the bounds at an already processed
ordinate, although they may close its piece at a later marker. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private theorem advanceBoundary_append {V : Type*} (y : ℝ) (left right : List (BoundaryPiece V)) :
    (advanceBoundary y (left ++ right)).out =
      if (advanceBoundary y left).out = [] then (advanceBoundary y right).out else (advanceBoundary y left).out ++ right := by
  induction left with
  | nil => simp [advanceBoundary]
  | cons p left ih =>
    by_cases hp : p.passed y = true
    · simpa only [List.cons_append, advanceBoundary, ite_eq_left hp] using ih
    · simp [List.cons_append, advanceBoundary, hp]

def sameHorizontalBounds {V : Type*} (a b : BoundaryPiece V) : Prop := a.west = b.west ∧ a.east = b.east

def UpperRowObserved {n : Nat} (r : UpperMergedRow n) (y : ℝ) (bound : BoundaryPiece (Fin n)) : Prop :=
  (∃ p, (advanceBoundary y r.closedRev.reverse).out.head? = some p ∧ sameHorizontalBounds p bound) ∨
    ((advanceBoundary y r.closedRev.reverse).out = [] ∧
      (∀ t, r.began = some t → t ≤ y) ∧ ∃ p, r.openPiece = some p ∧ sameHorizontalBounds p bound)

theorem upperRowObserved_read {n : Nat} (r : UpperMergedRow n) (y : ℝ) (bound : BoundaryPiece (Fin n))
    (hOpen : ∀ p, r.openPiece = some p → p.endsAt = none) (h : UpperRowObserved r y bound) :
    ∃ p, (advanceBoundary y (r.closedRev.reverse ++ r.openPiece.toList)).out.head? = some p ∧ sameHorizontalBounds p bound := by
  rw [advanceBoundary_append]
  rcases h with ⟨p, hp, hSame⟩ | ⟨hClosed, _, p, hP, hSame⟩
  · have hNonempty : (advanceBoundary y r.closedRev.reverse).out ≠ [] := fun he => by simp [he] at hp
    refine ⟨p, ?_, hSame⟩
    rw [ite_eq_right hNonempty]
    cases h : (advanceBoundary y r.closedRev.reverse).out with
    | nil => exact (hNonempty h).elim
    | cons head tail => simpa [h] using hp
  · rw [ite_eq_left hClosed, hP]
    have hPass : p.passed y = false := by simp [BoundaryPiece.passed, hOpen p hP]
    exact ⟨p, by simp [advanceBoundary, hPass], hSame⟩

private theorem upperRowObserved_close {n : Nat} (r : UpperMergedRow n) (y t : ℝ) (ht : y < t)
    (bound old next : BoundaryPiece (Fin n)) (hOld : r.openPiece = some old) (h : UpperRowObserved r y bound) :
    UpperRowObserved ⟨{old with endsAt := some t} :: r.closedRev, some next, some t, true⟩ y bound := by
  let closed := {old with endsAt := some t}
  apply Or.inl
  change ∃ p, (advanceBoundary y (closed :: r.closedRev).reverse).out.head? = some p ∧ sameHorizontalBounds p bound
  rw [List.reverse_cons, advanceBoundary_append]
  rcases h with ⟨p, hp, hSame⟩ | ⟨hDone, _, p, hp, hSame⟩
  · have hNonempty : (advanceBoundary y r.closedRev.reverse).out ≠ [] := fun he => by simp [he] at hp
    refine ⟨p, ?_, hSame⟩
    rw [ite_eq_right hNonempty]
    cases h : (advanceBoundary y r.closedRev.reverse).out with
    | nil => exact (hNonempty h).elim
    | cons head tail => simpa [h] using hp
  · have hEq : old = p := Option.some.inj (hOld.symm.trans hp)
    have hPass : closed.passed y = false := by simp [closed, BoundaryPiece.passed, ht.not_ge]
    exact ⟨closed, by simp [hDone, advanceBoundary, hPass], by simpa [sameHorizontalBounds, closed, hEq] using hSame⟩

theorem appendUpperMergedRow_observed {n : Nat} (r : UpperMergedRow n) (y t : ℝ) (ht : y < t)
    (bound : BoundaryPiece (Fin n)) (next : Option (BoundaryPiece (Fin n))) (h : UpperRowObserved r y bound) :
    UpperRowObserved (appendUpperMergedRow r t next).out.1 y bound := by
  cases next with
  | none => exact h
  | some p =>
    cases hOpen : r.openPiece with
    | none =>
      simp only [appendUpperMergedRow, hOpen]
      rcases h with h | ⟨_, _, q, hQ, _⟩
      · exact Or.inl h
      · rw [hOpen] at hQ
        cases hQ
    | some old =>
      by_cases hSame : p.west = old.west ∧ p.east = old.east
      · simp only [appendUpperMergedRow, hOpen, ite_eq_left hSame]
        rcases h with h | ⟨hClosed, hBegan, q, hQ, hBounds⟩
        · exact Or.inl h
        · exact Or.inr ⟨hClosed, hBegan, q, hOpen.symm.trans hQ, hBounds⟩
      · by_cases hBegan : r.began = some t
        · simp only [appendUpperMergedRow, hOpen, ite_eq_right hSame, ite_eq_left hBegan]
          rcases h with h | ⟨_, hTime, _, _, _⟩
          · exact Or.inl h
          · exact (ht.not_ge (hTime t hBegan)).elim
        · simp only [appendUpperMergedRow, hOpen, ite_eq_right hSame, ite_eq_right hBegan]
          exact upperRowObserved_close r y t ht bound old {p with endsAt := none} hOpen h

end ConvexLean.AreaEnvelope
