import ConvexLean.VisibilityParentSearch
import ConvexLean.VisibilityTreeParents

/-! A binary search finds the exact run endpoint in the cyclic root order. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ}

def sameParentAt (C : BoundaryOrder n) (parent : Fin n → ParentMap n) (target start : Fin n) (i : ℕ) : Bool :=
  if hi : i < n then
    decide (parent (C.fromRoot target ⟨i, hi⟩) target = parent (C.fromRoot target start) target)
  else false

theorem sameParentAt_rank (C : BoundaryOrder n) (parent : Fin n → ParentMap n) (target start i : Fin n) :
    sameParentAt C parent target start i.val = true ↔
      parent (C.fromRoot target i) target = parent (C.fromRoot target start) target := by
  simp only [sameParentAt, dite_eq_left i.isLt, decide_eq_true_eq]

def parentRunLast (C : BoundaryOrder n) (parent : Fin n → ParentMap n) (target start : Fin n) : Counted ℕ :=
  searchParentRun (sameParentAt C parent target start) (n.log2 + 1) start.val n

theorem parentRunLast_steps (C : BoundaryOrder n) (parent : Fin n → ParentMap n) (target start : Fin n) :
    (parentRunLast C parent target start).steps ≤ 16 * (n.log2 + 1) + 4 := searchParentRun_steps _ _ _ _

theorem parentRunLast_correct (C : BoundaryOrder n) (parent : Fin n → ParentMap n) (target start : Fin n)
    (hStart : 0 < start.val)
    (hIntervals : ∀ i j k : Fin n, 0 < i.val → i < j → j < k →
      parent (C.fromRoot target i) target = parent (C.fromRoot target k) target →
      parent (C.fromRoot target i) target = parent (C.fromRoot target j) target) :
    let last := (parentRunLast C parent target start).out
    start.val ≤ last ∧ last < n ∧
    ∀ i : Fin n, start ≤ i →
      (parent (C.fromRoot target i) target = parent (C.fromRoot target start) target ↔ i.val ≤ last) := by
  let same := sameParentAt C parent target start
  have hLo : same start.val = true := (sameParentAt_rank C parent target start start).mpr rfl
  have hHi : same n = false := by simp [same, sameParentAt]
  have hWidth : n - start.val ≤ 2 ^ (n.log2 + 1) := (Nat.sub_le _ _).trans Nat.lt_log2_self.le
  obtain ⟨hBeg, hEnd, hLast, hNext⟩ := searchParentRun_verified same (n.log2 + 1) _ _ start.isLt hWidth hLo hHi
  let last := (parentRunLast C parent target start).out
  change start.val ≤ last at hBeg
  change last + 1 ≤ n at hEnd
  change same last = true at hLast
  change same (last + 1) = false at hNext
  let finish : Fin n := ⟨last, by omega⟩
  have hFinish : parent (C.fromRoot target finish) target = parent (C.fromRoot target start) target :=
    (sameParentAt_rank C parent target start finish).mp hLast
  refine ⟨hBeg, finish.isLt, ?_⟩
  intro i hi
  constructor
  · intro hSame
    by_contra! hMore
    let after : Fin n := ⟨last + 1, by have h := i.isLt; omega⟩
    have hNot : parent (C.fromRoot target after) target ≠ parent (C.fromRoot target start) target := by
      intro h
      exact Bool.false_ne_true (hNext.symm.trans ((sameParentAt_rank C parent target start after).mpr h))
    by_cases atEnd : i = after
    · exact hNot (atEnd ▸ hSame)
    · have hBefore : start < after := show start.val < last + 1 by omega
      have hBetween : after < i := by
        have hDiff : i.val ≠ last + 1 := fun e => atEnd (Fin.ext e)
        change last + 1 < i.val
        omega
      exact hNot (hIntervals start after i hStart hBefore hBetween hSame.symm).symm
  · intro hLe
    rcases eq_or_lt_of_le hi with rfl | hBefore
    · rfl
    rcases lt_or_eq_of_le hLe with hStrict | hEq
    · exact (hIntervals start i finish hStart hBefore hStrict hFinish.symm).symm
    · have hI : i = finish := Fin.ext hEq
      exact hI.symm ▸ hFinish

theorem rootParentRunLast_correct {P : Input n} {R : Set Point}
    (C : BoundaryOrder n) (trees : ∀ r : Fin n, RootPaths P R r) (hNoCrossing : BoundaryNoncrossing C trees)
    (target start : Fin n) (hStart : 0 < start.val) :
    let last := (parentRunLast C (rootParents trees) target start).out
    start.val ≤ last ∧ last < n ∧
    ∀ i : Fin n, start ≤ i →
      (rootParents trees (C.fromRoot target i) target = rootParents trees (C.fromRoot target start) target ↔ i.val ≤ last) :=
  parentRunLast_correct C (rootParents trees) target start hStart
    (rootParents_intervals C trees hNoCrossing target)

end ConvexLean.PolygonVisibility.ParentJournal
