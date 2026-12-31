import ConvexLean.AreaBoundaryPredecessor

/-! Advance one indexed boundary and read the candidate contacts from its
two adjacent pieces. The remaining boundary work is a telescoping budget. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped BigOperators Classical

def emptyBoundaryCursor (V : Type*) : BoundaryCursorData V := ⟨none, []⟩

def indexedBoundaryWork (n : Nat) (rows : Array (BoundaryCursorData (Fin n))) : Nat :=
  ∑ i : Fin n, (rows.getD i.val (emptyBoundaryCursor _)).remaining.length

def seekBoundaryContacts {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (y : ℝ)
    (eligible : Fin n → Bool) (v : Fin n) : Counted (Array (BoundaryCursorData (Fin n)) × List (Fin n)) :=
  let old := rows.getD v.val (emptyBoundaryCursor _)
  let new := advanceBoundaryWithPrevious y old.remaining old.previous
  let labels := collectBoundaryLabels new.out eligible v
  ⟨(rows.setIfInBounds v.val new.out, labels.out), new.steps + labels.steps + 20⟩

def boundaryContactRow {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (y : ℝ)
    (eligible : Fin n → Bool) (v : Fin n) : List (Fin n) :=
  let old := rows.getD v.val (emptyBoundaryCursor _)
  let new := advanceBoundaryWithPrevious y old.remaining old.previous
  (collectBoundaryLabels new.out eligible v).out

theorem boundaryContactRow_length {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (y : ℝ)
    (eligible : Fin n → Bool) (v : Fin n) : (boundaryContactRow rows y eligible v).length ≤ 4 :=
  collectBoundaryLabels_length _ _ _

theorem seekBoundaryContacts_lookup {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (y : ℝ) (eligible : Fin n → Bool) (v i : Fin n) :
    let r := seekBoundaryContacts rows y eligible v
    let old := rows.getD v.val (emptyBoundaryCursor _)
    r.out.1.size = n ∧ r.out.1.getD i.val (emptyBoundaryCursor _) =
      if i = v then (advanceBoundaryWithPrevious y old.remaining old.previous).out else rows.getD i.val (emptyBoundaryCursor _) := by
  let old := rows.getD v.val (emptyBoundaryCursor _)
  let next := (advanceBoundaryWithPrevious y old.remaining old.previous).out
  have hI : i.val < rows.size := i.isLt.trans_eq hSize.symm
  have hAfter : i.val < (rows.setIfInBounds v.val next).size := by simpa using hI
  change (rows.setIfInBounds v.val next).size = n ∧
    (rows.setIfInBounds v.val next).getD i.val (emptyBoundaryCursor _) =
      if i = v then next else rows.getD i.val (emptyBoundaryCursor _)
  refine ⟨by simpa using hSize, ?_⟩
  rw [← Array.getElem_eq_getD (h := hAfter)]
  by_cases he : i = v
  · subst i
    rw [Array.getElem_setIfInBounds_self, ite_eq_left rfl]
  · have hNe : v.val ≠ i.val := fun h => he (Fin.ext h.symm)
    rw [Array.getElem_setIfInBounds_ne hI hNe, ite_eq_right he, ← Array.getElem_eq_getD (h := hI)]

theorem seekBoundaryContacts_work {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (y : ℝ) (eligible : Fin n → Bool) (v : Fin n) :
    let r := seekBoundaryContacts rows y eligible v
    r.steps + 12 * indexedBoundaryWork n r.out.1 = 12 * indexedBoundaryWork n rows + 148 := by
  let old := rows.getD v.val (emptyBoundaryCursor _)
  let next := advanceBoundaryWithPrevious y old.remaining old.previous
  let r := seekBoundaryContacts rows y eligible v
  let outside := (Finset.univ : Finset (Fin n)).erase v
  have hOther : ∑ i ∈ outside, (r.out.1.getD i.val (emptyBoundaryCursor _)).remaining.length =
      ∑ i ∈ outside, (rows.getD i.val (emptyBoundaryCursor _)).remaining.length := by
    apply Finset.sum_congr rfl
    intro i hi
    have hNe : i ≠ v := (Finset.mem_erase.mp hi).1
    have hGet := (seekBoundaryContacts_lookup rows hSize y eligible v i).2
    change r.out.1.getD i.val (emptyBoundaryCursor _) = _ at hGet
    rw [ite_eq_right hNe] at hGet
    rw [hGet]
  have hGetV := (seekBoundaryContacts_lookup rows hSize y eligible v v).2
  change r.out.1.getD v.val (emptyBoundaryCursor _) = if v = v then next.out else _ at hGetV
  rw [ite_eq_left rfl] at hGetV
  have hAfter : indexedBoundaryWork n r.out.1 =
      (∑ i ∈ outside, (rows.getD i.val (emptyBoundaryCursor _)).remaining.length) + next.out.remaining.length := by
    unfold indexedBoundaryWork
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), hGetV, hOther]
  have hBefore := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun i => (rows.getD i.val (emptyBoundaryCursor _)).remaining.length) (Finset.mem_univ v)
  change (∑ i ∈ outside, (rows.getD i.val (emptyBoundaryCursor _)).remaining.length) + old.remaining.length =
    indexedBoundaryWork n rows at hBefore
  obtain ⟨hRemaining, hSteps⟩ := advanceBoundaryWithPrevious_remaining y old.remaining old.previous
  change next.out.remaining = _ at hRemaining
  change next.steps = _ at hSteps
  have hAdvance := (advanceBoundary_spec y old.remaining).2.2
  change next.steps + 140 + 12 * indexedBoundaryWork n r.out.1 = _
  rw [hAfter, hSteps, hRemaining]
  omega

theorem seekBoundaryContacts_future {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    {x y : ℝ} (hTime : x ≤ y) (eligible future : Fin n → Bool) (v i : Fin n) :
    boundaryContactRow (seekBoundaryContacts rows x eligible v).out.1 y future i =
      boundaryContactRow rows y future i := by
  have hLookup := (seekBoundaryContacts_lookup rows hSize x eligible v i).2
  unfold boundaryContactRow
  by_cases he : i = v
  · subst i
    rw [ite_eq_left rfl] at hLookup
    simp only [hLookup]
    rw [advanceBoundaryWithPrevious_compose hTime]
  · rw [ite_eq_right he] at hLookup
    simp only [hLookup]

theorem seekBoundaryContacts_preserves_row {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (y : ℝ) (eligible : Fin n → Bool) (v i : Fin n) :
    boundaryContactRow (seekBoundaryContacts rows y eligible v).out.1 y eligible i =
      boundaryContactRow rows y eligible i := seekBoundaryContacts_future rows hSize le_rfl eligible eligible v i

end ConvexLean.AreaEnvelope
