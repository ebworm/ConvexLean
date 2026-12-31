import ConvexLean.VisibilityParentRuns
import Mathlib.Algebra.Group.Fin.Basic

/-! The cyclic ranks used by the visibility reporter follow the given vertex enumeration. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

variable {n : ℕ} [NeZero n]

private def cyclicTranslation (byRanks : Fin n) : Fin n ≃ Fin n where
  toFun i := i + byRanks
  invFun i := i - byRanks
  left_inv i := by simp
  right_inv i := by simp

theorem advance_eq_add_one (hn : 1 < n) (i : Fin n) : advance i = i + 1 := by
  apply Fin.ext
  simp only [advance, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]

def BoundaryOrder.ofEnumeration (E : Fin n ≃ Fin n) (hn : 1 < n) : BoundaryOrder n where
  next v := E (advance (E.symm v))
  fromRoot r := (cyclicTranslation (E.symm r)).trans E
  startsAt t i hi := by
    have hZero : i = 0 := Fin.ext (by simpa using hi)
    subst i
    change E (0 + E.symm t) = t
    simp
  advances t i := by
    change E (advance (E.symm (E (i + E.symm t)))) = E (advance i + E.symm t)
    rw [E.symm_apply_apply, advance_eq_add_one hn, advance_eq_add_one hn]
    exact congrArg E (by ac_rfl)

theorem BoundaryOrder.ofEnumeration_next (E : Fin n ≃ Fin n) (hn : 1 < n) (i : Fin n) :
    (BoundaryOrder.ofEnumeration E hn).next (E i) = E (advance i) := by
  change E (advance (E.symm (E i))) = E (advance i)
  rw [E.symm_apply_apply]

def BoundaryOrder.previousInEnumeration (E : Fin n ≃ Fin n) : Fin n ≃ Fin n :=
  (E.symm.trans (cyclicTranslation 1).symm).trans E

theorem BoundaryOrder.ofEnumeration_previous (E : Fin n ≃ Fin n) (hn : 1 < n) (v : Fin n) :
    (BoundaryOrder.ofEnumeration E hn).next (BoundaryOrder.previousInEnumeration E v) = v := by
  change E (advance (E.symm (E (E.symm v - 1)))) = v
  rw [E.symm_apply_apply, advance_eq_add_one hn, sub_add_cancel, E.apply_symm_apply]

theorem BoundaryOrder.ofEnumeration_previous_rank (E : Fin n ≃ Fin n) (hn : 1 < n) (i : Fin n) (hi : 0 < i.val) :
    BoundaryOrder.previousInEnumeration E (E i) = E ⟨i.val - 1, by omega⟩ := by
  change E (E.symm (E i) - 1) = E ⟨i.val - 1, by omega⟩
  rw [E.symm_apply_apply]
  apply congrArg E
  apply Fin.ext
  have hOne : (1 : Fin n) ≤ i := by
    rw [Fin.le_iff_val_le_val, Fin.val_one', Nat.mod_eq_of_lt hn]
    omega
  simp only [Fin.sub_val_of_le hOne, Fin.val_one', Nat.mod_eq_of_lt hn]

end ConvexLean.PolygonVisibility.ParentJournal
