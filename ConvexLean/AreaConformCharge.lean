import ConvexLean.AreaIndependentRound
import Mathlib.Order.Interval.Finset.Nat

/-! Charge splitting sides at shared, sorted breakpoint ranks to their elementary intervals. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open scoped BigOperators

structure SideSpan (slots : ℕ) where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  upper : hi ≤ slots

def SideSpan.split {slots : ℕ} (span : SideSpan slots) : List (ℕ × ℕ) :=
  (List.range' span.lo (span.hi - span.lo)).map fun i => (i, i + 1)

def splitSpans {slots m : ℕ} (spans : Fin m → SideSpan slots) : Counted (List (List (ℕ × ℕ))) :=
  let rows := (List.finRange m).map fun i => (spans i).split
  ⟨rows, 8 * m + 6 * (rows.map List.length).sum + 4⟩

theorem SideSpan.mem_split {slots : ℕ} (span : SideSpan slots) (i j : ℕ) :
    (i, j) ∈ span.split ↔ span.lo ≤ i ∧ i < span.hi ∧ j = i + 1 := by
  simp only [SideSpan.split, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨k, ⟨hl, hh⟩, rfl, he⟩
    exact ⟨hl, by have h := span.ordered; omega, he.symm⟩
  · rintro ⟨hl, hh, rfl⟩
    exact ⟨i, ⟨hl, by have h := span.ordered; omega⟩, rfl, rfl⟩

theorem splitSpans_mass {slots m : ℕ} (spans : Fin m → SideSpan slots) (cap : ℕ)
    (hCap : ∀ k < slots, (Finset.univ.filter fun i => (spans i).lo ≤ k ∧ k < (spans i).hi).card ≤ cap) :
    ((splitSpans spans).out.map List.length).sum ≤ cap * slots := by
  classical
  let count (i : Fin m) (k : ℕ) := if (spans i).lo ≤ k ∧ k < (spans i).hi then (1 : ℕ) else 0
  have hRow (i : Fin m) : (spans i).split.length = ∑ k ∈ Finset.range slots, count i k := by
    simp only [SideSpan.split, List.length_map, List.length_range']
    change _ = ∑ k ∈ Finset.range slots, if (spans i).lo ≤ k ∧ k < (spans i).hi then 1 else 0
    rw [← Finset.sum_filter]
    have hSet : (Finset.range slots).filter (fun k => (spans i).lo ≤ k ∧ k < (spans i).hi) =
        Finset.Ico (spans i).lo (spans i).hi := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have h := (spans i).upper
      omega
    rw [hSet]
    simp [Nat.card_Ico]
  have hCol (k : ℕ) (hk : k ∈ Finset.range slots) : (∑ i, count i k) ≤ cap := by
    simp only [count, ← Finset.sum_filter]
    simpa [Finset.sum_const, nsmul_eq_mul] using hCap k (Finset.mem_range.mp hk)
  have hAll : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  simp only [splitSpans, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_finRange m), hAll]
  simp only [hRow]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum hCol).trans_eq (by simp [Nat.mul_comm])

theorem splitSpans_steps {slots m : ℕ} (spans : Fin m → SideSpan slots) (cap : ℕ)
    (hCap : ∀ k < slots, (Finset.univ.filter fun i => (spans i).lo ≤ k ∧ k < (spans i).hi).card ≤ cap) :
    (splitSpans spans).steps ≤ 8 * m + 6 * (cap * slots) + 4 := by
  change 8 * m + 6 * ((splitSpans spans).out.map List.length).sum + 4 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (splitSpans_mass spans cap hCap)) _) _

end ConvexLean.AreaPointLocation
