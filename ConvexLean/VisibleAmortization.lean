import ConvexLean.DyadicCuts
import ConvexLean.VisibleSweep

/-! At each cut a suffix left endpoint is either the fixed boundary or a
    vertex of the left sibling. The latter is charged once globally at
    the separating cut with its query vertex. -/

namespace ConvexLean.CutSchedule.VisibleAmortization

open scoped BigOperators
open DyadicCuts OccupiedCells

def exceptional {n H : ℕ} (first : Fin n → Fin n) (i : CutIndex H) : Finset (Fin n) :=
  Finset.univ.filter fun y => first y ∈ (cut i).left ∧ y ∈ (cut i).right

theorem exception_each {n H : ℕ} (hPad : n ≤ 2 ^ H) (first : Fin n → Fin n)
    {i j : CutIndex H} {y : Fin n} (hi : y ∈ exceptional first i) (hj : y ∈ exceptional first j) : i = j := by
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  obtain ⟨k, _, hk⟩ := separates_uniquely hPad ((cut i).separated _ hi'.1 _ hi'.2)
  exact (hk i hi').trans (hk j hj').symm

theorem exceptional_count {n H : ℕ} (hPad : n ≤ 2 ^ H) (first : Fin n → Fin n) :
    (∑ i : CutIndex H, (exceptional first i).card) ≤ n := by
  classical
  have hDisj : (↑(Finset.univ : Finset (CutIndex H)) : Set (CutIndex H)).PairwiseDisjoint
      (exceptional first) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hi hj => hij (exception_each hPad first hi hj)
  rw [← Finset.card_biUnion hDisj]
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)

theorem total_length_le (H : ℕ) (marks : List Mark) :
    total H marks ≤ (H + 1) * marks.length := by
  unfold total
  calc
    _ ≤ ∑ _ ∈ Finset.range (H+1), marks.length :=
      Finset.sum_le_sum fun i _ => cells_length_le (2 ^ (H-i)) marks
    _ = _ := by simp

theorem extra_marks_cost {n H : ℕ} (hPad : n ≤ 2 ^ H) (first : Fin n → Fin n)
    (depth : CutIndex H → ℕ) (marks : CutIndex H → List Mark)
    (hDepth : ∀ i, depth i ≤ H+3)
    (hMarks : ∀ i, (marks i).length ≤ (exceptional first i).card) :
    (∑ i, total (depth i) (marks i)) ≤ (H+4) * n := by
  calc
    _ ≤ ∑ i, (H+4) * (exceptional first i).card := by
      apply Finset.sum_le_sum
      intro i _
      exact (total_length_le (depth i) (marks i)).trans
        (Nat.mul_le_mul (by have h := hDepth i; omega) (hMarks i))
    _ = (H+4) * ∑ i, (exceptional first i).card := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (exceptional_count hPad first)

theorem cut_depth_le {H : ℕ} (i : CutIndex H) :
    OfflineTimeTree.padHeight (2 ^ i.1.val) ≤ H + 3 := by
  have hp : 0 < (2 : ℕ) ^ i.1.val := Nat.pow_pos (by decide)
  have hn : 6 * (2 : ℕ) ^ i.1.val - 1 ≠ 0 := by omega
  have hlt : 6 * (2 : ℕ) ^ i.1.val - 1 < 2 ^ (i.1.val + 3) := by
    rw [Nat.pow_add]
    change 6 * (2 : ℕ) ^ i.1.val - 1 < 2 ^ i.1.val * 8
    omega
  have hl := (Nat.log2_lt hn).mpr hlt
  have hi := i.1.isLt
  simp only [OfflineTimeTree.padHeight, hp.ne', ite_false]
  omega

theorem cut_extra_marks_cost {n H : ℕ} (hPad : n ≤ 2 ^ H) (first : Fin n → Fin n)
    (marks : CutIndex H → List Mark)
    (hMarks : ∀ i, (marks i).length ≤ (exceptional first i).card) :
    (∑ i, total (OfflineTimeTree.padHeight (2 ^ i.1.val)) (marks i)) ≤ (H+4) * n :=
  extra_marks_cost hPad first _ marks cut_depth_le hMarks

end ConvexLean.CutSchedule.VisibleAmortization
