import ConvexLean.VisibilityCounts
import Mathlib.Data.Fintype.BigOperators

/-! A finite indexed hierarchy with one separating cut for each ordered pair. -/

namespace ConvexLean.DyadicCuts

open scoped BigOperators

abbrev CutIndex (H : ℕ) := Σ h : Fin H, Fin (2 ^ (H - (h.val + 1)))

def cut {n H : ℕ} (i : CutIndex H) : OrderedGraph.Cut (Fin n) where
  left := Finset.univ.filter fun x => x.val / 2 ^ i.1.val = 2 * i.2.val
  right := Finset.univ.filter fun x => x.val / 2 ^ i.1.val = 2 * i.2.val + 1
  separated := by
    intro x hx y hy
    have hX := (Finset.mem_filter.mp hx).2
    have hY := (Finset.mem_filter.mp hy).2
    by_contra! h
    have hLe : y.val / 2 ^ i.1.val ≤ x.val / 2 ^ i.1.val :=
      Nat.div_le_div_right (show y.val ≤ x.val from h)
    omega

theorem left_iff {n H : ℕ} (i : CutIndex H) (x : Fin n) :
    x ∈ (cut i).left ↔ x.val / 2 ^ i.1.val = 2 * i.2.val := by simp [cut]

theorem right_iff {n H : ℕ} (i : CutIndex H) (y : Fin n) :
    y ∈ (cut i).right ↔ y.val / 2 ^ i.1.val = 2 * i.2.val + 1 := by simp [cut]

private theorem common_ancestor {a b h k : ℕ} (hk : h ≤ k) (he : a / 2 ^ h = b / 2 ^ h) :
    a / 2 ^ k = b / 2 ^ k := by
  have hPow : (2 : ℕ) ^ k = 2 ^ h * 2 ^ (k - h) := by rw [← Nat.pow_add]; congr 1 <;> omega
  rw [hPow]
  simp only [← Nat.div_div_eq_div_mul, he]

private theorem one_more (a h : ℕ) : a / 2 ^ (h + 1) = (a / 2 ^ h) / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem fork_divisions {n H : ℕ} {a b : Fin n} {i : CutIndex H}
    (ha : a ∈ (cut i).left) (hb : b ∈ (cut i).right) :
    a.val / 2 ^ i.1.val ≠ b.val / 2 ^ i.1.val ∧
    a.val / 2 ^ (i.1.val + 1) = b.val / 2 ^ (i.1.val + 1) := by
  rw [left_iff] at ha
  rw [right_iff] at hb
  rw [one_more, one_more, ha, hb]
  omega

theorem separates_uniquely {n H : ℕ} (hPad : n ≤ 2 ^ H) {a b : Fin n} (hab : a < b) :
    ∃! i : CutIndex H, a ∈ (cut i).left ∧ b ∈ (cut i).right := by
  classical
  have hOrder : a.val < b.val := hab
  have hTop : a.val / 2 ^ H = b.val / 2 ^ H := by
    rw [Nat.div_eq_of_lt (a.isLt.trans_le hPad), Nat.div_eq_of_lt (b.isLt.trans_le hPad)]
  have hSome : ∃ j : ℕ, a.val / 2 ^ j = b.val / 2 ^ j := ⟨H, hTop⟩
  let k := Nat.find hSome
  have hk : a.val / 2 ^ k = b.val / 2 ^ k := Nat.find_spec hSome
  have hkH : k ≤ H := Nat.find_min' hSome hTop
  have hkPos : 0 < k := by
    by_contra! hz
    have he : k = 0 := by omega
    rw [he, Nat.pow_zero, Nat.div_one, Nat.div_one] at hk
    exact hOrder.ne hk
  let h := k - 1
  have hPred : h + 1 = k := by omega
  have hDiff : a.val / 2 ^ h ≠ b.val / 2 ^ h :=
    Nat.find_min hSome (by omega : h < k)
  have hLo : a.val / 2 ^ h ≤ b.val / 2 ^ h := Nat.div_le_div_right hOrder.le
  let parent := a.val / 2 ^ k
  have hParent : parent < 2 ^ (H - (h + 1)) := by
    change a.val / 2 ^ k < _
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← Nat.pow_add, hPred, Nat.sub_add_cancel hkH]
    exact a.isLt.trans_le hPad
  have hParA : (a.val / 2 ^ h) / 2 = parent := by rw [← one_more, hPred]
  have hParB : (b.val / 2 ^ h) / 2 = parent := by rw [← one_more, hPred, ← hk]
  let i : CutIndex H := ⟨⟨h, by omega⟩, ⟨parent, hParent⟩⟩
  have hIn : a ∈ (cut i).left ∧ b ∈ (cut i).right := by
    rw [left_iff, right_iff]
    change a.val / 2 ^ h = 2 * parent ∧ b.val / 2 ^ h = 2 * parent + 1
    omega
  refine ⟨i, hIn, ?_⟩
  rintro ⟨j, q⟩ ⟨ha, hb⟩
  obtain ⟨hNe, hEq⟩ := fork_divisions ha hb
  change a.val / 2 ^ j.val ≠ b.val / 2 ^ j.val at hNe
  change a.val / 2 ^ (j.val + 1) = b.val / 2 ^ (j.val + 1) at hEq
  have hSame : j.val = h := by
    rcases lt_trichotomy j.val h with hLt | he | hGt
    · exact (hDiff (common_ancestor (by omega) hEq)).elim
    · exact he
    · exact (hNe (common_ancestor (by omega) hk)).elim
  have hj : j = i.1 := Fin.ext hSame
  subst j
  have hQ : q.val = i.2.val := by
    have hA := (left_iff ⟨i.1, q⟩ a).mp ha
    have hI := (left_iff i a).mp hIn.1
    change a.val / 2 ^ i.1.val = 2 * q.val at hA
    change a.val / 2 ^ i.1.val = 2 * i.2.val at hI
    omega
  have hEqual : q = i.2 := Fin.ext hQ
  rw [hEqual]

theorem total_suffix_count {n H : ℕ} (hPad : n ≤ 2 ^ H) (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (first y : Fin n) :
    (∑ i : CutIndex H, (G.suffixContribution cut i first y).card) =
      (G.visiblePredecessors first y).card :=
  G.total_suffix_count cut hX (separates_uniquely hPad) first y

end ConvexLean.DyadicCuts
