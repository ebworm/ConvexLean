import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Nat.Log

/-! Occupied dyadic cells of the time–key grid in Lemma 3.9. A mark keeps
    its original time coordinate when restricted to a monotone subsequence. -/
namespace ConvexLean.OccupiedCells

open scoped BigOperators

abbrev Mark := ℕ × ℕ

def Inside (width : ℕ) (marks : List Mark) : Prop :=
  ∀ m ∈ marks, m.1 < width ∧ m.2 < width

def Monotone (increasing : Bool) (marks : List Mark) : Prop :=
  marks.Pairwise (fun a b => a.1 ≤ b.1 ∧ if increasing then a.2 ≤ b.2 else b.2 ≤ a.2)

def block (width : ℕ) (m : Mark) : Mark := (m.1 / width, m.2 / width)

def cells (width : ℕ) (marks : List Mark) : Finset Mark := (marks.map (block width)).toFinset

theorem cells_length_le (width : ℕ) (marks : List Mark) : (cells width marks).card ≤ marks.length := by
  unfold cells
  simpa using List.toFinset_card_le (l := marks.map (block width))

private def upward (increasing : Bool) (span j : ℕ) : ℕ :=
  if increasing then j else span - 1 - j

private theorem upward_lt (increasing : Bool) {span j : ℕ} (hj : j < span) :
    upward increasing span j < span := by
  cases increasing <;> simp [upward] <;> omega

private theorem upward_inj (increasing : Bool) {span x y : ℕ} (hx : x < span) (hy : y < span)
    (he : upward increasing span x = upward increasing span y) : x = y := by
  cases increasing <;> simp [upward] at he <;> omega

private theorem cells_le_of_monotone {width b : ℕ} {marks : List Mark} {increasing : Bool}
    (hw : 0 < width) (hInside : Inside (b * width) marks) (hMono : Monotone increasing marks) :
    (cells width marks).card ≤ 2 * b - 1 := by
  let ys := marks.map (block width)
  have hInside' : Inside b ys := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hTime, hKey⟩ := hInside q hq
    exact ⟨(Nat.div_lt_iff_lt_mul hw).mpr hTime, (Nat.div_lt_iff_lt_mul hw).mpr hKey⟩
  have ho : ys.Pairwise (fun a c => a.1 ≤ c.1 ∧ upward increasing b a.2 ≤ upward increasing b c.2) := by
    rw [List.pairwise_map]
    apply hMono.imp
    intro x y h
    refine ⟨Nat.div_le_div_right h.1, ?_⟩
    cases increasing with
    | true => exact Nat.div_le_div_right h.2
    | false => exact Nat.sub_le_sub_left (Nat.div_le_div_right h.2) _
  let code : Mark → ℕ := fun p => p.1 + upward increasing b p.2
  have code_eq {x y : Mark} (hx : x ∈ ys) (hy : y ∈ ys)
      (ht : x.1 ≤ y.1) (hk : upward increasing b x.2 ≤ upward increasing b y.2)
      (he : code x = code y) : x = y := by
    have ht' := (hInside' x hx).2
    have hk' := (hInside' y hy).2
    change x.1 + upward increasing b x.2 = y.1 + upward increasing b y.2 at he
    exact Prod.ext (by omega) (upward_inj increasing ht' hk' (by omega))
  calc
    (cells width marks).card ≤ (Finset.range (2 * b - 1)).card := by
      apply Finset.card_le_card_of_injOn code
      · intro p hp
        obtain ⟨ht, hk⟩ := hInside' p (List.mem_toFinset.mp hp)
        have hk' := upward_lt increasing hk
        apply Finset.mem_range.mpr
        change p.1 + upward increasing b p.2 < 2 * b - 1
        omega
      · intro x hx y hy he
        have hx' := List.mem_toFinset.mp (show x ∈ ys.toFinset from hx)
        have hy' := List.mem_toFinset.mp (show y ∈ ys.toFinset from hy)
        obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx'
        obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hy'
        rcases lt_trichotomy i j with hij | hij | hij
        · obtain ⟨ht, hk⟩ := List.pairwise_iff_getElem.mp ho i j hi hj hij
          exact code_eq hx' hy' (hxi ▸ hyj ▸ ht) (hxi ▸ hyj ▸ hk) he
        · subst j
          exact hxi.symm.trans hyj
        · obtain ⟨ht, hk⟩ := List.pairwise_iff_getElem.mp ho j i hj hi hij
          exact (code_eq hy' hx' (hyj ▸ hxi ▸ ht) (hyj ▸ hxi ▸ hk) he.symm).symm
    _ = 2 * b - 1 := Finset.card_range _

def scaleCells (h i : ℕ) (marks : List Mark) : ℕ := (cells (2 ^ (h - i)) marks).card

def total (h : ℕ) (marks : List Mark) : ℕ := ∑ i ∈ Finset.range (h + 1), scaleCells h i marks

theorem scale_bound {h i : ℕ} {increasing : Bool} {marks : List Mark}
    (hi : i ≤ h) (hInside : Inside (2 ^ h) marks) (hMono : Monotone increasing marks) :
    scaleCells h i marks ≤ min marks.length (2 * 2 ^ i - 1) := by
  apply le_min (cells_length_le _ _)
  apply cells_le_of_monotone (Nat.pow_pos (by decide)) _ hMono
  rwa [← Nat.pow_add, Nat.add_sub_of_le hi]

theorem total_bound {h m : ℕ} {increasing : Bool} {marks : List Mark}
    (hm : 0 < m) (hSmall : marks.length ≤ m) (hBig : m ≤ 2 ^ h)
    (hInside : Inside (2 ^ h) marks) (hMono : Monotone increasing marks) :
    total h marks ≤ m * (3 + h - m.log2) := by
  let k := m.log2
  have hk : k ≤ h := (Nat.pow_le_pow_iff_right (by decide)).mp ((Nat.log2_self_le hm.ne').trans hBig)
  have hPower : 2 ^ k ≤ m := Nat.log2_self_le hm.ne'
  have hSum : ∑ i ∈ Finset.range k, 2 * 2 ^ i ≤ 2 * 2 ^ k := by
    clear hPower hk
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega
  have hLow : (∑ i ∈ Finset.range k, scaleCells h i marks) ≤ 2 * m := by
    apply (Finset.sum_le_sum (g := fun i => 2 * 2 ^ i) ?_).trans
      (hSum.trans (Nat.mul_le_mul_left 2 hPower))
    intro i hi
    have hih : i ≤ h := (Finset.mem_range.mp hi).le.trans hk
    exact (scale_bound hih hInside hMono).trans ((min_le_right _ _).trans (Nat.sub_le _ _))
  have hHigh : (∑ i ∈ Finset.range (h + 1 - k), scaleCells h (k + i) marks) ≤ m * (h + 1 - k) := by
    have hEach : ∀ i ∈ Finset.range (h + 1 - k), scaleCells h (k + i) marks ≤ m := by
      intro i hi
      exact (cells_length_le _ _).trans hSmall
    simpa [Nat.mul_comm] using Finset.sum_le_sum (g := fun _ => m) hEach
  have hSplit : h + 1 = k + (h + 1 - k) := by omega
  unfold total
  rw [hSplit, Finset.sum_range_add]
  calc
    _ ≤ 2 * m + m * (h + 1 - k) := Nat.add_le_add hLow hHigh
    _ = _ := by
      have hAdd : 3 + h - k = 2 + (h + 1 - k) := by omega
      change _ = m * (3 + h - k)
      rw [hAdd, Nat.mul_add, Nat.mul_comm m 2]

end ConvexLean.OccupiedCells
