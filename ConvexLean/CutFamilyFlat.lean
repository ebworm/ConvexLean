import ConvexLean.CutHierarchyLookup
import ConvexLean.VisibleHierarchyCosts

/-! Tabulate a certified hierarchy once for constant-time cut-array access. -/

namespace ConvexLean.CutSchedule.Hierarchy

open Cost (Counted)
open OrderedGraph DyadicCuts
open scoped BigOperators

def flatten (H : ℕ) (T : Prepared) : Counted (Array (Array Arrays)) :=
  let row (h : Fin H) (j : Fin (2 ^ (H - (h.val + 1)))) := lookup H T h.val j.val
  ⟨Array.ofFn (fun h => Array.ofFn (fun j => (row h j).out.getD (emptyArrays 0))),
    (List.ofFn fun h => (List.ofFn (fun j => (row h j).steps + 6)).sum + 8).sum + 12⟩

theorem flatten_sizes (H : ℕ) (T : Prepared) : (flatten H T).out.size = H := by simp [flatten]

def flatAt {H : ℕ} (T : Array (Array Arrays)) (i : CutIndex H) : Arrays :=
  (T.getD i.1.val #[]).getD i.2.val (emptyArrays 0)

theorem flatten_at {H : ℕ} (T : Prepared) (i : CutIndex H) :
    flatAt (flatten H T).out i = (lookup H T i.1.val i.2.val).out.getD (emptyArrays 0) := by
  unfold flatAt
  have hi : i.1.val < (flatten H T).out.size := by simpa [flatten_sizes] using i.1.isLt
  have hRow : (flatten H T).out.getD i.1.val #[] =
      Array.ofFn (fun j : Fin (2 ^ (H - (i.1.val + 1))) => (lookup H T i.1.val j.val).out.getD (emptyArrays 0)) := by
    calc
      _ = (flatten H T).out[i.1.val]'hi := (Array.getElem_eq_getD (h := hi) #[]).symm
      _ = _ := by simp [flatten]
  rw [hRow]
  rw [← Array.getElem_eq_getD (h := by simp [i.2.isLt]), Array.getElem_ofFn]

def flatCutFamily {n H : ℕ} {G : OrderedGraph (Fin n)} {T : Prepared} (hT : Certified G.padNat 0 H T) :
    CutFamily G H where
  arrays := flatAt (flatten H T).out
  side_eq i := by
    obtain ⟨A, hA, hS, _⟩ := hT.lookup i.1.isLt i.2.isLt
    simpa [flatten_at, hA, side] using hS
  models i := by
    obtain ⟨A, hA, _, hM⟩ := hT.lookup i.1.isLt i.2.isLt
    simpa [flatten_at, hA, base, side] using hM

theorem flatten_steps (H : ℕ) (T : Prepared) : (flatten H T).steps ≤ 48 * (H + 1) * 2 ^ H := by
  unfold flatten
  simp only [List.sum_ofFn]
  have hOne (h : Fin H) : (∑ j : Fin (2 ^ (H - (h.val + 1))), ((lookup H T h.val j.val).steps + 6)) ≤
      ∑ _ : Fin (2 ^ (H - (h.val + 1))), (20 * (H + 1)) := by
    apply Finset.sum_le_sum
    intro j _
    have := lookup_steps T H h.val j.val
    omega
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun h _ => Nat.add_le_add_right (hOne h) 8)
  have hCard : (∑ h : Fin H, 2 ^ (H - (h.val+1))) ≤ 2 ^ H := by
    clear hOne hSum
    induction H with
    | zero => simp
    | succ H ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_add, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [Nat.pow_succ, Nat.mul_two]
      omega
  have hCost : (∑ h : Fin H, ((∑ _ : Fin (2 ^ (H - (h.val + 1))), (20 * (H + 1))) + 8)) =
      (∑ h : Fin H, 2 ^ (H - (h.val + 1))) * (20 * (H + 1)) + 8 * H := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    simp [Nat.mul_comm]
  rw [hCost] at hSum
  have hW := Nat.mul_le_mul_right (20 * (H + 1)) hCard
  have hPos : 0 < (2 : ℕ) ^ H := Nat.pow_pos (by decide)
  have hGrid : 0 < (H + 1) * (2 : ℕ) ^ H := Nat.mul_pos (Nat.succ_pos _) hPos
  have hH : H ≤ (H + 1) * 2 ^ H := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hPos)
  have hM : (2 : ℕ) ^ H * (20 * (H + 1)) = 20 * ((H + 1) * 2 ^ H) := by ring
  rw [hM] at hW
  rw [Nat.mul_assoc]
  omega

end ConvexLean.CutSchedule.Hierarchy
