import ConvexLean.CutSchedule
import Mathlib.Algebra.BigOperators.Fin

/-! Stable word-index buckets. Scattering right-to-left retains input
    order within each bucket and charges one array update per record. -/
namespace ConvexLean.CutSchedule

open Cost (Counted)
open scoped BigOperators
variable {α : Type*}

def scatter (index : α → ℕ) : List α → Array (List α) → Counted (Array (List α))
  | [], a => ⟨a, 4⟩
  | x :: xs, a =>
    let next := scatter index xs a
    ⟨next.out.modify (index x) (x :: ·), next.steps + 12⟩

theorem scatter_size (index : α → ℕ) (xs : List α) (a : Array (List α)) :
    (scatter index xs a).out.size = a.size := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [scatter, Array.size_modify, ih]

theorem scatter_steps (index : α → ℕ) (xs : List α) (a : Array (List α)) :
    (scatter index xs a).steps = 12 * xs.length + 4 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [scatter, ih, List.length_cons, Nat.mul_succ]

private theorem getD_modify (a : Array (List α)) (x : α) (i j : ℕ) (hj : j < a.size) :
    (a.modify i (x :: ·)).getD j [] = if i = j then x :: a.getD j [] else a.getD j [] := by
  have h : j < (a.modify i (x :: ·)).size := by simpa only [Array.size_modify] using hj
  rw [← Array.getElem_eq_getD (h := h), ← Array.getElem_eq_getD (h := hj), Array.getElem_modify]

theorem scatter_get (index : α → ℕ) (xs : List α) (a : Array (List α)) {i : ℕ} (hi : i < a.size) :
    (scatter index xs a).out.getD i [] = xs.filter (fun x => decide (index x = i)) ++ a.getD i [] := by
  induction xs with
  | nil => simp [scatter]
  | cons x xs ih =>
    have hi' : i < (scatter index xs a).out.size := by rwa [scatter_size]
    simp only [scatter]
    rw [getD_modify _ _ _ _ hi', ih]
    by_cases he : index x = i <;> simp [he]

def bucket (size : ℕ) (index : α → ℕ) (xs : List α) : Counted (Array (List α)) :=
  let a := scatter index xs (Array.replicate size [])
  ⟨a.out, a.steps + 4 * size⟩

theorem bucket_get (size : ℕ) (index : α → ℕ) (xs : List α) {i : ℕ} (hi : i < size) :
    (bucket size index xs).out.getD i [] = xs.filter (fun x => decide (index x = i)) := by
  have hi' : i < (Array.replicate size ([] : List α)).size := by simpa using hi
  simpa [bucket, ← Array.getElem_eq_getD (h := hi')] using
    scatter_get index xs (Array.replicate size []) hi'

def arrange (size : ℕ) (index : α → ℕ) (xs : List α) : Counted (List α) :=
  let a := bucket size index xs
  ⟨a.out.toList.flatten, a.steps + 4 * size + 4 * xs.length + 4⟩

theorem arrange_steps (size : ℕ) (index : α → ℕ) (xs : List α) :
    (arrange size index xs).steps = 16 * xs.length + 8 * size + 8 := by
  simp only [arrange, bucket, scatter_steps]
  omega

theorem arrange_out (size : ℕ) (index : α → ℕ) (xs : List α) :
    (arrange size index xs).out = (List.ofFn fun i : Fin size =>
      xs.filter (fun x => decide (index x = i.val))).flatten := by
  let a := (bucket size index xs).out
  have hSize : a.size = size := by simp [a, bucket, scatter_size]
  have hRows : a.toList = List.ofFn (fun i : Fin size => xs.filter (fun x => decide (index x = i.val))) := by
    apply List.ext_getElem
    · simp [hSize]
    · intro i ha hb
      have hi : i < size := by simpa using hb
      have ha' : i < a.size := by simpa [hSize] using hi
      rw [List.getElem_ofFn]
      change a[i]'ha' = _
      rw [Array.getElem_eq_getD (h := ha')]
      exact bucket_get size index xs hi
  change a.toList.flatten = _
  rw [hRows]

theorem arrange_mem (size : ℕ) (index : α → ℕ) (xs : List α) (x : α) :
    x ∈ (arrange size index xs).out ↔ x ∈ xs ∧ index x < size := by
  rw [arrange_out, List.mem_flatten]
  constructor
  · rintro ⟨ys, hy, hx⟩
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hy
    subst ys
    obtain ⟨hm, he⟩ := List.mem_filter.mp hx
    exact ⟨hm, (of_decide_eq_true he) ▸ i.isLt⟩
  · rintro ⟨hx, hk⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨⟨index x, hk⟩, rfl⟩, List.mem_filter.mpr ⟨hx, by simp⟩⟩

theorem arrange_order (size : ℕ) (index : α → ℕ) (xs : List α) :
    (arrange size index xs).out.Pairwise (fun a b => index a ≤ index b) := by
  rw [arrange_out, List.pairwise_flatten]
  constructor
  · intro ys hys
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hys
    apply List.pairwise_filter.mpr
    apply List.pairwise_of_forall
    intro a b ha hb
    exact (le_of_eq ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm))
  · rw [List.pairwise_ofFn]
    intro i j hij a ha b hb
    have hA : index a = i.val := of_decide_eq_true (List.mem_filter.mp ha).2
    have hB : index b = j.val := of_decide_eq_true (List.mem_filter.mp hb).2
    exact hA ▸ hB ▸ (show i.val ≤ j.val from hij.le)

theorem arrange_perm [DecidableEq α] (size : ℕ) (index : α → ℕ) (xs : List α)
    (hKeys : ∀ x ∈ xs, index x < size) : (arrange size index xs).out.Perm xs := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases hx : x ∈ xs
  · rw [arrange_out, List.count_flatten, List.map_ofFn, List.sum_ofFn]
    let i : Fin size := ⟨index x, hKeys x hx⟩
    rw [Fintype.sum_eq_single i]
    · exact List.count_filter (by simp [i])
    · intro j hj
      apply List.count_eq_zero_of_not_mem
      intro hm
      exact hj (Fin.ext ((of_decide_eq_true (List.mem_filter.mp hm).2).symm))
  · exact (List.count_eq_zero_of_not_mem (fun h => hx ((arrange_mem size index xs x).mp h).1)).trans
      (List.count_eq_zero_of_not_mem hx).symm

end ConvexLean.CutSchedule
