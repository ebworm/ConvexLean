import ConvexLean.Cost
import Mathlib.Data.Finset.Sort

/-! Merge two increasing event lists, emitting equal slopes once. -/
noncomputable section
namespace ConvexLean.RayMerge

variable {α : Type*} [LinearOrder α]

def merge : List α → List α → Cost.Counted (List α)
  | [], ys => ⟨ys, 4⟩
  | xs, [] => ⟨xs, 4⟩
  | x :: xs, y :: ys =>
    if x < y then
      let rest := merge xs (y :: ys)
      ⟨x :: rest.out, rest.steps + 16⟩
    else if y < x then
      let rest := merge (x :: xs) ys
      ⟨y :: rest.out, rest.steps + 16⟩
    else
      let rest := merge xs ys
      ⟨x :: rest.out, rest.steps + 16⟩
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

private theorem cons_sorted {v : α} {xs ys zs : List α}
    (hSet : zs.toFinset = xs.toFinset ∪ ys.toFinset)
    (hSort : zs.Pairwise (· < ·)) (hx : ∀ x ∈ xs, v < x) (hy : ∀ y ∈ ys, v < y) :
    (v :: zs).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_, hSort⟩
  intro z hz
  have he := List.mem_toFinset.mpr hz
  rw [hSet] at he
  exact (Finset.mem_union.mp he).elim (fun hz => hx z (List.mem_toFinset.mp hz))
    (fun hz => hy z (List.mem_toFinset.mp hz))

theorem merge_spec (xs ys : List α) (hX : xs.Pairwise (· < ·)) (hY : ys.Pairwise (· < ·)) :
    (merge xs ys).out.Pairwise (· < ·) ∧
      (merge xs ys).out.toFinset = xs.toFinset ∪ ys.toFinset ∧
      (merge xs ys).steps ≤ 16 * (xs.length + ys.length) + 4 := by
  induction xs generalizing ys with
  | nil => simp [merge, hY]
  | cons x xs ih =>
    obtain ⟨hXHead, hXTail⟩ := List.pairwise_cons.mp hX
    induction ys with
    | nil => simp [merge, hX]
    | cons y ys ihY =>
      obtain ⟨hYHead, hYTail⟩ := List.pairwise_cons.mp hY
      by_cases hxy : x < y
      · obtain ⟨hOrd, hSet, hCost⟩ := ih (y :: ys) hXTail hY
        simp only [List.length_cons] at hCost
        simp only [merge, ite_eq_left hxy, List.length_cons]
        refine ⟨cons_sorted hSet hOrd hXHead ?_, ?_, by omega⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hxy
          · exact hxy.trans (hYHead z hz)
        · rw [List.toFinset_cons, hSet]
          ext z
          simp [or_assoc, or_comm, or_left_comm]
      · by_cases hyx : y < x
        · obtain ⟨hOrd, hSet, hCost⟩ := ihY hYTail
          simp only [List.length_cons] at hCost
          simp only [merge, ite_eq_right hxy, ite_eq_left hyx, List.length_cons]
          refine ⟨cons_sorted hSet hOrd ?_ hYHead, ?_, by omega⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hyx
            · exact hyx.trans (hXHead z hz)
          · rw [List.toFinset_cons, hSet]
            ext z
            simp [or_assoc, or_comm, or_left_comm]
        · have he : x = y := (le_of_not_gt hyx).antisymm (le_of_not_gt hxy)
          subst y
          obtain ⟨hOrd, hSet, hCost⟩ := ih ys hXTail hYTail
          simp only [merge, lt_irrefl, ite_false, List.length_cons]
          refine ⟨cons_sorted hSet hOrd hXHead hYHead, ?_, by omega⟩
          rw [List.toFinset_cons, hSet]
          ext z
          simp [or_assoc, or_comm, or_left_comm]

theorem merge_length_le (xs ys : List α) (hX : xs.Pairwise (· < ·)) (hY : ys.Pairwise (· < ·)) :
    (merge xs ys).out.length ≤ xs.length + ys.length := by
  obtain ⟨hOrd, hSet, _⟩ := merge_spec xs ys hX hY
  rw [← List.toFinset_card_of_nodup (hOrd.imp (fun h => h.ne)), hSet]
  have h := Finset.card_union_le xs.toFinset ys.toFinset
  simpa only [List.toFinset_card_of_nodup (hX.imp (fun h => h.ne)),
    List.toFinset_card_of_nodup (hY.imp (fun h => h.ne))] using h

end ConvexLean.RayMerge

