import ConvexLean.Cost
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-! Split the cyclic boundary list at the two endpoints of a diagonal. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)

def splitBoundaryList {V : Type*} (boundary : List V) (first last : ℕ) : Counted (List V × List V) :=
  ⟨((boundary.drop first).take (last - first + 1), boundary.drop last ++ boundary.take (first + 1)),
    32 * boundary.length + 12⟩

private theorem mem_arc {V : Type*} (boundary : List V) {first last : ℕ} (hOrder : first ≤ last) (hLast : last < boundary.length)
    (u : V) : u ∈ (boundary.drop first).take (last - first + 1) ↔
    ∃ (i : ℕ) (hi : i < boundary.length), first ≤ i ∧ i ≤ last ∧ boundary[i]'hi = u := by
  have hLength : ((boundary.drop first).take (last - first + 1)).length = last - first + 1 := by
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi' : i < last - first + 1 := hi.trans_eq hLength
    refine ⟨first + i, by omega, by omega, by omega, ?_⟩
    simpa only [List.getElem_take, List.getElem_drop] using he
  · rintro ⟨i, hi, hFirst, hLast, hRead⟩
    refine ⟨i - first, by rw [hLength]; omega, ?_⟩
    simpa only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hFirst] using hRead

private theorem mem_wrapped_arc {V : Type*} (boundary : List V) {first last : ℕ}
    (hOrder : first ≤ last) (hLast : last < boundary.length) (u : V) :
    u ∈ boundary.drop last ++ boundary.take (first + 1) ↔
      ∃ (i : ℕ) (hi : i < boundary.length), (i ≤ first ∨ last ≤ i) ∧ boundary[i]'hi = u := by
  rw [List.mem_append, List.mem_iff_getElem, List.mem_iff_getElem]
  constructor
  · rintro (⟨i, hi, hRead⟩ | ⟨i, hi, hRead⟩)
    · rw [List.length_drop] at hi
      exact ⟨last + i, by omega, Or.inr (by omega), by simpa only [List.getElem_drop] using hRead⟩
    · rw [List.length_take] at hi
      exact ⟨i, by omega, Or.inl (by omega), by simpa only [List.getElem_take] using hRead⟩
  · rintro ⟨i, hi, hPlace, hRead⟩
    rcases hPlace with hFront | hBack
    · exact Or.inr ⟨i, by rw [List.length_take]; omega, by simpa only [List.getElem_take] using hRead⟩
    · exact Or.inl ⟨i - last, by rw [List.length_drop]; omega,
        by simpa only [List.getElem_drop, Nat.add_sub_of_le hBack] using hRead⟩

theorem splitBoundaryList_verified {V : Type*} [DecidableEq V] (boundary : List V) (hUnique : boundary.Nodup)
    (first last : ℕ) (hLast : last < boundary.length) (hMiddle : first + 1 < last)
    (hWrap : last + 1 < boundary.length + first) :
    let result := splitBoundaryList boundary first last
    result.out.1.Nodup ∧ result.out.2.Nodup ∧
    3 ≤ result.out.1.length ∧ result.out.1.length < boundary.length ∧
    3 ≤ result.out.2.length ∧ result.out.2.length < boundary.length ∧
    result.out.1.length + result.out.2.length = boundary.length + 2 ∧
    result.out.1.toFinset ∪ result.out.2.toFinset = boundary.toFinset ∧
    result.out.1.toFinset ∩ result.out.2.toFinset = {boundary[first]'(by omega), boundary[last]} ∧
    result.steps = 32 * boundary.length + 12 := by
  let a := (boundary.drop first).take (last - first + 1)
  let b := boundary.drop last ++ boundary.take (first + 1)
  have hOrder : first ≤ last := by omega
  have hLenA : a.length = last - first + 1 := by
    dsimp only [a]
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  have hLenB : b.length = boundary.length - last + first + 1 := by
    dsimp only [b]
    rw [List.length_append, List.length_drop, List.length_take, min_eq_left (by omega)]
    omega
  have hNodupA : a.Nodup := hUnique.drop.take
  have hNodupB : b.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hUnique.drop, hUnique.take, ?_⟩
    intro x hx y hy he
    obtain ⟨i, hi, hE⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, hF⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_drop] at hi
    rw [List.length_take] at hj
    have hE' : boundary[last + i]'(by omega) = x := by simpa only [List.getElem_drop] using hE
    have hF' : boundary[j]'(by omega) = y := by simpa only [List.getElem_take] using hF
    have hEq := hUnique.eq_of_getElem_eq (by omega) (by omega) ((hE'.trans he).trans hF'.symm)
    omega
  refine ⟨hNodupA, hNodupB, by change 3 ≤ a.length; omega, by change a.length < _; omega,
    by change 3 ≤ b.length; omega, by change b.length < _; omega, by change a.length + b.length = _; omega, ?_, ?_, rfl⟩
  · change a.toFinset ∪ b.toFinset = boundary.toFinset
    ext u
    simp only [Finset.mem_union, List.mem_toFinset, mem_arc boundary hOrder hLast, mem_wrapped_arc boundary hOrder hLast,
      List.mem_iff_getElem (l := boundary), a, b]
    constructor
    · rintro (⟨i, hi, _, _, he⟩ | ⟨i, hi, _, he⟩) <;> exact ⟨i, hi, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases hPlace : first ≤ i ∧ i ≤ last
      · exact Or.inl ⟨i, hi, hPlace.1, hPlace.2, he⟩
      · exact Or.inr ⟨i, hi, by omega, he⟩
  · change a.toFinset ∩ b.toFinset = {boundary[first]'(by omega), boundary[last]}
    ext u
    simp only [Finset.mem_inter, List.mem_toFinset, mem_arc boundary hOrder hLast, mem_wrapped_arc boundary hOrder hLast,
      Finset.mem_insert, Finset.mem_singleton, a, b]
    constructor
    · rintro ⟨⟨i, hi, hFirst, hLastI, hI⟩, ⟨j, hj, hPlace, hJ⟩⟩
      obtain rfl := hUnique.eq_of_getElem_eq hi hj (hI.trans hJ.symm)
      rcases hPlace with hLo | hHi
      · obtain rfl : i = first := by omega
        exact Or.inl hI.symm
      · obtain rfl : i = last := by omega
        exact Or.inr hI.symm
    · rintro (rfl | rfl)
      · exact ⟨⟨first, by omega, le_rfl, hOrder, rfl⟩, ⟨first, by omega, Or.inl le_rfl, rfl⟩⟩
      · exact ⟨⟨last, hLast, hOrder, le_rfl, rfl⟩, ⟨last, hLast, Or.inr le_rfl, rfl⟩⟩

end ConvexLean.PolygonVisibility
