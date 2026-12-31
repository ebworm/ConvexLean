import ConvexLean.AreaPointLocation

/-! Replacing finitely many closed tiles by closed subsets with the same
interiors preserves the interior of their union. -/

namespace ConvexLean.AreaPointLocation

private theorem union_list_cons {A : Type*} (rows : List A) (a : A) (s : A → Set Point) :
    (⋃ b ∈ a :: rows, s b) = s a ∪ ⋃ b ∈ rows, s b := by
  ext q
  simp only [Set.mem_iUnion, exists_prop, Set.mem_union, List.mem_cons]
  constructor
  · rintro ⟨b, rfl | hb, hq⟩
    · exact Or.inl hq
    · exact Or.inr ⟨b, hb, hq⟩
  · rintro (hq | ⟨b, hb, hq⟩)
    · exact ⟨a, Or.inl rfl, hq⟩
    · exact ⟨b, Or.inr hb, hq⟩

theorem isClosed_union_list {A : Type*} (rows : List A) (s : A → Set Point)
    (hClosed : ∀ a ∈ rows, IsClosed (s a)) : IsClosed (⋃ a ∈ rows, s a) := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    rw [union_list_cons]
    exact (hClosed a List.mem_cons_self).union (ih (fun b hb => hClosed b (List.mem_cons_of_mem a hb)))

private def avoidFrontiers {A : Type*} (rows : List A) (s : A → Set Point) : Set Point :=
  {q | ∀ a ∈ rows, q ∉ frontier (s a)}

private theorem avoidFrontiers_dense {A : Type*} (rows : List A) (s : A → Set Point)
    (hClosed : ∀ a ∈ rows, IsClosed (s a)) : Dense (avoidFrontiers rows s) := by
  induction rows with
  | nil => simp [avoidFrontiers, dense_univ]
  | cons a rows ih =>
    have he : avoidFrontiers (a :: rows) s = (frontier (s a))ᶜ ∩ avoidFrontiers rows s := by
      ext q
      simp [avoidFrontiers]
    rw [he]
    have hDense := interior_eq_empty_iff_dense_compl.mp (interior_frontier (hClosed a List.mem_cons_self))
    exact hDense.inter_of_isOpen_left (ih (fun b hb => hClosed b (List.mem_cons_of_mem a hb)))
      isClosed_frontier.isOpen_compl

theorem interior_union_list_eq {A : Type*} (rows : List A) (s t : A → Set Point)
    (hS : ∀ a ∈ rows, IsClosed (s a)) (hT : ∀ a ∈ rows, IsClosed (t a))
    (hSub : ∀ a ∈ rows, t a ⊆ s a) (hInterior : ∀ a ∈ rows, interior (s a) = interior (t a)) :
    interior (⋃ a ∈ rows, s a) = interior (⋃ a ∈ rows, t a) := by
  let S := ⋃ a ∈ rows, s a
  let T := ⋃ a ∈ rows, t a
  have hTS : T ⊆ S := by
    intro q hq
    obtain ⟨a, ha, hQ⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hSub a ha hQ⟩
  apply Set.Subset.antisymm _ (interior_mono hTS)
  apply interior_maximal _ isOpen_interior
  have hDense := avoidFrontiers_dense rows s hS
  apply (hDense.open_subset_closure_inter (t := interior S) isOpen_interior).trans
  apply closure_minimal _ (isClosed_union_list rows t hT)
  rintro q ⟨hq, hFrontier⟩
  obtain ⟨a, ha, hQ⟩ := Set.mem_iUnion₂.mp (interior_subset hq)
  have hNot : q ∉ frontier (s a) := hFrontier a ha
  have hIn : q ∈ interior (s a) := by
    rw [frontier, (hS a ha).closure_eq] at hNot
    by_contra h
    exact hNot ⟨hQ, h⟩
  rw [hInterior a ha] at hIn
  exact Set.mem_iUnion₂.mpr ⟨a, ha, interior_subset hIn⟩

end ConvexLean.AreaPointLocation
