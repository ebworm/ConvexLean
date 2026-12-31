import ConvexLean.PolygonFunnelWindowAgenda

/-! Relate an agenda's binary routes to its integer slot numbers. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.WindowAgenda

noncomputable section

variable {α : Type} {d : ℕ}

theorem Slot.index_lt (slot : Slot d) : slot.index < 2^d := by
  induction slot with
  | here => decide
  | left slot ih => simp only [Slot.index,Nat.pow_succ]; omega
  | right slot ih => simp only [Slot.index,Nat.pow_succ]; omega

theorem Slot.index_injective (d : ℕ) : Function.Injective (Slot.index (d := d)) := by
  intro k q he
  induction k with
  | here => cases q; rfl
  | left k ih =>
    cases q with
    | left q =>
      simp only [Slot.index] at he
      exact congrArg Slot.left (ih (by omega))
    | right q => simp only [Slot.index] at he; omega
  | right k ih =>
    cases q with
    | left q => simp only [Slot.index] at he; omega
    | right q =>
      simp only [Slot.index] at he
      exact congrArg Slot.right (ih (by omega))

theorem slotAt_index (slot : Slot d) : (slotAt d slot.index).out = slot :=
  Slot.index_injective d (slotAt_verified d slot.index slot.index_lt).1

theorem empty_slot_get (k : Slot d) : (Tree.empty d : Tree α d).get k = none := by
  induction k with
  | here => rfl
  | left k ih => exact ih
  | right k ih => exact ih

theorem Valid.minimum_located_at_index {key : α → ℝ} {t : Tree α d} (h : Valid key t) {a : α}
    (hMin : t.minimum = some a) : ∃ i < 2^d, t.get (slotAt d i).out = some a := by
  have hEarliest := h.minimum_is_earliest
  rw [hMin] at hEarliest
  obtain ⟨k,hGet⟩ := hEarliest.1
  exact ⟨k.index,k.index_lt,by rwa [slotAt_index]⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.WindowAgenda
