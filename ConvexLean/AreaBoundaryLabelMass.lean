import ConvexLean.AreaBoundaryLabelOrder

/-! A coalesced row contains at most one change for each new west or
east label, provided each directional label occurs on one interval. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def directionalLabelRuns {α β : Type*} (label : α → β) : List α → Prop
  | a :: b :: tail => (label a ≠ label b → label a ∉ (b :: tail).map label) ∧ directionalLabelRuns label (b :: tail)
  | _ => True

def boundaryBoundsChange {α β γ : Type*} (west : α → β) (east : α → γ) : List α → Prop
  | a :: b :: tail => (west a ≠ west b ∨ east a ≠ east b) ∧ boundaryBoundsChange west east (b :: tail)
  | _ => True

theorem boundaryLabelMass_bound {α β γ : Type*} (west : α → β) (east : α → γ) (pieces : List α)
    (hWest : directionalLabelRuns west pieces) (hEast : directionalLabelRuns east pieces)
    (hChange : boundaryBoundsChange west east pieces) :
    pieces.length ≤ (pieces.map west).toFinset.card + (pieces.map east).toFinset.card := by
  induction pieces with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b tail =>
      obtain ⟨hNoWest, hWestRest⟩ := hWest
      obtain ⟨hNoEast, hEastRest⟩ := hEast
      obtain ⟨hDifferent, hChangeRest⟩ := hChange
      have hLower := ih hWestRest hEastRest hChangeRest
      have hWSet : ((a :: b :: tail).map west).toFinset = insert (west a) ((b :: tail).map west).toFinset :=
        List.toFinset_cons
      have hESet : ((a :: b :: tail).map east).toFinset = insert (east a) ((b :: tail).map east).toFinset :=
        List.toFinset_cons
      rw [hWSet, hESet]
      rcases hDifferent with hW | hE
      · have hAbsent : west a ∉ ((b :: tail).map west).toFinset := fun h => hNoWest hW (List.mem_toFinset.mp h)
        rw [Finset.card_insert_of_notMem hAbsent]
        have hMono := Finset.card_le_card (Finset.subset_insert (east a) ((b :: tail).map east).toFinset)
        simp only [List.length_cons] at hLower ⊢
        omega
      · have hAbsent : east a ∉ ((b :: tail).map east).toFinset := fun h => hNoEast hE (List.mem_toFinset.mp h)
        rw [Finset.card_insert_of_notMem hAbsent]
        have hMono := Finset.card_le_card (Finset.subset_insert (west a) ((b :: tail).map west).toFinset)
        simp only [List.length_cons] at hLower ⊢
        omega

end ConvexLean.AreaEnvelope
