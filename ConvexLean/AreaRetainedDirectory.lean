import ConvexLean.AreaRetainedRanks
import ConvexLean.AreaClosedBoundaryStep

/-! Compact cursor rows and keep their exact slices after rank reassignment. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped BigOperators

def RetainedRanks.activeBlock {n : ℕ} (rank : RetainedRanks n) : Finset (Fin n) :=
  Finset.univ.image rank.oldIndex

def RetainedRanks.relabelFor {n : ℕ} (rank : RetainedRanks n) (owner : Fin rank.old.size) (j : Fin n) :
    Fin rank.old.size := (rank.newIndex j).getD owner

theorem RetainedRanks.relabel_roundtrip {n : ℕ} (rank : RetainedRanks n)
    (hInverse : ∀ i, rank.newIndex (rank.oldIndex i) = some i) (owner : Fin rank.old.size) {j : Fin n}
    (hj : j ∈ rank.activeBlock) : rank.oldIndex (rank.relabelFor owner j) = j := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  simp [RetainedRanks.relabelFor, hInverse]

def compactBoundaryRows {n : ℕ} (rank : RetainedRanks n) (rows : Array (BoundaryCursorData (Fin n))) :
    Counted (Array (BoundaryCursorData (Fin rank.old.size))) :=
  ⟨Array.ofFn fun i => (rows.getD (rank.oldIndex i).val (emptyBoundaryCursor _)).relabel (rank.relabelFor i),
    16 * indexedBoundaryWork n rows + 24 * rank.old.size + 8⟩

theorem compactBoundaryRows_lookup {n : ℕ} (rank : RetainedRanks n) (rows : Array (BoundaryCursorData (Fin n)))
    (i : Fin rank.old.size) :
    (compactBoundaryRows rank rows).out.getD i.val (emptyBoundaryCursor _) =
      (rows.getD (rank.oldIndex i).val (emptyBoundaryCursor _)).relabel (rank.relabelFor i) := by
  have hi : i.val < (compactBoundaryRows rank rows).out.size := by simp [compactBoundaryRows]
  rw [Array.getD, dite_eq_left hi]
  change (compactBoundaryRows rank rows).out[i.val] = _
  simp [compactBoundaryRows]

theorem compactBoundaryRows_work {n : ℕ} (rank : RetainedRanks n) (rows : Array (BoundaryCursorData (Fin n)))
    (hOrder : StrictMono rank.oldIndex) :
    indexedBoundaryWork rank.old.size (compactBoundaryRows rank rows).out =
      ∑ i ∈ rank.activeBlock, (rows.getD i.val (emptyBoundaryCursor _)).remaining.length := by
  let count (i : Fin n) := (rows.getD i.val (emptyBoundaryCursor _)).remaining.length
  calc
    _ = ∑ i : Fin rank.old.size, count (rank.oldIndex i) := by
      unfold indexedBoundaryWork
      apply Finset.sum_congr rfl
      intro i _
      rw [compactBoundaryRows_lookup]
      exact List.length_map _
    _ = _ := by
      symm
      exact Finset.sum_image (fun _ _ _ _ he => hOrder.injective he)

theorem compactBoundaryRows_budget {n : ℕ} (mask : Vector Bool n) (rows : Array (BoundaryCursorData (Fin n))) :
    let rank := (prepareRetainedRanks mask).out
    let output := compactBoundaryRows rank rows
    output.out.size = rank.old.size ∧
      indexedBoundaryWork rank.old.size output.out ≤ indexedBoundaryWork n rows ∧
      (prepareRetainedRanks mask).steps + output.steps ≤ 16 * indexedBoundaryWork n rows + 76 * n + 20 := by
  let rank := (prepareRetainedRanks mask).out
  let output := compactBoundaryRows rank rows
  obtain ⟨hOrder, _, _, hN, hRank⟩ := prepareRetainedRanks_verified mask
  refine ⟨by simp [compactBoundaryRows], ?_, ?_⟩
  · rw [compactBoundaryRows_work rank rows hOrder]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · change (prepareRetainedRanks mask).steps + (16 * indexedBoundaryWork n rows + 24 * rank.old.size + 8) ≤ _
    change rank.old.size ≤ n at hN
    omega

private theorem relabelSlice_from_roundtrip {U V : Type*} (old : U → V) (rename : V → U)
    (lift : V → Lift) (sites : Set Lift) (owner : U) {p : BoundaryPiece V} {y : ℝ}
    (hPiece : BoundarySlice lift sites (old owner) p y)
    (hLabels : ∀ j ∈ pieceLabels (some p), old (rename j) = j) :
    BoundarySlice (lift ∘ old) sites owner (p.relabel rename) y := by
  constructor
  · intro x
    exact (p.relabel_allows rename y x).trans (hPiece.exactAt x)
  · intro bound hb
    obtain ⟨raw, hRaw, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hne, hSite, hTie⟩ := hPiece.westLabel raw hRaw
    have hKeep : old (rename raw.neighbor) = raw.neighbor := hLabels _ (by simp [pieceLabels, hRaw])
    change rename raw.neighbor ≠ owner ∧ lift (old (rename raw.neighbor)) ∈ sites ∧
      value (raw.line.eval y, y) (lift (old (rename raw.neighbor))) = value (raw.line.eval y, y) (lift (old owner))
    exact ⟨fun he => hne (hKeep.symm.trans (congrArg old he)), hKeep.symm ▸ hSite, hKeep.symm ▸ hTie⟩
  · intro bound hb
    obtain ⟨raw, hRaw, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨hne, hSite, hTie⟩ := hPiece.eastLabel raw hRaw
    have hKeep : old (rename raw.neighbor) = raw.neighbor := hLabels _ (by simp [pieceLabels, hRaw])
    change rename raw.neighbor ≠ owner ∧ lift (old (rename raw.neighbor)) ∈ sites ∧
      value (raw.line.eval y, y) (lift (old (rename raw.neighbor))) = value (raw.line.eval y, y) (lift (old owner))
    exact ⟨fun he => hne (hKeep.symm.trans (congrArg old he)), hKeep.symm ▸ hSite, hKeep.symm ▸ hTie⟩

theorem compactLift_set {n : ℕ} (rank : RetainedRanks n) (lift : Fin n → Lift) :
    (lift ∘ rank.oldIndex) '' ((Finset.univ : Finset (Fin rank.old.size)) : Set (Fin rank.old.size)) =
      lift '' (rank.activeBlock : Set (Fin n)) := by
  ext z
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨rank.oldIndex i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, hi, rfl⟩

private theorem advanceHead_stored {V : Type*} (y : ℝ) (pieces : List (BoundaryPiece V)) {p : BoundaryPiece V}
    (h : (advanceBoundary y pieces).out.head? = some p) : p ∈ pieces := by
  obtain ⟨⟨prior, hSplit, _⟩, _⟩ := advanceBoundary_spec y pieces
  rw [hSplit]
  exact List.mem_append_right prior (List.mem_of_head? h)

theorem compactBoundaryRows_closed {n : ℕ} (rank : RetainedRanks n) (lift : Fin n → Lift)
    (rows : Array (BoundaryCursorData (Fin n))) (hInverse : ∀ i, rank.newIndex (rank.oldIndex i) = some i)
    (directory : ClosedUpperBoundaryDirectory lift rank.activeBlock rows)
    (hLabels : ∀ i ∈ rank.activeBlock, ∀ p,
      (p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining ∨
        (rows.getD i.val (emptyBoundaryCursor _)).previous = some p) →
      ∀ j ∈ pieceLabels (some p), j ∈ rank.activeBlock) :
    ClosedUpperBoundaryDirectory (lift ∘ rank.oldIndex) Finset.univ (compactBoundaryRows rank rows).out := by
  have hSites := compactLift_set rank lift
  have active (i : Fin rank.old.size) : rank.oldIndex i ∈ rank.activeBlock :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  constructor
  · constructor
    · intro i _
      rw [compactBoundaryRows_lookup]
      exact (directory.order (rank.oldIndex i) (active i)).map _ (fun _ _ h => h)
    · intro i _ y x hMax
      rw [hSites] at hMax
      obtain ⟨p, hp, hSlice⟩ := directory.cover (rank.oldIndex i) (active i) y x hMax
      have hStored := advanceHead_stored y _ hp
      have hLabels' j hj := rank.relabel_roundtrip hInverse i (hLabels _ (active i) p (Or.inl hStored) j hj)
      refine ⟨p.relabel (rank.relabelFor i), ?_, hSites.symm ▸ relabelSlice_from_roundtrip rank.oldIndex
        (rank.relabelFor i) lift _ i hSlice hLabels'⟩
      rw [compactBoundaryRows_lookup]
      change (advanceBoundary y ((rows.getD (rank.oldIndex i).val (emptyBoundaryCursor _)).remaining.map
        (BoundaryPiece.relabel (rank.relabelFor i)))).out.head? = _
      rw [advanceBoundary_relabel, List.head?_map, hp]
      rfl
    · intro i _ piece hPiece j hNeighbor
      rw [compactBoundaryRows_lookup] at hPiece
      let row := rows.getD (rank.oldIndex i).val (emptyBoundaryCursor _)
      change piece ∈ row.remaining.map (BoundaryPiece.relabel (rank.relabelFor i)) ∨
        row.previous.map (BoundaryPiece.relabel (rank.relabelFor i)) = some piece at hPiece
      have hOriginal : ∃ p, (p ∈ row.remaining ∨ row.previous = some p) ∧ p.relabel (rank.relabelFor i) = piece := by
        rcases hPiece with hMem | hPrev
        · obtain ⟨p, hp, he⟩ := List.mem_map.mp hMem
          exact ⟨p, Or.inl hp, he⟩
        · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hPrev
          exact ⟨p, Or.inr hp, he⟩
      obtain ⟨p, hp, rfl⟩ := hOriginal
      change j ∈ pieceLabels ((some p).map (BoundaryPiece.relabel (rank.relabelFor i))) at hNeighbor
      rw [pieceLabels_relabel] at hNeighbor
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hNeighbor
      have hRelabel := rank.relabel_roundtrip hInverse i (hLabels _ (active i) p hp j hj)
      rw [hSites, Function.comp_apply, Function.comp_apply, hRelabel]
      exact directory.labels _ (active i) p hp j hj
  · intro i _ start piece hHead y hTime hEnd
    have hCursor : boundaryCursorAt (compactBoundaryRows rank rows).out start i =
        (boundaryCursorAt rows start (rank.oldIndex i)).relabel (rank.relabelFor i) := by
      unfold boundaryCursorAt
      rw [compactBoundaryRows_lookup]
      exact advanceBoundaryWithPrevious_relabel (rank.relabelFor i) start _ _
    rw [hCursor] at hHead
    change ((boundaryCursorAt rows start (rank.oldIndex i)).remaining.map
      (BoundaryPiece.relabel (rank.relabelFor i))).head? = some piece at hHead
    rw [List.head?_map] at hHead
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hHead
    have hStored : p ∈ (rows.getD (rank.oldIndex i).val (emptyBoundaryCursor _)).remaining := by
      unfold boundaryCursorAt at hp
      rw [(advanceBoundaryWithPrevious_remaining _ _ _).1] at hp
      exact advanceHead_stored start _ hp
    have hSlice := directory.closed _ (active i) start p hp y hTime hEnd
    have hLabels' j hj := rank.relabel_roundtrip hInverse i (hLabels _ (active i) p (Or.inl hStored) j hj)
    exact hSites.symm ▸ relabelSlice_from_roundtrip rank.oldIndex (rank.relabelFor i) lift _ i hSlice hLabels'

end ConvexLean.AreaEnvelope
