import ConvexLean.AreaBoundaryGlobalMass
import ConvexLean.AreaRetainedDirectory

/-! Compaction preserves changes of active labels, so the compact directory stays linear in size. -/
namespace ConvexLean.AreaEnvelope

open scoped BigOperators

private theorem directionalRuns_map {A B C D : Type*} (transform : A → B) (before : A → C) (after : B → D)
    (pieces : List A) (h : directionalLabelRuns before pieces)
    (hEq : ∀ p ∈ pieces, ∀ q ∈ pieces, before p = before q ↔ after (transform p) = after (transform q)) :
    directionalLabelRuns after (pieces.map transform) := by
  induction pieces with
  | nil => trivial
  | cons p rest ih =>
    cases rest with
    | nil => trivial
    | cons q rest =>
      obtain ⟨hHead, hTail⟩ := h
      refine ⟨?_, ?_⟩
      · intro hDiff hIn
        have hOld := fun he => hDiff ((hEq p List.mem_cons_self q (List.mem_cons_of_mem _ List.mem_cons_self)).mp he)
        change after (transform p) ∈ ((q :: rest).map transform).map after at hIn
        rw [List.map_map] at hIn
        obtain ⟨z, hz, he⟩ := List.mem_map.mp hIn
        have hOldEq := (hEq z (List.mem_cons_of_mem _ hz) p List.mem_cons_self).mpr he
        exact hHead hOld (List.mem_map.mpr ⟨z, hz, hOldEq⟩)
      · exact ih hTail (fun u hu v hv => hEq u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))

private theorem boundsChange_map {A B C D E F : Type*} (transform : A → B)
    (west : A → C) (east : A → D) (newWest : B → E) (newEast : B → F) (pieces : List A)
    (h : boundaryBoundsChange west east pieces)
    (hw : ∀ p ∈ pieces, ∀ q ∈ pieces, newWest (transform p) = newWest (transform q) → west p = west q)
    (he : ∀ p ∈ pieces, ∀ q ∈ pieces, newEast (transform p) = newEast (transform q) → east p = east q) :
    boundaryBoundsChange newWest newEast (pieces.map transform) := by
  induction pieces with
  | nil => trivial
  | cons p rest ih =>
    cases rest with
    | nil => trivial
    | cons q rest =>
      obtain ⟨hHead, hTail⟩ := h
      have hp : p ∈ p :: q :: rest := List.mem_cons_self
      have hq : q ∈ p :: q :: rest := List.mem_cons_of_mem _ List.mem_cons_self
      exact ⟨hHead.imp (fun h hNew => h (hw p hp q hq hNew)) (fun h hNew => h (he p hp q hq hNew)),
        ih hTail (fun u hu v hv => hw u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
          (fun u hu v hv => he u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩

theorem compactBoundaryRows_preserves_coalescing {n : ℕ} (rank : RetainedRanks n)
    (rows : Array (BoundaryCursorData (Fin n))) (hInverse : ∀ i, rank.newIndex (rank.oldIndex i) = some i)
    (hWest : ∀ i ∈ rank.activeBlock, directionalLabelRuns (fun p => p.west.map BoundaryLimit.neighbor)
      (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hEast : ∀ i ∈ rank.activeBlock, directionalLabelRuns (fun p => p.east.map BoundaryLimit.neighbor)
      (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hChange : ∀ i ∈ rank.activeBlock, boundaryBoundsChange (fun p => p.west.map BoundaryLimit.neighbor)
      (fun p => p.east.map BoundaryLimit.neighbor) (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hLabels : ∀ i ∈ rank.activeBlock, ∀ p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining,
      ∀ j ∈ pieceLabels (some p), j ∈ rank.activeBlock) (i : Fin rank.old.size) :
    let pieces := ((compactBoundaryRows rank rows).out.getD i.val (emptyBoundaryCursor _)).remaining
    directionalLabelRuns (fun p => p.west.map BoundaryLimit.neighbor) pieces ∧
      directionalLabelRuns (fun p => p.east.map BoundaryLimit.neighbor) pieces ∧
      boundaryBoundsChange (fun p => p.west.map BoundaryLimit.neighbor) (fun p => p.east.map BoundaryLimit.neighbor) pieces := by
  let site := rank.oldIndex i
  let pieces := (rows.getD site.val (emptyBoundaryCursor _)).remaining
  let tr := BoundaryPiece.relabel (rank.relabelFor i)
  let west := fun p : BoundaryPiece (Fin n) => p.west.map BoundaryLimit.neighbor
  let east := fun p : BoundaryPiece (Fin n) => p.east.map BoundaryLimit.neighbor
  let newWest := fun p : BoundaryPiece (Fin rank.old.size) => p.west.map BoundaryLimit.neighbor
  let newEast := fun p : BoundaryPiece (Fin rank.old.size) => p.east.map BoundaryLimit.neighbor
  have hSite : site ∈ rank.activeBlock := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hW (p : BoundaryPiece (Fin n)) : newWest (tr p) = (west p).map (rank.relabelFor i) := by
    cases h : p.west <;> simp [newWest, tr, west, BoundaryPiece.relabel, BoundaryLimit.relabel, h]
  have hE (p : BoundaryPiece (Fin n)) : newEast (tr p) = (east p).map (rank.relabelFor i) := by
    cases h : p.east <;> simp [newEast, tr, east, BoundaryPiece.relabel, BoundaryLimit.relabel, h]
  have hBackW (p : BoundaryPiece (Fin n)) (hp : p ∈ pieces) : (newWest (tr p)).map rank.oldIndex = west p := by
    rw [hW]
    cases h : west p with
    | none => rfl
    | some j =>
      have hj : j ∈ pieceLabels (some p) := by change j ∈ (west p).toList ++ (east p).toList; simp [h]
      exact congrArg some (rank.relabel_roundtrip hInverse i (hLabels site hSite p hp j hj))
  have hBackE (p : BoundaryPiece (Fin n)) (hp : p ∈ pieces) : (newEast (tr p)).map rank.oldIndex = east p := by
    rw [hE]
    cases h : east p with
    | none => rfl
    | some j =>
      have hj : j ∈ pieceLabels (some p) := by change j ∈ (west p).toList ++ (east p).toList; simp [h]
      exact congrArg some (rank.relabel_roundtrip hInverse i (hLabels site hSite p hp j hj))
  have hWestEq (p : BoundaryPiece (Fin n)) (hp : p ∈ pieces) (q : BoundaryPiece (Fin n)) (hq : q ∈ pieces) :
      west p = west q ↔ newWest (tr p) = newWest (tr q) := by
    constructor
    · intro he
      rw [hW, hW, he]
    · intro he
      rw [← hBackW p hp, ← hBackW q hq, he]
  have hEastEq (p : BoundaryPiece (Fin n)) (hp : p ∈ pieces) (q : BoundaryPiece (Fin n)) (hq : q ∈ pieces) :
      east p = east q ↔ newEast (tr p) = newEast (tr q) := by
    constructor
    · intro he
      rw [hE, hE, he]
    · intro he
      rw [← hBackE p hp, ← hBackE q hq, he]
  intro final
  have hFinal : final = pieces.map tr := by
    change ((compactBoundaryRows rank rows).out.getD i.val (emptyBoundaryCursor _)).remaining = _
    rw [compactBoundaryRows_lookup]
    rfl
  rw [hFinal]
  exact ⟨directionalRuns_map tr west newWest pieces (hWest site hSite) hWestEq,
    directionalRuns_map tr east newEast pieces (hEast site hSite) hEastEq,
    boundsChange_map tr west east newWest newEast pieces (hChange site hSite)
      (fun p hp q hq => (hWestEq p hp q hq).mpr) (fun p hp q hq => (hEastEq p hp q hq).mpr)⟩

theorem compactBoundaryRows_mass_of_coalesced {n : ℕ} (rank : RetainedRanks n) (lift : Fin n → Lift)
    (rows : Array (BoundaryCursorData (Fin n))) (hOrder : StrictMono rank.oldIndex)
    (hX : Function.Injective fun i => (lift i).1.1) (hInverse : ∀ i, rank.newIndex (rank.oldIndex i) = some i)
    (hWest : ∀ i ∈ rank.activeBlock, directionalLabelRuns (fun p => p.west.map BoundaryLimit.neighbor)
      (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hEast : ∀ i ∈ rank.activeBlock, directionalLabelRuns (fun p => p.east.map BoundaryLimit.neighbor)
      (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hChange : ∀ i ∈ rank.activeBlock, boundaryBoundsChange (fun p => p.west.map BoundaryLimit.neighbor)
      (fun p => p.east.map BoundaryLimit.neighbor) (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hLabels : ∀ i ∈ rank.activeBlock, ∀ p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining,
      ∀ j ∈ pieceLabels (some p), j ∈ rank.activeBlock ∧ j ≠ i ∧
        UpperHullEdge (lift '' (rank.activeBlock : Set (Fin n))) (lift i) (lift j)) :
    indexedBoundaryWork rank.old.size (compactBoundaryRows rank rows).out ≤ 14 * rank.old.size := by
  let compact := (compactBoundaryRows rank rows).out
  have hKeep i hi p hp j hj := (hLabels i hi p hp j hj).1
  have hProps i := compactBoundaryRows_preserves_coalescing rank rows hInverse hWest hEast hChange hKeep i
  have hRange : Set.range (lift ∘ rank.oldIndex) = lift '' (rank.activeBlock : Set (Fin n)) := by
    simpa only [Finset.coe_univ, Set.image_univ] using compactLift_set rank lift
  refine coalescedBoundaryRows_mass (lift ∘ rank.oldIndex) (hX.comp hOrder.injective) compact
    (fun i => (hProps i).1) (fun i => (hProps i).2.1) (fun i => (hProps i).2.2) ?_
  intro i p hp j hj
  change p ∈ ((compactBoundaryRows rank rows).out.getD i.val (emptyBoundaryCursor _)).remaining at hp
  rw [compactBoundaryRows_lookup] at hp
  change p ∈ (rows.getD (rank.oldIndex i).val (emptyBoundaryCursor _)).remaining.map
    (BoundaryPiece.relabel (rank.relabelFor i)) at hp
  obtain ⟨piece, hPiece, rfl⟩ := List.mem_map.mp hp
  change j ∈ pieceLabels ((some piece).map (BoundaryPiece.relabel (rank.relabelFor i))) at hj
  rw [pieceLabels_relabel] at hj
  obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hj
  have hi : rank.oldIndex i ∈ rank.activeBlock := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨hOldKeep, hNe, hEdge⟩ := hLabels (rank.oldIndex i) hi piece hPiece old hOld
  have he := rank.relabel_roundtrip hInverse i hOldKeep
  exact ⟨fun h => hNe (he.symm.trans (congrArg rank.oldIndex h)), by simpa only [hRange, Function.comp_apply, he] using hEdge⟩

theorem activeBoundaryRows_mass_of_coalesced {n : ℕ} (rank : RetainedRanks n) (lift : Fin n → Lift)
    (rows : Array (BoundaryCursorData (Fin n))) (hOrder : StrictMono rank.oldIndex)
    (hX : Function.Injective fun i => (lift i).1.1) (hInverse : ∀ i, rank.newIndex (rank.oldIndex i) = some i)
    (hWest : ∀ i ∈ rank.activeBlock, directionalLabelRuns (fun p => p.west.map BoundaryLimit.neighbor)
      (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hEast : ∀ i ∈ rank.activeBlock, directionalLabelRuns (fun p => p.east.map BoundaryLimit.neighbor)
      (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hChange : ∀ i ∈ rank.activeBlock, boundaryBoundsChange (fun p => p.west.map BoundaryLimit.neighbor)
      (fun p => p.east.map BoundaryLimit.neighbor) (rows.getD i.val (emptyBoundaryCursor _)).remaining)
    (hLabels : ∀ i ∈ rank.activeBlock, ∀ p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining,
      ∀ j ∈ pieceLabels (some p), j ∈ rank.activeBlock ∧ j ≠ i ∧
        UpperHullEdge (lift '' (rank.activeBlock : Set (Fin n))) (lift i) (lift j)) :
    (∑ i ∈ rank.activeBlock, (rows.getD i.val (emptyBoundaryCursor _)).remaining.length) ≤ 14 * rank.old.size := by
  rw [← compactBoundaryRows_work rank rows hOrder]
  exact compactBoundaryRows_mass_of_coalesced rank lift rows hOrder hX hInverse hWest hEast hChange hLabels

end ConvexLean.AreaEnvelope
