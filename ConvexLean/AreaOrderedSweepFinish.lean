import ConvexLean.AreaOrderedSweepInput
import ConvexLean.AreaCompactUpperDirectory

/-! Compact the retained writes, rows, and sorted cap tape in the same order. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)
open scoped BigOperators

noncomputable section

private theorem castUpperCaps {a b : ℕ} (h : a = b) (lift : Fin a → Lift) (newLift : Fin b → Lift)
    (hLift : ∀ i, newLift (Fin.cast h i) = lift i) (rows : Array (BoundaryCursorData (Fin a)))
    (caps : List (UpperMergeMarker a)) (good : UpperChildCapTape lift Finset.univ rows caps) :
    UpperChildCapTape newLift Finset.univ (h ▸ rows) (h ▸ caps) := by
  subst b
  have he : newLift = lift := funext hLift
  subst newLift
  exact good

private theorem castUpperCaps_length {a b : ℕ} (h : a = b) (marks : List (UpperMergeMarker a)) :
    (h ▸ marks : List (UpperMergeMarker b)).length = marks.length := by
  subst b
  rfl

private theorem castStrictSupport {a b : ℕ} (h : a = b) (lift : Fin a → Lift) (newLift : Fin b → Lift)
    (hLift : ∀ i, newLift (Fin.cast h i) = lift i)
    (good : ∀ i, ∃ q, StrictSupport (Set.range lift) (lift i) q) :
    ∀ i, ∃ q, StrictSupport (Set.range newLift) (newLift i) q := by
  subst b
  have he : newLift = lift := funext hLift
  subst newLift
  exact good

structure IndexedSweepFinish (ws original : List Write) (n : ℕ) (lift : Fin n → Lift) where
  sublist : ws.Sublist original
  mask : Vector Bool n
  rows : Array (BoundaryCursorData (Fin n))
  caps : List (UpperMergeMarker n)
  closed : ClosedUpperBoundaryDirectory lift (prepareRetainedRanks mask).out.activeBlock rows
  labels : ∀ i ∈ (prepareRetainedRanks mask).out.activeBlock, ∀ p,
    (p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining ∨ (rows.getD i.val (emptyBoundaryCursor _)).previous = some p) →
    ∀ j ∈ pieceLabels (some p), j ∈ (prepareRetainedRanks mask).out.activeBlock
  envelope : original ≠ [] → UpperEnvelopeCovered (liftedSites original)
    (lift '' ((prepareRetainedRanks mask).out.activeBlock : Set (Fin n)))
  rowMass : ∑ i ∈ (prepareRetainedRanks mask).out.activeBlock,
    (rows.getD i.val (emptyBoundaryCursor _)).remaining.length ≤ 14 * (prepareRetainedRanks mask).out.old.size
  capTape : UpperChildCapTape lift (prepareRetainedRanks mask).out.activeBlock rows caps
  capMass : caps.length ≤ 16 * (prepareRetainedRanks mask).out.old.size
  strict : ∀ i ∈ (prepareRetainedRanks mask).out.activeBlock, ∃ q,
    StrictSupport (Set.range lift) (lift i) q

abbrev OrderedSweepFinish (ws original : List Write) :=
  IndexedSweepFinish ws original ws.length (fun i => ((indexedWrites ws).get i).lift)

def IndexedSweepFinish.normalize {ws original : List Write} {n : ℕ} {lift : Fin n → Lift}
    (f : IndexedSweepFinish ws original n lift) (h : n = ws.length)
    (hLift : ∀ i, ((indexedWrites ws).get (Fin.cast h i)).lift = lift i) : OrderedSweepFinish ws original := by
  subst n
  have he : (fun i => ((indexedWrites ws).get i).lift) = lift := funext hLift
  subst lift
  exact f

theorem IndexedSweepFinish.normalize_work {ws original : List Write} {n : ℕ} {lift : Fin n → Lift}
    (f : IndexedSweepFinish ws original n lift) (h : n = ws.length)
    (hLift : ∀ i, ((indexedWrites ws).get (Fin.cast h i)).lift = lift i) :
    indexedBoundaryWork ws.length (f.normalize h hLift).rows = indexedBoundaryWork n f.rows ∧
      (f.normalize h hLift).caps.length = f.caps.length := by
  subst n
  have he : (fun i => ((indexedWrites ws).get i).lift) = lift := funext hLift
  subst lift
  exact ⟨rfl, rfl⟩

def OrderedSweepFinish.compact {ws original : List Write} (f : OrderedSweepFinish ws original) :
    Counted (OrderedHullState original) := by
  let rank := (prepareRetainedRanks f.mask).out
  let directory := prepareCompactedOrderedDirectory ws original 14 f.sublist f.mask f.rows f.closed f.labels f.envelope f.rowMass
  let marks := compactUpperCaps rank f.caps
  let lift := fun i : Fin ws.length => ((indexedWrites ws).get i).lift
  let newLift := fun i : Fin directory.out.retained.length => ((indexedWrites directory.out.retained).get i).lift
  have hSize : directory.out.retained.length = rank.old.size := compactRetainedWrites_length ws rank
  have hLift (i : Fin rank.old.size) : newLift (Fin.cast hSize.symm i) = lift (rank.oldIndex i) :=
    congrArg Write.lift (compactRetainedWrites_get ws rank i)
  have hTape : UpperChildCapTape newLift Finset.univ directory.out.rows (hSize.symm ▸ marks.out) :=
    castUpperCaps hSize.symm (lift ∘ rank.oldIndex) newLift hLift _ _ (UpperChildCapTape.compact f.mask lift f.rows f.caps f.capTape)
  have hMass : (hSize.symm ▸ marks.out : List (UpperMergeMarker directory.out.retained.length)).length ≤
      16 * directory.out.retained.length := by
    rw [castUpperCaps_length, hSize]
    exact (compactUpperCaps_verified rank f.caps f.capTape.sorted).2.2.1.trans f.capMass
  have hStrict (i : Fin rank.old.size) : ∃ q, StrictSupport (Set.range (lift ∘ rank.oldIndex)) (lift (rank.oldIndex i)) q := by
    have hi : rank.oldIndex i ∈ rank.activeBlock := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨q, hq⟩ := f.strict _ hi
    refine ⟨q, fun x hx hv => ?_⟩
    obtain ⟨j, hj⟩ := hx
    exact hq x ⟨rank.oldIndex j, hj⟩ hv
  exact ⟨⟨directory.out, ⟨hSize.symm ▸ marks.out, hTape, hMass, castStrictSupport hSize.symm _ newLift hLift hStrict⟩⟩,
    directory.steps + marks.steps + 4⟩

theorem OrderedSweepFinish.compact_steps {ws original : List Write} (f : OrderedSweepFinish ws original) :
    f.compact.steps ≤ 16 * indexedBoundaryWork ws.length f.rows + 88 * ws.length + 36 * f.caps.length + 40 := by
  have hWork := prepareCompactedOrderedDirectory_steps ws original 14 f.sublist f.mask f.rows f.closed f.labels f.envelope f.rowMass
  change (prepareCompactedOrderedDirectory ws original 14 f.sublist f.mask f.rows f.closed f.labels f.envelope f.rowMass).steps +
    (36 * f.caps.length + 4) + 4 ≤ _
  omega

end
end ConvexLean.AreaBuckets
