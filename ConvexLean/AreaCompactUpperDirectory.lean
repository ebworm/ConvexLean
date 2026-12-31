import ConvexLean.AreaRetainedWrites

/-! Export a retained parent directory as the compact input to the next merge. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)
open scoped BigOperators

noncomputable section

private theorem castBoundary_size {a b : ℕ} (h : a = b) (rows : Array (BoundaryCursorData (Fin a))) :
    ((h ▸ rows : Array (BoundaryCursorData (Fin b)))).size = rows.size := by subst b; rfl

private theorem castBoundary_work {a b : ℕ} (h : a = b) (rows : Array (BoundaryCursorData (Fin a))) :
    indexedBoundaryWork b (h ▸ rows) = indexedBoundaryWork a rows := by subst b; rfl

private theorem castBoundary_closed {a b : ℕ} (h : a = b) (before : Fin a → Lift) (after : Fin b → Lift)
    (hLift : ∀ i, after (Fin.cast h i) = before i) (rows : Array (BoundaryCursorData (Fin a)))
    (hClosed : ClosedUpperBoundaryDirectory before Finset.univ rows) :
    ClosedUpperBoundaryDirectory after Finset.univ (h ▸ rows) := by
  subst b
  have he : after = before := funext hLift
  exact he.symm ▸ hClosed

def prepareCompactedOrderedDirectory (ws original : List Write) (pieceFactor : ℕ) (hSub : ws.Sublist original)
    (mask : Vector Bool ws.length) (rows : Array (BoundaryCursorData (Fin ws.length)))
    (closed : ClosedUpperBoundaryDirectory (fun i => ((indexedWrites ws).get i).lift)
      (prepareRetainedRanks mask).out.activeBlock rows)
    (hLabels : ∀ i ∈ (prepareRetainedRanks mask).out.activeBlock, ∀ p,
      (p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining ∨ (rows.getD i.val (emptyBoundaryCursor _)).previous = some p) →
      ∀ j ∈ pieceLabels (some p), j ∈ (prepareRetainedRanks mask).out.activeBlock)
    (hEnvelope : original ≠ [] → UpperEnvelopeCovered (liftedSites original)
      ((fun i => ((indexedWrites ws).get i).lift) '' ((prepareRetainedRanks mask).out.activeBlock : Set (Fin ws.length))))
    (hMass : ∑ i ∈ (prepareRetainedRanks mask).out.activeBlock,
      (rows.getD i.val (emptyBoundaryCursor _)).remaining.length ≤ pieceFactor * (prepareRetainedRanks mask).out.old.size) :
    Counted (CertifiedOrderedDirectory pieceFactor original) := by
  let ranks := prepareRetainedRanks mask
  let preparedWrites := compactRetainedWrites ws ranks.out
  let kept := preparedWrites.out
  let compact := compactBoundaryRows ranks.out rows
  have hSize : kept.length = ranks.out.old.size := compactRetainedWrites_length ws ranks.out
  let newRows : Array (BoundaryCursorData (Fin kept.length)) := hSize.symm ▸ compact.out
  have hSpec := prepareRetainedRanks_verified mask
  have hInverse := hSpec.2.2.1
  have hWork := (compactBoundaryRows_work ranks.out rows hSpec.1).trans_le hMass
  have hMask (i : Fin ranks.out.old.size) : ((indexedWrites kept).get (Fin.cast hSize.symm i)).lift =
      ((indexedWrites ws).get (ranks.out.oldIndex i)).lift := congrArg Write.lift (compactRetainedWrites_get ws ranks.out i)
  have hClosed := compactBoundaryRows_closed ranks.out (fun i => ((indexedWrites ws).get i).lift) rows hInverse closed hLabels
  have hExact : ClosedUpperBoundaryDirectory (fun i => ((indexedWrites kept).get i).lift) Finset.univ newRows :=
    castBoundary_closed hSize.symm _ _ hMask _ hClosed
  have hN : newRows.size = kept.length := by
    change (hSize.symm ▸ compact.out : Array (BoundaryCursorData (Fin kept.length))).size = _
    rw [castBoundary_size, hSize]
    exact (compactBoundaryRows_budget mask rows).1
  have hLimit : indexedBoundaryWork kept.length newRows ≤ pieceFactor * kept.length := by
    have he : indexedBoundaryWork kept.length newRows = indexedBoundaryWork ranks.out.old.size compact.out :=
      castBoundary_work hSize.symm compact.out
    exact he.trans_le (hWork.trans_eq (congrArg (pieceFactor * ·) hSize.symm))
  have hKeep : kept.Sublist original := (compactRetainedWrites_sublist ws mask).trans hSub
  have hCover (hn : original ≠ []) : UpperEnvelopeCovered (liftedSites original) (liftedSites kept) := by
    rw [compactRetainedWrites_sites ws ranks.out]
    exact hEnvelope hn
  exact ⟨⟨kept, hKeep, hCover, newRows, hN, hExact, hLimit⟩, ranks.steps + compact.steps + preparedWrites.steps + 8⟩

theorem prepareCompactedOrderedDirectory_steps (ws original : List Write) (pieceFactor : ℕ) (hSub : ws.Sublist original)
    (mask : Vector Bool ws.length) (rows : Array (BoundaryCursorData (Fin ws.length)))
    (closed : ClosedUpperBoundaryDirectory (fun i => ((indexedWrites ws).get i).lift)
      (prepareRetainedRanks mask).out.activeBlock rows)
    (hLabels : ∀ i ∈ (prepareRetainedRanks mask).out.activeBlock, ∀ p,
      (p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining ∨ (rows.getD i.val (emptyBoundaryCursor _)).previous = some p) →
      ∀ j ∈ pieceLabels (some p), j ∈ (prepareRetainedRanks mask).out.activeBlock)
    (hEnvelope : original ≠ [] → UpperEnvelopeCovered (liftedSites original)
      ((fun i => ((indexedWrites ws).get i).lift) '' ((prepareRetainedRanks mask).out.activeBlock : Set (Fin ws.length))))
    (hMass : ∑ i ∈ (prepareRetainedRanks mask).out.activeBlock,
      (rows.getD i.val (emptyBoundaryCursor _)).remaining.length ≤ pieceFactor * (prepareRetainedRanks mask).out.old.size) :
    (prepareCompactedOrderedDirectory ws original pieceFactor hSub mask rows closed hLabels hEnvelope hMass).steps ≤
      16 * indexedBoundaryWork ws.length rows + 88 * ws.length + 32 := by
  let ranks := prepareRetainedRanks mask
  have hN := (prepareRetainedRanks_verified mask).2.2.2.1
  have hCompact := (compactBoundaryRows_budget mask rows).2.2
  change ranks.out.old.size ≤ ws.length at hN
  change ranks.steps + (compactBoundaryRows ranks.out rows).steps ≤
    16 * indexedBoundaryWork ws.length rows + 76 * ws.length + 20 at hCompact
  change ranks.steps + (compactBoundaryRows ranks.out rows).steps + (12 * ranks.out.old.size + 4) + 8 ≤ _
  omega

end
end ConvexLean.AreaBuckets
