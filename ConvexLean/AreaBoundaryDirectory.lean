import ConvexLean.AreaBoundaryNeighborhood
import ConvexLean.AreaIndexedBridgeEvent
import ConvexLean.AreaUpperFaceCertificate

/-! A child directory certifies every stored boundary label, and the
current piece gives the exact slice whenever the owner is a maximizer.
These properties suffice to construct the event certificates used by the
indexed merge. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

structure UpperBoundaryDirectory {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) : Prop where
  order : ∀ i ∈ block, (rows.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore
  cover : ∀ i ∈ block, ∀ y x,
    (∀ w ∈ lift '' (block : Set (Fin n)), value (x, y) w ≤ value (x, y) (lift i)) →
    ∃ p, (advanceBoundary y (rows.getD i.val (emptyBoundaryCursor _)).remaining).out.head? = some p ∧
      BoundarySlice lift (lift '' (block : Set (Fin n))) i p y
  labels : ∀ i ∈ block, ∀ p,
    (p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining ∨
      (rows.getD i.val (emptyBoundaryCursor _)).previous = some p) →
    ∀ j ∈ pieceLabels (some p), UpperHullEdge (lift '' (block : Set (Fin n))) (lift i) (lift j)

theorem advancedLabel_original {n : Nat} (y : ℝ) (row : BoundaryCursorData (Fin n))
    (j : Fin n) :
    let next := (advanceBoundaryWithPrevious y row.remaining row.previous).out
    (j ∈ pieceLabels next.previous ∨ j ∈ pieceLabels next.remaining.head?) →
    ∃ p, (p ∈ row.remaining ∨ row.previous = some p) ∧ j ∈ pieceLabels (some p) := by
  let next := (advanceBoundaryWithPrevious y row.remaining row.previous).out
  obtain ⟨earlier, hSplit, hPrev, _⟩ := advanceBoundaryWithPrevious_partition y row.remaining row.previous
  change row.remaining = earlier ++ next.remaining at hSplit
  change next.previous = earlier.getLast?.or row.previous at hPrev
  change (j ∈ pieceLabels next.previous ∨ j ∈ pieceLabels next.remaining.head?) → _
  intro h
  rcases h with h | h
  · rw [hPrev] at h
    cases he : earlier.getLast? with
    | none =>
      rw [he] at h
      cases hp : row.previous with
      | none => simp [hp, pieceLabels] at h
      | some p => exact ⟨p, Or.inr rfl, by simpa [hp] using h⟩
    | some p =>
      refine ⟨p, Or.inl ?_, by simpa [he] using h⟩
      rw [hSplit]
      exact List.mem_append_left _ (List.mem_of_getLast? he)
  · cases he : next.remaining.head? with
    | none => simp [he, pieceLabels] at h
    | some p =>
      refine ⟨p, Or.inl ?_, by simpa [he] using h⟩
      rw [hSplit]
      exact List.mem_append_right _ (List.mem_of_head? he)

theorem boundaryContactRow_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (block : Finset (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (hDirectory : UpperBoundaryDirectory lift block rows) (q : Point) (start : Fin n)
    (hMax : ∀ v ∈ block, value q (lift v) ≤ value q (lift start))
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (eligible : Fin n → Bool)
    (hEligible : ∀ v, eligible v = true ↔ v ∈ block ∧ value q (lift v) = value q (lift start))
    (i : Fin n) (hi : eligible i = true) (j : Fin n) :
    j ∈ boundaryContactRow rows q.2 eligible i ↔
      eligible j = true ∧ j ≠ i ∧ UpperHullEdge (lift '' (block : Set (Fin n))) (lift i) (lift j) := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  let next := (advanceBoundaryWithPrevious q.2 row.remaining row.previous).out
  change j ∈ (collectBoundaryLabels next eligible i).out ↔ _
  obtain ⟨hI, hAtI⟩ := (hEligible i).mp hi
  constructor
  · intro hj
    obtain ⟨hLabel, hJ, hNe⟩ := (collectBoundaryLabels_membership next eligible i j).mp hj
    obtain ⟨p, hp, hIn⟩ := advancedLabel_original q.2 row j hLabel
    exact ⟨hJ, hNe, hDirectory.labels i hI p hp j hIn⟩
  · rintro ⟨hJ, hNe, hEdge⟩
    obtain ⟨hJIn, hAtJ⟩ := (hEligible j).mp hJ
    let S := lift '' (block : Set (Fin n))
    have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun z : Lift => z.1.1) he)
    let adjacent : AdjacentBoundarySlices lift S i next q.2 := adjacentBoundarySlices_of_directory lift S i
      q.2 row.remaining row.previous (hDirectory.order i hI) (hDirectory.cover i hI)
    have hSupport (w : Lift) (hw : w ∈ S) : value q w ≤ value q (lift i) := by
      obtain ⟨k, hk, rfl⟩ := hw
      exact (hMax k hk).trans_eq hAtI.symm
    have hGeneric (w : Lift) (hw : w ∈ S) (hwi : w ≠ lift i) (hwj : w ≠ lift j) :
        orient (lift i).1 (lift j).1 w.1 ≠ 0 := by
      obtain ⟨k, hk, rfl⟩ := hw
      exact hTurn i j k hNe.symm (fun he => hwi (congrArg lift he.symm))
        (fun he => hwj (congrArg lift he.symm))
    exact collectBoundaryLabels_complete lift hLift S ((Finset.finite_toSet _).image _) i j q next eligible adjacent
      ⟨j, hJIn, rfl⟩ hNe hJ (fun h => hNe (hX.injective h.symm)) hSupport (hAtJ.trans hAtI.symm) hGeneric hEdge

def prepareBoundaryFaceCertificate {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (block : Finset (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (hDirectory : UpperBoundaryDirectory lift block rows) (q : Point) (start : Fin n) (hStart : start ∈ block)
    (hMax : ∀ v ∈ block, value q (lift v) ≤ value q (lift start))
    (hExtreme : lift '' (block : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (block : Set (Fin n)))).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (eligible : Fin n → Bool)
    (hEligible : ∀ v, eligible v = true ↔ v ∈ block ∧ value q (lift v) = value q (lift start))
    (current : Array (BoundaryCursorData (Fin n)))
    (hCurrent : ∀ i, boundaryContactRow current q.2 eligible i = boundaryContactRow rows q.2 eligible i) :
    TiedFaceCertificate eligible (boundaryContactRow current q.2 eligible) start := by
  apply upperFaceCertificate lift hX block q start hStart hMax hExtreme hTurn eligible _ hEligible
  · intro i hi j
    rw [hCurrent]
    exact boundaryContactRow_exact lift hX block rows hDirectory q start hMax hTurn eligible hEligible i hi j
  · intro i _
    exact collectBoundaryLabels_nodup _ _ _

end ConvexLean.AreaEnvelope
