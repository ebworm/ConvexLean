import ConvexLean.AreaUpperDirectionalRuns
import ConvexLean.AreaUpperPhysicalCoalescing

/-! A sampled closed row satisfies the directional run and canonical
label hypotheses of the global exposed-edge mass theorem. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem sampledClosedRow_directional {n : Nat} (lift : Fin n → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (block : Finset (Fin n)) (rows : Array (BoundaryCursorData (Fin n))) (hClosed : ClosedUpperBoundaryDirectory lift block rows)
    (i : Fin n) (hi : i ∈ block) (good : ℝ → Prop)
    (hGood : ∀ y, good y → ∃ x, StrictSupport (lift '' (block : Set (Fin n))) (lift i) (x, y))
    (hTurn : ∀ v, v ≠ i → lift v ∈ lift '' (block : Set (Fin n)) → ∀ w ∈ lift '' (block : Set (Fin n)),
      w ≠ lift i → w ≠ lift v → orient (lift i).1 (lift v).1 w.1 ≠ 0) :
    let pieces := (rows.getD i.val (emptyBoundaryCursor _)).remaining
    (∀ before p after, pieces = before ++ p :: after → ∀ q ∈ before, ∃ cap, q.endsAt = some cap) →
    UpperReversedSamples good pieces.reverse →
    (∀ p ∈ pieces, boundaryPieceCanonical lift i p) ∧
    directionalLabelRuns (fun p => p.west.map BoundaryLimit.neighbor) pieces ∧
    directionalLabelRuns (fun p => p.east.map BoundaryLimit.neighbor) pieces := by
  let row := rows.getD i.val (emptyBoundaryCursor _)
  let pieces := row.remaining
  dsimp only
  intro hCaps hSamples
  have hOrder : pieces.Pairwise BoundaryPiece.endsBefore := hClosed.order i hi
  have hSlice (before after : List (BoundaryPiece (Fin n))) (p : BoundaryPiece (Fin n)) (he : pieces = before ++ p :: after)
      (y : ℝ) (hLo : StrictlyAfterCap (before.getLast?.bind BoundaryPiece.endsAt) y) (hHi : StrictlyBeforeCap p.endsAt y) :
      BoundarySlice lift (lift '' (block : Set (Fin n))) i p y := by
    have hPrefix : before.Pairwise BoundaryPiece.endsBefore := (List.pairwise_append.mp (he ▸ hOrder)).1
    have hRead := advanceBoundary_select_interval before after p y hPrefix (hCaps before p after he) hLo hHi
    have hRemain : (boundaryCursorAt rows y i).remaining = (advanceBoundary y pieces).out :=
      (advanceBoundaryWithPrevious_remaining y row.remaining row.previous).1
    have hHead : (boundaryCursorAt rows y i).remaining.head? = some p := by rwa [hRemain, he]
    exact hClosed.closed i hi y p hHead y le_rfl (boundaryCursorAt_head_end rows i y p hHead)
  have hChoose (before : List (BoundaryPiece (Fin n))) (p : BoundaryPiece (Fin n)) (after : List (BoundaryPiece (Fin n)))
      (he : pieces = before ++ p :: after) : ∃ y x, StrictlyAfterCap (before.getLast?.bind BoundaryPiece.endsAt) y ∧
        StrictlyBeforeCap p.endsAt y ∧ StrictSupport (lift '' (block : Set (Fin n))) (lift i) (x, y) ∧
        BoundarySlice lift (lift '' (block : Set (Fin n))) i p y := by
    obtain ⟨y, hy, hLo, hHi⟩ := upperReversedSamples_at_forward good before after p (he ▸ hSamples)
    obtain ⟨x, hx⟩ := hGood y hy
    exact ⟨y, x, hLo, hHi, hx, hSlice before after p he y hLo hHi⟩
  refine ⟨?_, sampledBoundary_directionalRuns lift hX _ i pieces hOrder hCaps hChoose hTurn⟩
  intro p hp
  obtain ⟨before, after, he⟩ := List.append_of_mem hp
  obtain ⟨y, _, hLo, hHi, _, hFirst⟩ := hChoose before p after he
  have hNext : ∃ z > y, StrictlyBeforeCap p.endsAt z := by
    cases hCap : p.endsAt with
    | none => exact ⟨y + 1, by linarith, fun a ha => by cases ha⟩
    | some cap =>
      have hLt := hHi cap hCap
      refine ⟨(y + cap) / 2, by linarith only [hLt], fun a ha => ?_⟩
      cases Option.some.inj ha
      linarith only [hLt]
  obtain ⟨z, hZ, hLast⟩ := hNext
  exact boundarySlice_canonical lift hX _ i p y z hZ.ne hFirst
    (hSlice before after p he z (fun a ha => (hLo a ha).trans hZ) hLast)

end ConvexLean.AreaEnvelope
