import ConvexLean.AreaIndexedBoundaryReads
import ConvexLean.AreaBridgeForwardStep

/-! Exact closed child slices make every numerical bridge stop advance
through a valid interval of the union envelope. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

structure ClosedUpperBoundaryDirectory {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) : Prop extends UpperBoundaryDirectory lift block rows where
  closed : ∀ i ∈ block, ∀ start p, (boundaryCursorAt rows start i).remaining.head? = some p →
    ∀ y, start ≤ y → WithinEnd p.endsAt y → BoundarySlice lift (lift '' (block : Set (Fin n))) i p y

private theorem boundaryCursorAt_remaining {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (y : ℝ) (i : Fin n) :
    (boundaryCursorAt rows y i).remaining = (advanceBoundary y (rows.getD i.val (emptyBoundaryCursor _)).remaining).out :=
  (advanceBoundaryWithPrevious_remaining _ _ _).1

theorem advanceIndexedBridge_fromClosed {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (original rows : Array (BoundaryCursorData (Fin n)))
    (hSize : rows.size = n) (start : ℝ)
    (hTracks : ∀ i, boundaryCursorAt rows start i = boundaryCursorAt original start i)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (hLeft : ClosedUpperBoundaryDirectory lift L original) (hRight : ClosedUpperBoundaryDirectory lift R original)
    (left right : Fin n) (hL : left ∈ L) (hR : right ∈ R)
    (hNear : ∃ δ > 0, ∀ y ∈ Set.Ico start (start + δ),
      ∀ i ∈ L ∪ R, value ((bridgeLine (lift left) (lift right)).eval y, y) (lift i) ≤
        value ((bridgeLine (lift left) (lift right)).eval y, y) (lift left)) :
    let result := (advanceIndexedBridge rows start (bridgeLine (lift left) (lift right)) left right).out
    result.pieces.isSome = true ∧ (∀ y, result.top = some y → start < y) ∧
      ∀ y, start ≤ y → WithinEnd result.top y → ∀ i ∈ L ∪ R,
        value ((bridgeLine (lift left) (lift right)).eval y, y) (lift i) ≤
          value ((bridgeLine (lift left) (lift right)).eval y, y) (lift left) := by
  let line := bridgeLine (lift left) (lift right)
  have hDistinct := (hSep left hL right hR).ne
  have hTie := bridgeLine_tie (lift left) (lift right) (hX (hSep left hL right hR)).ne start
  have hAtStart : ∀ i ∈ L ∪ R, value (line.eval start, start) (lift i) ≤ value (line.eval start, start) (lift left) := by
    obtain ⟨δ, hδ, hAt⟩ := hNear
    exact hAt start ⟨le_rfl, by linarith only [hδ]⟩
  obtain ⟨a, ha, _⟩ := hLeft.cover left hL start (line.eval start) (by
    rintro _ ⟨i, hi, rfl⟩
    exact hAtStart i (Finset.mem_union_left _ hi))
  obtain ⟨b, hb, _⟩ := hRight.cover right hR start (line.eval start) (by
    rintro _ ⟨i, hi, rfl⟩
    exact (hAtStart i (Finset.mem_union_right _ hi)).trans_eq hTie)
  have haInitial := (advanceBoundary_spec start (original.getD left.val (emptyBoundaryCursor _)).remaining).2.1 a ha
  have hbInitial := (advanceBoundary_spec start (original.getD right.val (emptyBoundaryCursor _)).remaining).2.1 b hb
  have haOld : (boundaryCursorAt original start left).remaining.head? = some a := by rwa [boundaryCursorAt_remaining]
  have hbOld : (boundaryCursorAt original start right).remaining.head? = some b := by rwa [boundaryCursorAt_remaining]
  have haRead : (boundaryCursorAt rows start left).remaining.head? = some a := by rwa [hTracks]
  have hbRead : (boundaryCursorAt rows start right).remaining.head? = some b := by rwa [hTracks]
  have hPieces := advanceIndexedBridge_reads rows hSize start line left right hDistinct a b haRead hbRead
  obtain ⟨hProgress, hSupport⟩ := indexedBridgeStop_forward lift hX rows start L R hSep left right hL hR a b
    haInitial hbInitial hPieces (hLeft.closed left hL start a haOld) (hRight.closed right hR start b hbOld) hNear
  exact ⟨by rw [hPieces]; rfl, hProgress, hSupport⟩

end ConvexLean.AreaEnvelope
