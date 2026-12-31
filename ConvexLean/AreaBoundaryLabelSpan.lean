import ConvexLean.AreaBoundaryFaceLabel
import ConvexLean.AreaBridgeActiveSet

/-! A true boundary label along any positive ordinate interval is an
upper exposed edge. The proof permits more than two ties at its caps. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private theorem boundaryWest_value_allowed {V : Type*} (piece : BoundaryPiece V) (bound : BoundaryLimit V)
    (hBound : piece.west = some bound) {x y : ℝ} (h : piece.allows y x) : piece.allows y (bound.line.eval y) := by
  refine ⟨h.1, by simp [BoundaryPiece.westAllows, hBound], ?_⟩
  cases he : piece.east with
  | none => simp [BoundaryPiece.eastAllows, he]
  | some other =>
    have hLo : bound.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, hBound] using h.2.1
    have hHi : x ≤ other.line.eval y := by simpa [BoundaryPiece.eastAllows, he] using h.2.2
    simpa only [BoundaryPiece.eastAllows, he] using hLo.trans hHi

private theorem boundaryEast_value_allowed {V : Type*} (piece : BoundaryPiece V) (bound : BoundaryLimit V)
    (hBound : piece.east = some bound) {x y : ℝ} (h : piece.allows y x) : piece.allows y (bound.line.eval y) := by
  refine ⟨h.1, ?_, by simp [BoundaryPiece.eastAllows, hBound]⟩
  cases hw : piece.west with
  | none => simp [BoundaryPiece.westAllows, hw]
  | some other =>
    have hLo : other.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, hw] using h.2.1
    have hHi : x ≤ bound.line.eval y := by simpa [BoundaryPiece.eastAllows, hBound] using h.2.2
    simpa only [BoundaryPiece.westAllows, hw] using hLo.trans hHi

theorem BoundarySlice.label_active_at {V : Type*} (lift : V → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (sites : Set Lift) (owner : V) (p : BoundaryPiece V) (bound : BoundaryLimit V)
    (hBound : p.west = some bound ∨ p.east = some bound) (y x : ℝ)
    (slice : BoundarySlice lift sites owner p y) (hInside : p.allows y x) : BridgeActive sites (lift owner) (lift bound.neighbor) y := by
  obtain ⟨hNe, _, hTie⟩ := hBound.elim (slice.westLabel bound) (slice.eastLabel bound)
  have hDifferent : (lift owner).1.1 ≠ (lift bound.neighbor).1.1 := fun h => hNe (hX h.symm)
  have hAt := hBound.elim (fun hb => boundaryWest_value_allowed p bound hb hInside) (fun hb => boundaryEast_value_allowed p bound hb hInside)
  have hLine := bridgeLine_unique (lift owner) (lift bound.neighbor) hDifferent hTie.symm
  intro w hw
  rw [← hLine]
  exact (slice.exactAt _).mp hAt w hw

theorem boundaryLabel_upperEdge {V : Type*} (lift : V → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (sites : Set Lift) (owner : V) (p : BoundaryPiece V) (bound : BoundaryLimit V)
    (hBound : p.west = some bound ∨ p.east = some bound) (lo hi : ℝ) (hOrd : lo < hi)
    (hLo : BoundarySlice lift sites owner p lo) (hHi : BoundarySlice lift sites owner p hi)
    (hLoInside : ∃ x, p.allows lo x) (hHiInside : ∃ x, p.allows hi x)
    (hTurn : ∀ w ∈ sites, w ≠ lift owner → w ≠ lift bound.neighbor → orient (lift owner).1 (lift bound.neighbor).1 w.1 ≠ 0) :
    UpperHullEdge sites (lift owner) (lift bound.neighbor) := by
  have hSide (y : ℝ) (hs : BoundarySlice lift sites owner p y) (hExists : ∃ x, p.allows y x) :
      (lift owner).1.1 ≠ (lift bound.neighbor).1.1 ∧ BridgeActive sites (lift owner) (lift bound.neighbor) y := by
    obtain ⟨x, hx⟩ := hExists
    obtain ⟨hNe, _, _⟩ := hBound.elim (hs.westLabel bound) (hs.eastLabel bound)
    have hDifferent : (lift owner).1.1 ≠ (lift bound.neighbor).1.1 := fun h => hNe (hX h.symm)
    exact ⟨hDifferent, hs.label_active_at lift hX sites owner p bound hBound y x hx⟩
  have hMid : (lo + hi) / 2 ∈ Set.Ioo lo hi := ⟨by linarith only [hOrd], by linarith only [hOrd]⟩
  exact ⟨((bridgeLine (lift owner) (lift bound.neighbor)).eval ((lo + hi) / 2), (lo + hi) / 2),
    bridgeActive_strict_at_interior (hSide lo hLo hLoInside).1 (hSide lo hLo hLoInside).2
      (hSide hi hHi hHiInside).2 hMid hTurn⟩

end ConvexLean.AreaEnvelope
