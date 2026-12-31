import ConvexLean.AreaBoundaryPredecessor
import ConvexLean.AreaBridgeStrictNear

/-! The two adjacent pieces of a certified boundary row contain every
upper edge of the current tied face. Candidate labels need no scan of a
vertex's full incidence row. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

structure AdjacentBoundarySlices {n : Nat} (lift : Fin n → Lift) (S : Set Lift) (owner : Fin n)
    (cursor : BoundaryCursorData (Fin n)) (center : ℝ) where
  radius : ℝ
  radiusPos : 0 < radius
  covers : ∀ y, y ≠ center → |y - center| < radius → ∀ x,
    (∀ w ∈ S, value (x, y) w ≤ value (x, y) (lift owner)) →
    ∃ piece, (cursor.previous = some piece ∨ cursor.remaining.head? = some piece) ∧
      BoundarySlice lift S owner piece y

theorem collectBoundaryLabels_complete {n : Nat} (lift : Fin n → Lift) (hLift : Function.Injective lift)
    (S : Set Lift) (hFinite : S.Finite) (owner v : Fin n) (q : Point)
    (cursor : BoundaryCursorData (Fin n)) (eligible : Fin n → Bool)
    (hSlices : AdjacentBoundarySlices lift S owner cursor q.2)
    (hv : lift v ∈ S) (hNe : v ≠ owner) (hEligible : eligible v = true)
    (hX : (lift owner).1.1 ≠ (lift v).1.1)
    (hOpt : ∀ w ∈ S, value q w ≤ value q (lift owner)) (hTie : value q (lift v) = value q (lift owner))
    (hTurn : ∀ w ∈ S, w ≠ lift owner → w ≠ lift v → orient (lift owner).1 (lift v).1 w.1 ≠ 0)
    (hEdge : UpperHullEdge S (lift owner) (lift v)) : v ∈ (collectBoundaryLabels cursor eligible owner).out := by
  let u := lift owner
  let z := lift v
  let line := bridgeLine u z
  have hx := bridgeLine_unique u z hX hTie.symm
  have hAt : (line.eval q.2, q.2) = q := Prod.ext hx.symm rfl
  have hActive : BridgeActive S u z q.2 := by
    intro w hw
    change value (line.eval q.2, q.2) w ≤ value (line.eval q.2, q.2) u
    rw [hAt]
    exact hOpt w hw
  obtain ⟨δ, hδ, hSide⟩ := bridgeStrict_oneSide hFinite hv hX q.2 hActive hTurn hEdge
  let dist := min δ hSlices.radius / 2
  have hDist : 0 < dist := half_pos (lt_min hδ hSlices.radiusPos)
  have hNear : dist < min δ hSlices.radius := half_lt_self (lt_min hδ hSlices.radiusPos)
  have hShortD := hNear.trans_le (min_le_left δ hSlices.radius)
  have hShortR := hNear.trans_le (min_le_right δ hSlices.radius)
  have hSelect : ∃ y, y ≠ q.2 ∧ |y - q.2| < hSlices.radius ∧ BridgeStrictAt S u z y := by
    rcases hSide with hBelow | hAbove
    · refine ⟨q.2 - dist, by linarith, ?_, hBelow _ ⟨by linarith, by linarith⟩⟩
      rw [show q.2 - dist - q.2 = -dist by ring, abs_neg, abs_of_pos hDist]
      exact hShortR
    · refine ⟨q.2 + dist, by linarith, ?_, hAbove _ ⟨by linarith, by linarith⟩⟩
      rw [add_sub_cancel_left]
      simpa [abs_of_pos hDist] using hShortR
  obtain ⟨y, hY, hClose, hStrict⟩ := hSelect
  have hSupport : ∀ w ∈ S, value (line.eval y, y) w ≤ value (line.eval y, y) u :=
    fun w hw => (hStrict w hw).1
  obtain ⟨piece, hp, hSlice⟩ := hSlices.covers y hY hClose (line.eval y) hSupport
  have hNeighbor := sliceContacts_strictTie lift hLift S owner v piece (line.eval y) y hSlice hv hX hStrict
  have hPiece := sliceContacts_mem_pieceLabels piece (line.eval y) y v hNeighbor
  refine (collectBoundaryLabels_membership cursor eligible owner v).mpr ⟨?_, hEligible, hNe⟩
  exact hp.elim (fun h => Or.inl (h.symm ▸ hPiece)) (fun h => Or.inr (h.symm ▸ hPiece))

end ConvexLean.AreaEnvelope
