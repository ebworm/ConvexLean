import ConvexLean.AreaBridgeCursorStep

/-! At a strictly two-site tie, the neighbor is the active west or east
label of the optimizer's horizontal slice. Reading both labels takes
constant work. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure BoundarySlice {V : Type*} (lift : V → Lift) (sites : Set Lift) (owner : V)
    (piece : BoundaryPiece V) (y : ℝ) : Prop where
  exactAt : ∀ x, piece.allows y x ↔ ∀ w ∈ sites, value (x, y) w ≤ value (x, y) (lift owner)
  westLabel : ∀ bound, piece.west = some bound →
    bound.neighbor ≠ owner ∧ lift bound.neighbor ∈ sites ∧
      value (bound.line.eval y, y) (lift bound.neighbor) = value (bound.line.eval y, y) (lift owner)
  eastLabel : ∀ bound, piece.east = some bound →
    bound.neighbor ≠ owner ∧ lift bound.neighbor ∈ sites ∧
      value (bound.line.eval y, y) (lift bound.neighbor) = value (bound.line.eval y, y) (lift owner)

private theorem eastBoundary_of_tie {V : Type*} (lift : V → Lift) (sites : Set Lift) (owner v : V)
    (piece : BoundaryPiece V) (x y : ℝ) (slice : BoundarySlice lift sites owner piece y)
    (hv : lift v ∈ sites) (hx : (lift owner).1.1 < (lift v).1.1)
    (hTie : value (x, y) (lift v) = value (x, y) (lift owner))
    (hOpt : ∀ w ∈ sites, value (x, y) w ≤ value (x, y) (lift owner)) :
    ∃ bound, piece.east = some bound ∧ bound.line.eval y = x := by
  have hCurrent := (slice.exactAt x).mpr hOpt
  have hNoEast (x' : ℝ) (hNext : x < x') (hBound : piece.eastAllows y x') : False := by
    have hWest : piece.westAllows y x' := by
      cases hw : piece.west with
      | none => simp [BoundaryPiece.westAllows, hw]
      | some bound =>
        have he : bound.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, hw] using hCurrent.2.1
        simpa [BoundaryPiece.westAllows, hw] using he.trans hNext.le
    have hCap := ((slice.exactAt x').mp ⟨hCurrent.1, hWest, hBound⟩) _ hv
    have hStrict := mul_pos (sub_pos.mpr hNext) (sub_pos.mpr hx)
    simp only [value] at hTie hCap
    nlinarith only [hTie, hCap, hStrict]
  cases he : piece.east with
  | none => exact (hNoEast (x + 1) (by linarith) (by simp [BoundaryPiece.eastAllows, he])).elim
  | some bound =>
    have hCap : x ≤ bound.line.eval y := by simpa [BoundaryPiece.eastAllows, he] using hCurrent.2.2
    refine ⟨bound, rfl, ?_⟩
    by_contra hNe
    have hLt := lt_of_le_of_ne hCap (Ne.symm hNe)
    exact hNoEast ((x + bound.line.eval y) / 2) (by linarith)
      (by simp only [BoundaryPiece.eastAllows, he]; linarith)

private theorem westBoundary_of_tie {V : Type*} (lift : V → Lift) (sites : Set Lift) (owner v : V)
    (piece : BoundaryPiece V) (x y : ℝ) (slice : BoundarySlice lift sites owner piece y)
    (hv : lift v ∈ sites) (hx : (lift v).1.1 < (lift owner).1.1)
    (hTie : value (x, y) (lift v) = value (x, y) (lift owner))
    (hOpt : ∀ w ∈ sites, value (x, y) w ≤ value (x, y) (lift owner)) :
    ∃ bound, piece.west = some bound ∧ bound.line.eval y = x := by
  have hCurrent := (slice.exactAt x).mpr hOpt
  have hNoWest (x' : ℝ) (hNext : x' < x) (hBound : piece.westAllows y x') : False := by
    have hEast : piece.eastAllows y x' := by
      cases he : piece.east with
      | none => simp [BoundaryPiece.eastAllows, he]
      | some bound =>
        have he' : x ≤ bound.line.eval y := by simpa [BoundaryPiece.eastAllows, he] using hCurrent.2.2
        simpa [BoundaryPiece.eastAllows, he] using hNext.le.trans he'
    have hCap := ((slice.exactAt x').mp ⟨hCurrent.1, hBound, hEast⟩) _ hv
    have hStrict := mul_pos (sub_pos.mpr hNext) (sub_pos.mpr hx)
    simp only [value] at hTie hCap
    nlinarith only [hTie, hCap, hStrict]
  cases he : piece.west with
  | none => exact (hNoWest (x - 1) (by linarith) (by simp [BoundaryPiece.westAllows, he])).elim
  | some bound =>
    have hCap : bound.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, he] using hCurrent.2.1
    refine ⟨bound, rfl, ?_⟩
    by_contra hNe
    have hLt := lt_of_le_of_ne hCap hNe
    exact hNoWest ((x + bound.line.eval y) / 2) (by linarith)
      (by simp only [BoundaryPiece.westAllows, he]; linarith)

private def contactAt {V : Type*} (x y : ℝ) : Option (BoundaryLimit V) → List V
  | none => []
  | some bound => if bound.line.eval y = x then [bound.neighbor] else []

def sliceContacts {V : Type*} (piece : BoundaryPiece V) (x y : ℝ) : Counted (List V) :=
  ⟨contactAt x y piece.west ++ contactAt x y piece.east, 32⟩

private theorem mem_contactAt {V : Type*} (x y : ℝ) (limit : Option (BoundaryLimit V)) (v : V) :
    v ∈ contactAt x y limit ↔ ∃ bound, limit = some bound ∧ bound.line.eval y = x ∧ bound.neighbor = v := by
  cases limit with
  | none => simp [contactAt]
  | some bound =>
    by_cases h : bound.line.eval y = x
    · simp [contactAt, h, eq_comm]
    · simp [contactAt, h, Ne.symm h, eq_comm]

theorem sliceContacts_strictTie {V : Type*} (lift : V → Lift) (hLift : Function.Injective lift)
    (sites : Set Lift) (owner v : V) (piece : BoundaryPiece V) (x y : ℝ)
    (slice : BoundarySlice lift sites owner piece y) (hv : lift v ∈ sites)
    (hX : (lift owner).1.1 ≠ (lift v).1.1)
    (hExpose : ∀ w ∈ sites, value (x, y) w ≤ value (x, y) (lift owner) ∧
      (value (x, y) w = value (x, y) (lift owner) ↔ w = lift owner ∨ w = lift v)) :
    v ∈ (sliceContacts piece x y).out := by
  have hTie := (hExpose (lift v) hv).2.mpr (Or.inr rfl)
  have hOpt (w : Lift) (hw : w ∈ sites) := (hExpose w hw).1
  have hLabel (bound : BoundaryLimit V) (hOn : bound.line.eval y = x)
      (hBound : bound.neighbor ≠ owner ∧ lift bound.neighbor ∈ sites ∧
        value (bound.line.eval y, y) (lift bound.neighbor) = value (bound.line.eval y, y) (lift owner)) :
      bound.neighbor = v := by
    obtain ⟨hNe, hSite, hEq⟩ := hBound
    rw [hOn] at hEq
    exact hLift (((hExpose _ hSite).2.mp hEq).resolve_left (fun h => hNe (hLift h)))
  change v ∈ contactAt x y piece.west ++ contactAt x y piece.east
  rcases lt_or_gt_of_ne hX with hR | hL
  · obtain ⟨bound, hBound, hX⟩ := eastBoundary_of_tie lift sites owner v piece x y slice hv hR hTie hOpt
    exact List.mem_append_right _ ((mem_contactAt x y piece.east v).mpr ⟨bound, hBound, hX, hLabel bound hX (slice.eastLabel bound hBound)⟩)
  · obtain ⟨bound, hBound, hX⟩ := westBoundary_of_tie lift sites owner v piece x y slice hv hL hTie hOpt
    exact List.mem_append_left _ ((mem_contactAt x y piece.west v).mpr ⟨bound, hBound, hX, hLabel bound hX (slice.westLabel bound hBound)⟩)

end ConvexLean.AreaEnvelope
