import ConvexLean.AreaBoundaryFaceLabel
import ConvexLean.AreaUpperHullOutput

/-! A strict optimum lies strictly between the active horizontal boundary labels. -/
namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

def BoundaryPiece.strictAllows {V : Type*} (piece : BoundaryPiece V) (y x : ℝ) : Prop :=
  WithinEnd piece.endsAt y ∧
    (∀ bound, piece.west = some bound → bound.line.eval y < x) ∧
    (∀ bound, piece.east = some bound → x < bound.line.eval y)

theorem BoundarySlice.strictAllows_of_support {V : Type*} (lift : V → Lift) {sites : Set Lift} {owner : V}
    (hLift : Function.Injective lift) {piece : BoundaryPiece V} {x y : ℝ}
    (slice : BoundarySlice lift sites owner piece y) (hStrict : StrictSupport sites (lift owner) (x, y)) :
    piece.strictAllows y x := by
  have hWeak (w : Lift) (hw : w ∈ sites) : value (x, y) w ≤ value (x, y) (lift owner) := by
    by_cases he : w = lift owner
    · rw [he]
    · exact (hStrict w hw he).le
  obtain ⟨hEnd, hWest, hEast⟩ := (slice.exactAt x).mpr hWeak
  refine ⟨hEnd, ?_, ?_⟩
  · intro bound hb
    have hLe : bound.line.eval y ≤ x := by simpa [BoundaryPiece.westAllows, hb] using hWest
    obtain ⟨hne, hSite, hTie⟩ := slice.westLabel bound hb
    exact lt_of_le_of_ne hLe fun he => (hStrict _ hSite (fun he' => hne (hLift he'))).ne (he ▸ hTie)
  · intro bound hb
    have hLe : x ≤ bound.line.eval y := by simpa [BoundaryPiece.eastAllows, hb] using hEast
    obtain ⟨hne, hSite, hTie⟩ := slice.eastLabel bound hb
    exact lt_of_le_of_ne hLe fun he => (hStrict _ hSite (fun he' => hne (hLift he'))).ne (he.symm ▸ hTie)

theorem BoundarySlice.strictSupport_of_allows {V : Type*} (lift : V → Lift) {sites : Set Lift} {owner : V}
    (hSlope : Set.InjOn (fun z : Lift => z.1.1) sites) (hOwner : lift owner ∈ sites)
    {piece : BoundaryPiece V} {x y : ℝ} (slice : BoundarySlice lift sites owner piece y)
    (hStrict : piece.strictAllows y x) : StrictSupport sites (lift owner) (x, y) := by
  let westGap := (piece.west.map fun bound => x - bound.line.eval y).getD 1
  let eastGap := (piece.east.map fun bound => bound.line.eval y - x).getD 1
  have hWest : 0 < westGap := by
    cases h : piece.west with
    | none => simp [westGap, h]
    | some b => simpa [westGap, h] using sub_pos.mpr (hStrict.2.1 b h)
  have hEast : 0 < eastGap := by
    cases h : piece.east with
    | none => simp [eastGap, h]
    | some b => simpa [eastGap, h] using sub_pos.mpr (hStrict.2.2 b h)
  let δ := min westGap eastGap
  have hδ : 0 < δ := lt_min hWest hEast
  have hLocal (u : ℝ) (hLo : x - δ ≤ u) (hHi : u ≤ x + δ) : piece.allows y u := by
    refine ⟨hStrict.1, ?_, ?_⟩
    · cases h : piece.west with
      | none => simp [BoundaryPiece.westAllows, h]
      | some b =>
        have hδw : δ ≤ x - b.line.eval y := (min_le_left westGap eastGap).trans_eq (by simp [westGap, h])
        simp only [BoundaryPiece.westAllows, h]
        linarith only [hLo, hδw]
    · cases h : piece.east with
      | none => simp [BoundaryPiece.eastAllows, h]
      | some b =>
        have hδe : δ ≤ b.line.eval y - x := (min_le_right westGap eastGap).trans_eq (by simp [eastGap, h])
        simp only [BoundaryPiece.eastAllows, h]
        linarith only [hHi, hδe]
  intro w hw hNe
  have hAt : value (x, y) w ≤ value (x, y) (lift owner) :=
    ((slice.exactAt x).mp (hLocal x (by linarith only [hδ]) (by linarith only [hδ]))) w hw
  have hLeft : value (x - δ, y) w ≤ value (x - δ, y) (lift owner) :=
    ((slice.exactAt _).mp (hLocal _ le_rfl (by linarith only [hδ]))) w hw
  have hRight : value (x + δ, y) w ≤ value (x + δ, y) (lift owner) :=
    ((slice.exactAt _).mp (hLocal _ (by linarith only [hδ]) le_rfl)) w hw
  refine lt_of_le_of_ne hAt ?_
  intro he
  have hFactor : w.1.1 ≠ (lift owner).1.1 := fun h => hNe (hSlope hw hOwner h)
  have hLeftSign : 0 ≤ δ * (w.1.1 - (lift owner).1.1) := by
    unfold value at he hLeft
    dsimp only at he hLeft
    nlinarith only [he, hLeft]
  have hRightSign : δ * (w.1.1 - (lift owner).1.1) ≤ 0 := by
    unfold value at he hRight
    dsimp only at he hRight
    nlinarith only [he, hRight]
  exact hFactor (sub_eq_zero.mp ((mul_eq_zero.mp (hRightSign.antisymm hLeftSign)).resolve_left hδ.ne'))

end ConvexLean.AreaEnvelope
