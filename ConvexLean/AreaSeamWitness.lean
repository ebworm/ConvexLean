import ConvexLean.AreaMergedWitnesses
import ConvexLean.AreaBoundaryFaceLabel

/-! On a positive seam interval, its two contacts have strict witnesses
on the respective sides. The numerical witness uses only the outward
bound of the current child slice. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def seamWitnessLeft {V : Type*} (piece : BoundaryPiece V) (q : Point) : Counted Point :=
  ⟨((match piece.west with
    | none => q.1 - 1
    | some bound => (bound.line.eval q.2 + q.1) / 2), q.2), 20⟩

def seamWitnessRight {V : Type*} (piece : BoundaryPiece V) (q : Point) : Counted Point :=
  ⟨((match piece.east with
    | none => q.1 + 1
    | some bound => (q.1 + bound.line.eval q.2) / 2), q.2), 20⟩

private theorem slice_between_strict {V : Type*} (lift : V → Lift) (sites : Set Lift) (owner : V)
    (piece : BoundaryPiece V) (y a b x : ℝ) (slice : BoundarySlice lift sites owner piece y)
    (hA : piece.allows y a) (hB : piece.allows y b) (hLo : a < x) (hHi : x < b)
    (w : Lift) (hw : w ∈ sites) (hDistinct : w.1.1 ≠ (lift owner).1.1) :
    value (x, y) w < value (x, y) (lift owner) := by
  rcases lt_or_gt_of_ne hDistinct with hSlope | hSlope
  · have hAt := (slice.exactAt a).mp hA w hw
    have hProduct := mul_pos (sub_pos.mpr hLo) (sub_pos.mpr hSlope)
    simp only [value] at hAt ⊢
    nlinarith only [hAt, hProduct]
  · have hAt := (slice.exactAt b).mp hB w hw
    have hProduct := mul_pos (sub_pos.mpr hHi) (sub_pos.mpr hSlope)
    simp only [value] at hAt ⊢
    nlinarith only [hAt, hProduct]

private theorem strictQuery_allows {V : Type*} (lift : V → Lift) (sites : Set Lift) (owner : V)
    (piece : BoundaryPiece V) (q : Point) (slice : BoundarySlice lift sites owner piece q.2)
    (hStrict : ∀ w ∈ sites, w ≠ lift owner → value q w < value q (lift owner)) :
    piece.allows q.2 q.1 := by
  apply (slice.exactAt _).mpr
  intro w hw
  rcases eq_or_ne w (lift owner) with he | he
  · rw [he]
  · exact (hStrict w hw he).le

theorem seamWitnessLeft_child {V : Type*} (lift : V → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (child : Finset V) (owner : V) (piece : BoundaryPiece V) (q : Point)
    (slice : BoundarySlice lift (lift '' (child : Set V)) owner piece q.2)
    (hStrict : ∀ w ∈ child, w ≠ owner → value q (lift w) < value q (lift owner)) :
    (seamWitnessLeft piece q).out.1 < q.1 ∧
      ∀ w ∈ child, w ≠ owner → value (seamWitnessLeft piece q).out (lift w) <
        value (seamWitnessLeft piece q).out (lift owner) := by
  have hLift : Function.Injective lift := fun _ _ he => hX (congrArg (fun z : Lift => z.1.1) he)
  have hAt := strictQuery_allows lift _ owner piece q slice (by
    rintro _ ⟨w, hw, rfl⟩ hNe
    exact hStrict w hw (fun he => hNe (congrArg lift he)))
  let x := (seamWitnessLeft piece q).out.1
  have hSample : ∃ a, piece.allows q.2 a ∧ a < x ∧ x < q.1 := by
    cases hW : piece.west with
    | none =>
      have hx : x = q.1 - 1 := by simp [x, seamWitnessLeft, hW]
      refine ⟨q.1 - 2, ⟨hAt.1, by simp [BoundaryPiece.westAllows, hW], ?_⟩, by rw [hx]; linarith,
        by rw [hx]; linarith⟩
      cases hE : piece.east with
      | none => simp [BoundaryPiece.eastAllows, hE]
      | some bound =>
        have hCap : q.1 ≤ bound.line.eval q.2 := by simpa [BoundaryPiece.eastAllows, hE] using hAt.2.2
        simp only [BoundaryPiece.eastAllows, hE]
        linarith only [hCap]
    | some bound =>
      have hx : x = (bound.line.eval q.2 + q.1) / 2 := by simp [x, seamWitnessLeft, hW]
      have hCap : bound.line.eval q.2 ≤ q.1 := by simpa [BoundaryPiece.westAllows, hW] using hAt.2.1
      obtain ⟨hNe, hMem, hTie⟩ := slice.westLabel bound hW
      have hLt : bound.line.eval q.2 < q.1 := by
        apply hCap.lt_of_ne
        intro he
        rw [he] at hTie
        obtain ⟨w, hw, hEq⟩ := hMem
        have hId : w = bound.neighbor := hLift hEq
        subst w
        exact (hStrict bound.neighbor hw hNe).ne hTie
      refine ⟨bound.line.eval q.2, ⟨hAt.1, by simp [BoundaryPiece.westAllows, hW], ?_⟩,
        by rw [hx]; linarith, by rw [hx]; linarith⟩
      cases hE : piece.east with
      | none => simp [BoundaryPiece.eastAllows, hE]
      | some other =>
        have hOther : q.1 ≤ other.line.eval q.2 := by simpa [BoundaryPiece.eastAllows, hE] using hAt.2.2
        simpa only [BoundaryPiece.eastAllows, hE] using hCap.trans hOther
  obtain ⟨a, ha, hLo, hHi⟩ := hSample
  refine ⟨hHi, fun w hw hNe => ?_⟩
  exact slice_between_strict lift _ owner piece q.2 a q.1 x slice ha hAt hLo hHi _ ⟨w, hw, rfl⟩
    (fun he => hNe (hX he))

theorem seamWitnessRight_child {V : Type*} (lift : V → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (child : Finset V) (owner : V) (piece : BoundaryPiece V) (q : Point)
    (slice : BoundarySlice lift (lift '' (child : Set V)) owner piece q.2)
    (hStrict : ∀ w ∈ child, w ≠ owner → value q (lift w) < value q (lift owner)) :
    q.1 < (seamWitnessRight piece q).out.1 ∧
      ∀ w ∈ child, w ≠ owner → value (seamWitnessRight piece q).out (lift w) <
        value (seamWitnessRight piece q).out (lift owner) := by
  have hLift : Function.Injective lift := fun _ _ he => hX (congrArg (fun z : Lift => z.1.1) he)
  have hAt := strictQuery_allows lift _ owner piece q slice (by
    rintro _ ⟨w, hw, rfl⟩ hNe
    exact hStrict w hw (fun he => hNe (congrArg lift he)))
  let x := (seamWitnessRight piece q).out.1
  have hSample : ∃ b, piece.allows q.2 b ∧ q.1 < x ∧ x < b := by
    cases hE : piece.east with
    | none =>
      have hx : x = q.1 + 1 := by simp [x, seamWitnessRight, hE]
      refine ⟨q.1 + 2, ⟨hAt.1, ?_, by simp [BoundaryPiece.eastAllows, hE]⟩, by rw [hx]; linarith,
        by rw [hx]; linarith⟩
      cases hW : piece.west with
      | none => simp [BoundaryPiece.westAllows, hW]
      | some bound =>
        have hCap : bound.line.eval q.2 ≤ q.1 := by simpa [BoundaryPiece.westAllows, hW] using hAt.2.1
        simp only [BoundaryPiece.westAllows, hW]
        linarith only [hCap]
    | some bound =>
      have hx : x = (q.1 + bound.line.eval q.2) / 2 := by simp [x, seamWitnessRight, hE]
      have hCap : q.1 ≤ bound.line.eval q.2 := by simpa [BoundaryPiece.eastAllows, hE] using hAt.2.2
      obtain ⟨hNe, hMem, hTie⟩ := slice.eastLabel bound hE
      have hLt : q.1 < bound.line.eval q.2 := by
        apply hCap.lt_of_ne
        intro he
        rw [← he] at hTie
        obtain ⟨w, hw, hEq⟩ := hMem
        have hId : w = bound.neighbor := hLift hEq
        subst w
        exact (hStrict bound.neighbor hw hNe).ne hTie
      refine ⟨bound.line.eval q.2, ⟨hAt.1, ?_, by simp [BoundaryPiece.eastAllows, hE]⟩,
        by rw [hx]; linarith, by rw [hx]; linarith⟩
      cases hW : piece.west with
      | none => simp [BoundaryPiece.westAllows, hW]
      | some other =>
        have hOther : other.line.eval q.2 ≤ q.1 := by simpa [BoundaryPiece.westAllows, hW] using hAt.2.1
        simpa only [BoundaryPiece.westAllows, hW] using hOther.trans hCap
  obtain ⟨b, hb, hLo, hHi⟩ := hSample
  refine ⟨hLo, fun w hw hNe => ?_⟩
  exact slice_between_strict lift _ owner piece q.2 q.1 b x slice hAt hb hLo hHi _ ⟨w, hw, rfl⟩
    (fun he => hNe (hX he))

theorem seamWitness_pair {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : SpatialBridge (Fin n)) (hL : bridge.left ∈ L) (hR : bridge.right ∈ R)
    (leftPiece rightPiece : BoundaryPiece (Fin n))
    (hLeft : BoundarySlice lift (lift '' (L : Set (Fin n))) bridge.left leftPiece y)
    (hRight : BoundarySlice lift (lift '' (R : Set (Fin n))) bridge.right rightPiece y)
    (hTie : value (bridge.abscissa, y) (lift bridge.left) = value (bridge.abscissa, y) (lift bridge.right))
    (hExpose : ∀ w ∈ L ∪ R, value (bridge.abscissa, y) (lift w) ≤ value (bridge.abscissa, y) (lift bridge.left) ∧
      (value (bridge.abscissa, y) (lift w) = value (bridge.abscissa, y) (lift bridge.left) ↔
        w = bridge.left ∨ w = bridge.right)) :
    let left := (seamWitnessLeft leftPiece (bridge.abscissa, y)).out
    let right := (seamWitnessRight rightPiece (bridge.abscissa, y)).out
    (∀ w ∈ L ∪ R, w ≠ bridge.left → value left (lift w) < value left (lift bridge.left)) ∧
    (∀ w ∈ L ∪ R, w ≠ bridge.right → value right (lift w) < value right (lift bridge.right)) := by
  have hMax w hw := (hExpose w hw).1
  obtain ⟨hWest, hStrictL⟩ := seamWitnessLeft_child lift hX.injective L bridge.left leftPiece (bridge.abscissa, y) hLeft (by
    intro w hw hNe
    obtain ⟨hLe, hEq⟩ := hExpose w (Finset.mem_union_left _ hw)
    exact hLe.lt_of_ne (fun he => (hEq.mp he).elim hNe (hSep w hw _ hR).ne))
  obtain ⟨hEast, hStrictR⟩ := seamWitnessRight_child lift hX.injective R bridge.right rightPiece (bridge.abscissa, y) hRight (by
    intro w hw hNe
    obtain ⟨hLe, hEq⟩ := hExpose w (Finset.mem_union_right _ hw)
    rw [hTie] at hLe hEq
    exact hLe.lt_of_ne (fun he => (hEq.mp he).elim (hSep _ hL w hw).ne' hNe))
  exact ⟨(mergedStrict_left_at lift hX y L R hSep bridge hL hR hTie hMax _ hL _ hStrictL).mpr hWest,
    (mergedStrict_right_at lift hX y L R hSep bridge hL hR hTie hMax _ hR _ hStrictR).mpr hEast⟩

end ConvexLean.AreaEnvelope
