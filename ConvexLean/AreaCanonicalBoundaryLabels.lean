import ConvexLean.AreaUpperMergeRows

/-! The affine data of an exact side label are determined by its owner
and neighbor. Coalescing equal stored bounds then coalesces equal
directional labels. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private theorem affineLine_eq_of_two_values {a b : AffineLine} {x y : ℝ} (hxy : x ≠ y)
    (hx : a.eval x = b.eval x) (hy : a.eval y = b.eval y) : a = b := by
  have hProd : (a.slope - b.slope) * (x - y) = 0 := by
    unfold AffineLine.eval at hx hy
    linear_combination hx - hy
  have hSlope := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right (sub_ne_zero.mpr hxy))
  have hIntercept : a.intercept = b.intercept := by
    unfold AffineLine.eval at hx
    rw [hSlope] at hx
    linarith only [hx]
  cases a
  cases b
  simp_all

def boundaryPieceCanonical {V : Type*} (lift : V → Lift) (owner : V) (p : BoundaryPiece V) : Prop :=
  ∀ limit, (p.west = some limit ∨ p.east = some limit) →
    limit.line = bridgeLine (lift owner) (lift limit.neighbor)

theorem boundarySlice_canonical {V : Type*} (lift : V → Lift) (hX : Function.Injective fun v => (lift v).1.1)
    (S : Set Lift) (owner : V) (p : BoundaryPiece V) (a b : ℝ) (hDistinct : a ≠ b)
    (hA : BoundarySlice lift S owner p a) (hB : BoundarySlice lift S owner p b) :
    boundaryPieceCanonical lift owner p := by
  intro limit hSide
  obtain ⟨hNe, _, hTieA⟩ := hSide.elim (hA.westLabel limit) (hA.eastLabel limit)
  obtain ⟨_, _, hTieB⟩ := hSide.elim (hB.westLabel limit) (hB.eastLabel limit)
  have hSlope : (lift owner).1.1 ≠ (lift limit.neighbor).1.1 := fun he => hNe (hX he.symm)
  exact affineLine_eq_of_two_values hDistinct (bridgeLine_unique _ _ hSlope hTieA.symm)
    (bridgeLine_unique _ _ hSlope hTieB.symm)

private theorem canonicalLimit_eq_of_label {V : Type*} (lift : V → Lift) (owner : V)
    (a b : Option (BoundaryLimit V))
    (ha : ∀ limit, a = some limit → limit.line = bridgeLine (lift owner) (lift limit.neighbor))
    (hb : ∀ limit, b = some limit → limit.line = bridgeLine (lift owner) (lift limit.neighbor)) :
    a.map BoundaryLimit.neighbor = b.map BoundaryLimit.neighbor ↔ a = b := by
  constructor
  · intro he
    cases a with
    | none => cases b <;> simp_all
    | some one =>
      cases b with
      | none => simp at he
      | some two =>
        have hSite : one.neighbor = two.neighbor := Option.some.inj he
        have hLine := (ha one rfl).trans ((congrArg (fun v => bridgeLine (lift owner) (lift v)) hSite).trans (hb two rfl).symm)
        have h : one = two := by cases one; cases two; simp_all
        exact congrArg some h
  · exact congrArg (Option.map BoundaryLimit.neighbor)

theorem canonicalBoundary_same_labels {V : Type*} (lift : V → Lift) (owner : V) (a b : BoundaryPiece V)
    (ha : boundaryPieceCanonical lift owner a) (hb : boundaryPieceCanonical lift owner b) :
    (a.west.map BoundaryLimit.neighbor = b.west.map BoundaryLimit.neighbor ∧
      a.east.map BoundaryLimit.neighbor = b.east.map BoundaryLimit.neighbor) ↔
    a.west = b.west ∧ a.east = b.east := by
  exact and_congr (canonicalLimit_eq_of_label lift owner a.west b.west
    (fun p hp => ha p (Or.inl hp)) (fun p hp => hb p (Or.inl hp)))
    (canonicalLimit_eq_of_label lift owner a.east b.east
    (fun p hp => ha p (Or.inr hp)) (fun p hp => hb p (Or.inr hp)))

end ConvexLean.AreaEnvelope
