import ConvexLean.AreaUpperContactWrite

/-! A quiet row either copies its child's labeled slice or records an
empty strip. The same width filter is used for both decisions. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

def UpperSliceObservation {V : Type*} (lift : V → Lift) (sites : Set Lift) (owner : V)
    (picked : Option (BoundaryPiece V)) (y : ℝ) : Prop :=
  match picked with
  | none => ∀ x, ¬ ∀ w ∈ sites, value (x, y) w ≤ value (x, y) (lift owner)
  | some p => BoundarySlice lift sites owner p y

theorem BoundaryPiece.strictAllows_positiveWidth {V : Type*} (p : BoundaryPiece V) (y x : ℝ)
    (h : p.strictAllows y x) : positiveWidthAt p y := by
  cases hw : p.west with
  | none => simp [positiveWidthAt, hw]
  | some west =>
    cases he : p.east with
    | none => simp [positiveWidthAt, hw, he]
    | some east => simpa only [positiveWidthAt, hw, he] using (h.2.1 west hw).trans (h.2.2 east he)

theorem quietUpperWrite_exact {V : Type*} (lift : V → Lift) (S T : Set Lift) (hSub : S ⊆ T) (owner : V)
    (p : BoundaryPiece V) (span : Set ℝ) (hChild : ∀ y ∈ span, BoundarySlice lift S owner p y)
    (picked : Option (BoundaryPiece V)) (keep : BoundaryPiece V → Bool) (hKeep : keep p = true)
    (hPicked : picked = none ∨ picked = some p)
    (hShape : ∀ y ∈ span, ∀ x, optionalSliceAllows y x picked ↔ ∀ w ∈ T, value (x, y) w ≤ value (x, y) (lift owner)) :
    ∀ y ∈ span, UpperSliceObservation lift T owner (picked.filter keep) y := by
  intro y hy
  rcases hPicked with hNone | hPiece
  · rw [hNone] at hShape ⊢
    exact fun x hOpt => (hShape y hy x).mpr hOpt
  · rw [hPiece] at hShape ⊢
    have hSame : (some p).filter keep = some p := by simp [hKeep]
    rw [hSame]
    have hSlice := hChild y hy
    constructor
    · exact hShape y hy
    · intro limit he
      obtain ⟨hNe, hw, hEq⟩ := hSlice.westLabel limit he
      exact ⟨hNe, hSub hw, hEq⟩
    · intro limit he
      obtain ⟨hNe, hw, hEq⟩ := hSlice.eastLabel limit he
      exact ⟨hNe, hSub hw, hEq⟩

theorem upperBridge_ordinary_inside {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (left right : Fin n) (hl : left ∈ L) (hr : right ∈ R)
    (lo hi y : ℝ) (hy : y ∈ Set.Ioo lo hi)
    (hLow : upperPairAt lift (L ∪ R) left right lo) (hHigh : upperPairAt lift (L ∪ R) left right hi)
    (hTurn : ∀ i ∈ L ∪ R, i ≠ left → i ≠ right → orient (lift left).1 (lift right).1 (lift i).1 ≠ 0) :
    ∀ i ∈ L ∪ R, value ((bridgeLine (lift left) (lift right)).eval y, y) (lift i) =
      value ((bridgeLine (lift left) (lift right)).eval y, y) (lift left) → i = left ∨ i = right := by
  let S := lift '' (↑(L ∪ R) : Set (Fin n))
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  have hActive (t : ℝ) (h : upperPairAt lift (L ∪ R) left right t) : BridgeActive S (lift left) (lift right) t := by
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  have hDistinct (w : Lift) (hw : w ∈ S) (hL : w ≠ lift left) (hR : w ≠ lift right) :
      orient (lift left).1 (lift right).1 w.1 ≠ 0 := by
    obtain ⟨i, hi, rfl⟩ := hw
    exact hTurn i hi (fun he => hL (congrArg lift he)) (fun he => hR (congrArg lift he))
  have hStrict := bridgeActive_strict_at_interior (hX (hSep left hl right hr)).ne
    (hActive lo hLow) (hActive hi hHigh) hy hDistinct
  intro i hi hTie
  exact ((hStrict (lift i) ⟨i, hi, rfl⟩).2.mp hTie).imp (fun h => hLift h) (fun h => hLift h)

end ConvexLean.AreaEnvelope
