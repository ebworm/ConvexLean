import ConvexLean.AreaUpperQuietObservation

/-! Turn an ordinary bridge probe inside an unchanged contact strip
into an exact observation by the actual one-sided clipped write. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem contactLeftWrite_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (left right : Fin n) (hl : left ∈ L) (hr : right ∈ R) (p : BoundaryPiece (Fin n)) (lo hi : ℝ)
    (hChild : ∀ y ∈ Set.Ioo lo hi, BoundarySlice lift (lift '' (L : Set (Fin n))) left p y)
    (hOther : ∀ y ∈ Set.Ioo lo hi, ∃ rp, BoundarySlice lift (lift '' (R : Set (Fin n))) right rp y)
    (hSeam : ∀ y ∈ Set.Ioo lo hi, upperPairAt lift (L ∪ R) left right y)
    (hProbe : ∀ δ > 0, ∃ y ∈ Set.Ioo lo (lo + δ), y ∈ Set.Ioo lo hi ∧
      OrdinaryUpperBridge lift (L ∪ R) ⟨left, right, (bridgeLine (lift left) (lift right)).eval y⟩ y) :
    let line := bridgeLine (lift left) (lift right)
    let kept := (classifySeamLeftAfter p right line lo).out.filter (fun q => positiveWidthAfter q lo)
    ∀ y ∈ Set.Ioo lo hi, UpperSliceObservation lift (lift '' (↑(L ∪ R) : Set (Fin n))) left kept y := by
  let line := bridgeLine (lift left) (lift right)
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  have hOrdinary (δ : ℝ) (hδ : 0 < δ) : ∃ t ∈ Set.Ioo lo (lo + δ), p.strictAllows t (line.eval t) := by
    obtain ⟨t, ht, hInside, hOnly⟩ := hProbe δ hδ
    have hStrict := (ordinaryBridge_strict_children lift hX L R hSep left right hl hr t (hSeam t hInside) hOnly).1
    exact ⟨t, ht, (hChild t hInside).strictAllows_of_support lift hLift hStrict⟩
  have hPicked := upperContactLeft_kept p right line lo hOrdinary
  dsimp only
  change ∀ y ∈ Set.Ioo lo hi, UpperSliceObservation lift _ left
    ((classifySeamLeftAfter p right line lo).out.filter _) y
  rw [hPicked]
  exact contactLeftSlice_exact lift hX L R hSep left right hl hr p _ hChild hOther hSeam

theorem contactRightWrite_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (left right : Fin n) (hl : left ∈ L) (hr : right ∈ R) (p : BoundaryPiece (Fin n)) (lo hi : ℝ)
    (hChild : ∀ y ∈ Set.Ioo lo hi, BoundarySlice lift (lift '' (R : Set (Fin n))) right p y)
    (hOther : ∀ y ∈ Set.Ioo lo hi, ∃ lp, BoundarySlice lift (lift '' (L : Set (Fin n))) left lp y)
    (hSeam : ∀ y ∈ Set.Ioo lo hi, upperPairAt lift (L ∪ R) left right y)
    (hProbe : ∀ δ > 0, ∃ y ∈ Set.Ioo lo (lo + δ), y ∈ Set.Ioo lo hi ∧
      OrdinaryUpperBridge lift (L ∪ R) ⟨left, right, (bridgeLine (lift left) (lift right)).eval y⟩ y) :
    let line := bridgeLine (lift left) (lift right)
    let kept := (classifySeamRightAfter p left line lo).out.filter (fun q => positiveWidthAfter q lo)
    ∀ y ∈ Set.Ioo lo hi, UpperSliceObservation lift (lift '' (↑(L ∪ R) : Set (Fin n))) right kept y := by
  let line := bridgeLine (lift left) (lift right)
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  have hOrdinary (δ : ℝ) (hδ : 0 < δ) : ∃ t ∈ Set.Ioo lo (lo + δ), p.strictAllows t (line.eval t) := by
    obtain ⟨t, ht, hInside, hOnly⟩ := hProbe δ hδ
    have hStrict := (ordinaryBridge_strict_children lift hX L R hSep left right hl hr t (hSeam t hInside) hOnly).2
    exact ⟨t, ht, (hChild t hInside).strictAllows_of_support lift hLift hStrict⟩
  have hPicked := upperContactRight_kept p left line lo hOrdinary
  dsimp only
  change ∀ y ∈ Set.Ioo lo hi, UpperSliceObservation lift _ right
    ((classifySeamRightAfter p left line lo).out.filter _) y
  rw [hPicked]
  exact contactRightSlice_exact lift hX L R hSep left right hl hr p _ hChild hOther hSeam

end ConvexLean.AreaEnvelope
