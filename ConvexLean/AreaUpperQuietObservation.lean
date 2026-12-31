import ConvexLean.AreaUpperOrdinaryProbe
import ConvexLean.AreaStrictOrdinateDomain

/-! The actual one-sided classifier has an exact quiet-strip readout
when the child's strict domain covers the strip. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

def OrdinaryUpperBridge {n : Nat} (lift : Fin n → Lift) (sites : Finset (Fin n))
    (bridge : SpatialBridge (Fin n)) (y : ℝ) : Prop :=
  ∀ w ∈ sites, value (bridge.abscissa, y) (lift w) = value (bridge.abscissa, y) (lift bridge.left) →
    w = bridge.left ∨ w = bridge.right

theorem quietLeftWrite_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (bridge : ℝ → SpatialBridge (Fin n))
    (hValid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
      value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
      ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left))
    (left right owner : Fin n) (hOwner : owner ∈ L) (p : BoundaryPiece (Fin n)) (lo hi : ℝ)
    (hGap : ∀ y ∈ Set.Ioo lo hi, (bridge y).left ≠ owner)
    (hSlice : ∀ y ∈ Set.Ioo lo hi, BoundarySlice lift (lift '' (L : Set (Fin n))) owner p y)
    (hDomain : Set.Ioo lo hi ⊆ upperOrdinateDomain (lift '' (L : Set (Fin n))) (lift owner))
    (witness : Point) (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) witness)
    (hProbe : ∀ δ > 0, ∃ y ∈ Set.Ioo lo (lo + δ), y ∈ Set.Ioo lo hi ∧
      ((bridge y).left, (bridge y).right) = (left, right) ∧ OrdinaryUpperBridge lift (L ∪ R) (bridge y) y) :
    let line := bridgeLine (lift left) (lift right)
    let kept := (classifySeamLeftAfter p right line lo).out.filter (fun q => positiveWidthAfter q lo)
    ∀ y ∈ Set.Ioo lo hi, UpperSliceObservation lift (lift '' (↑(L ∪ R) : Set (Fin n))) owner kept y := by
  let line := bridgeLine (lift left) (lift right)
  obtain ⟨a, ha, hClassify⟩ := classifySeamLeftAfter_spec p right line lo
  obtain ⟨b, hb, hWidth⟩ := positiveWidthAfter_spec p lo
  obtain ⟨y, hy, hy', hPair, hOrdinary⟩ := hProbe (min a b) (lt_min ha hb)
  have hLeft : (bridge y).left = left := congrArg Prod.fst hPair
  have hRight : (bridge y).right = right := congrArg Prod.snd hPair
  have hYa : y ∈ Set.Ioo lo (lo + a) := ⟨hy.1, hy.2.trans_le (by linarith only [min_le_left a b])⟩
  have hYb : y ∈ Set.Ioo lo (lo + b) := ⟨hy.1, hy.2.trans_le (by linarith only [min_le_right a b])⟩
  obtain ⟨x, hx⟩ := hDomain hy'
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  have hWidthHere := (hSlice y hy').strictAllows_of_support lift hLift hx
  have hKeep := (hWidth y hYb).mpr (p.strictAllows_positiveWidth y x hWidthHere)
  obtain ⟨hKind, hExact⟩ := quietLeftSlice_exact lift hX L R hSep bridge hValid owner hOwner p lo hi hGap hSlice
    (x, y) witness hy' hx hWitness hOrdinary
  simp only [hLeft, hRight] at hKind hExact
  have hSub : lift '' (L : Set (Fin n)) ⊆ lift '' (↑(L ∪ R) : Set (Fin n)) := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
  dsimp only
  change ∀ t ∈ Set.Ioo lo hi,
    UpperSliceObservation lift _ owner ((classifySeamLeftAfter p right line lo).out.filter _) t
  rw [hClassify y hYa]
  apply quietUpperWrite_exact lift _ _ hSub owner p _ hSlice _ _ hKeep hKind
  intro t ht z
  refine (hExact t ht z).trans ⟨?_, ?_⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi
  · intro h i hi
    exact h _ ⟨i, hi, rfl⟩

theorem quietRightWrite_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (bridge : ℝ → SpatialBridge (Fin n))
    (hValid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
      value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
      ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left))
    (left right owner : Fin n) (hOwner : owner ∈ R) (p : BoundaryPiece (Fin n)) (lo hi : ℝ)
    (hGap : ∀ y ∈ Set.Ioo lo hi, (bridge y).right ≠ owner)
    (hSlice : ∀ y ∈ Set.Ioo lo hi, BoundarySlice lift (lift '' (R : Set (Fin n))) owner p y)
    (hDomain : Set.Ioo lo hi ⊆ upperOrdinateDomain (lift '' (R : Set (Fin n))) (lift owner))
    (witness : Point) (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) witness)
    (hProbe : ∀ δ > 0, ∃ y ∈ Set.Ioo lo (lo + δ), y ∈ Set.Ioo lo hi ∧
      ((bridge y).left, (bridge y).right) = (left, right) ∧ OrdinaryUpperBridge lift (L ∪ R) (bridge y) y) :
    let line := bridgeLine (lift left) (lift right)
    let kept := (classifySeamRightAfter p left line lo).out.filter (fun q => positiveWidthAfter q lo)
    ∀ y ∈ Set.Ioo lo hi, UpperSliceObservation lift (lift '' (↑(L ∪ R) : Set (Fin n))) owner kept y := by
  let line := bridgeLine (lift left) (lift right)
  obtain ⟨a, ha, hClassify⟩ := classifySeamRightAfter_spec p left line lo
  obtain ⟨b, hb, hWidth⟩ := positiveWidthAfter_spec p lo
  obtain ⟨y, hy, hy', hPair, hOrdinary⟩ := hProbe (min a b) (lt_min ha hb)
  have hLeft : (bridge y).left = left := congrArg Prod.fst hPair
  have hRight : (bridge y).right = right := congrArg Prod.snd hPair
  have hYa : y ∈ Set.Ioo lo (lo + a) := ⟨hy.1, hy.2.trans_le (by linarith only [min_le_left a b])⟩
  have hYb : y ∈ Set.Ioo lo (lo + b) := ⟨hy.1, hy.2.trans_le (by linarith only [min_le_right a b])⟩
  obtain ⟨x, hx⟩ := hDomain hy'
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun w : Lift => w.1.1) he)
  have hWidthHere := (hSlice y hy').strictAllows_of_support lift hLift hx
  have hKeep := (hWidth y hYb).mpr (p.strictAllows_positiveWidth y x hWidthHere)
  obtain ⟨hKind, hExact⟩ := quietRightSlice_exact lift hX L R hSep bridge hValid owner hOwner p lo hi hGap hSlice
    (x, y) witness hy' hx hWitness hOrdinary
  simp only [hLeft, hRight] at hKind hExact
  have hSub : lift '' (R : Set (Fin n)) ⊆ lift '' (↑(L ∪ R) : Set (Fin n)) := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_union_right _ hi, rfl⟩
  dsimp only
  change ∀ t ∈ Set.Ioo lo hi,
    UpperSliceObservation lift _ owner ((classifySeamRightAfter p left line lo).out.filter _) t
  rw [hClassify y hYa]
  apply quietUpperWrite_exact lift _ _ hSub owner p _ hSlice _ _ hKeep hKind
  intro t ht z
  refine (hExact t ht z).trans ⟨?_, ?_⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi
  · intro h i hi
    exact h _ ⟨i, hi, rfl⟩

end ConvexLean.AreaEnvelope
