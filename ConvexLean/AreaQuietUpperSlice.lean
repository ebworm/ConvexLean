import ConvexLean.AreaUpperStrictClosure
import ConvexLean.AreaBoundaryStrictSlice
import ConvexLean.AreaSeamSliceClassify

/-! On a gap without contacts, classifying one ordinary ordinate is
enough for the entire child slice interval. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

private theorem upperStrip_convex (lo hi : ℝ) : Convex ℝ {q : Point | q.2 ∈ Set.Ioo lo hi} :=
  (convex_Ioo lo hi).linear_preimage (LinearMap.snd ℝ ℝ ℝ)

private theorem upperStrip_open (lo hi : ℝ) : IsOpen {q : Point | q.2 ∈ Set.Ioo lo hi} :=
  isOpen_Ioo.preimage continuous_snd

theorem quietLeftSlice_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : ℝ → SpatialBridge (Fin n))
    (hValid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
      value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
      ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left))
    (owner : Fin n) (hu : owner ∈ L) (p : BoundaryPiece (Fin n)) (lo hi : ℝ)
    (hGap : ∀ y ∈ Set.Ioo lo hi, (bridge y).left ≠ owner)
    (hSlice : ∀ y ∈ Set.Ioo lo hi, BoundarySlice lift (lift '' (L : Set (Fin n))) owner p y)
    (sample witness : Point) (hy : sample.2 ∈ Set.Ioo lo hi)
    (hSample : StrictSupport (lift '' (L : Set (Fin n))) (lift owner) sample)
    (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) witness)
    (hOrdinary : ∀ w ∈ L ∪ R, value ((bridge sample.2).abscissa, sample.2) (lift w) =
      value ((bridge sample.2).abscissa, sample.2) (lift (bridge sample.2).left) →
      w = (bridge sample.2).left ∨ w = (bridge sample.2).right) :
    let line := bridgeLine (lift (bridge sample.2).left) (lift (bridge sample.2).right)
    let selected := (classifySeamLeft p (bridge sample.2).right line sample.2).out
    (selected = none ∨ selected = some p) ∧
      ∀ y ∈ Set.Ioo lo hi, ∀ x, optionalSliceAllows y x selected ↔
        ∀ w ∈ L ∪ R, value (x, y) (lift w) ≤ value (x, y) (lift owner) := by
  let b := bridge sample.2
  let line := bridgeLine (lift b.left) (lift b.right)
  let picked := (classifySeamLeft p b.right line sample.2).out
  let S := lift '' (L : Set (Fin n))
  let T := lift '' (↑(L ∪ R) : Set (Fin n))
  let strip := {q : Point | q.2 ∈ Set.Ioo lo hi}
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun z : Lift => z.1.1) he)
  obtain ⟨hLeft, hRight, hTie, hMax⟩ := hValid sample.2
  have hB : b.abscissa = line.eval sample.2 :=
    bridgeLine_unique _ _ (hX (hSep b.left hLeft b.right hRight)).ne hTie
  have hOwnerNe : owner ≠ b.left := (hGap sample.2 hy).symm
  have hOwnerOther : owner ≠ b.right := (hSep owner hu b.right hRight).ne
  have hLocal := hSlice sample.2 hy
  have hPositive := hLocal.strictAllows_of_support lift hLift hSample
  have hMiss : ¬ p.allows sample.2 (line.eval sample.2) := by
    intro hInside
    have hBest := (hLocal.exactAt _).mp hInside (lift b.left) ⟨b.left, hLeft, rfl⟩
    rw [← hB] at hBest
    exact (hOrdinary owner (Finset.mem_union_left _ hu) (le_antisymm (hMax owner (Finset.mem_union_left _ hu)) hBest)).elim
      hOwnerNe hOwnerOther
  have hKind : picked = none ∨ picked = some p := classifySeamLeft_misses p b.right line sample.2 hPositive.1 hMiss
  have hLocalA (w : Fin n) (hw : w ∈ L) (hNe : w ≠ owner) : value sample (lift w) < value sample (lift owner) :=
    hSample _ ⟨w, hw, rfl⟩ (fun h => hNe (hLift h))
  have hParentAtSample : StrictSupport T (lift owner) sample ↔ sample.1 < b.abscissa := by
    have h := mergedStrict_left_at lift hX sample.2 L R hSep b hLeft hRight hTie hMax owner hu sample.1 hLocalA
    exact ⟨fun hS => h.mp (fun w hw hn => hS _ ⟨w, hw, rfl⟩ (fun he => hn (hLift he))), by
      rintro hS _ ⟨i, hi, rfl⟩ hNe
      exact h.mpr hS i hi (fun he => hNe (congrArg lift he))⟩
  have hSampleFits : p.allows sample.2 sample.1 := (hLocal.exactAt _).mpr (fun w hw => by
    rcases eq_or_ne w (lift owner) with rfl | hn
    · exact le_rfl
    · exact (hSample w hw hn).le)
  have hPickedKeeps : optionalSliceAllows sample.2 sample.1 picked ↔ StrictSupport T (lift owner) sample := by
    change optionalSliceAllows sample.2 sample.1 (classifySeamLeft p b.right line sample.2).out ↔ _
    rw [classifySeamLeft_exact, hParentAtSample, hB]
    constructor
    · rintro ⟨_, hLe⟩
      exact hLe.lt_of_ne (fun he => hMiss (he ▸ hSampleFits))
    · exact fun h => ⟨hSampleFits, h.le⟩
  have hWeak := childWeakCell_on_seamGap lift hX L R hSep bridge hValid owner true strip
    (upperStrip_convex lo hi) (upperStrip_open lo hi) hu (fun q hq => hGap q.2 hq) sample witness hy hSample hWitness
  refine ⟨hKind, fun y hy' x => ?_⟩
  have hWeak' := hWeak (x, y) hy'
  change (x, y) ∈ Cell Set.univ T (lift owner) ↔ (x, y) ∈ Cell Set.univ S (lift owner) ∧
    StrictSupport T (lift owner) sample at hWeak'
  have hLocalAt : p.allows y x ↔ (x, y) ∈ Cell Set.univ S (lift owner) := by
    simpa [Cell, S] using (hSlice y hy').exactAt x
  have hGlobalAt : (x, y) ∈ Cell Set.univ T (lift owner) ↔
      ∀ w ∈ L ∪ R, value (x, y) (lift w) ≤ value (x, y) (lift owner) := by
    exact ⟨fun h i hi => h.2 _ ⟨i, hi, rfl⟩, by rintro h; refine ⟨trivial, ?_⟩; rintro _ ⟨i, hi, rfl⟩; exact h i hi⟩
  change optionalSliceAllows y x picked ↔ _
  rw [← hGlobalAt, hWeak', ← hLocalAt, ← hPickedKeeps]
  rcases hKind with h | h <;> rw [h] <;> simp [optionalSliceAllows, hSampleFits]

theorem quietRightSlice_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : ℝ → SpatialBridge (Fin n))
    (hValid : ∀ y, (bridge y).left ∈ L ∧ (bridge y).right ∈ R ∧
      value ((bridge y).abscissa, y) (lift (bridge y).left) = value ((bridge y).abscissa, y) (lift (bridge y).right) ∧
      ∀ w ∈ L ∪ R, value ((bridge y).abscissa, y) (lift w) ≤ value ((bridge y).abscissa, y) (lift (bridge y).left))
    (owner : Fin n) (hu : owner ∈ R) (p : BoundaryPiece (Fin n)) (lo hi : ℝ)
    (hGap : ∀ y ∈ Set.Ioo lo hi, (bridge y).right ≠ owner)
    (hSlice : ∀ y ∈ Set.Ioo lo hi, BoundarySlice lift (lift '' (R : Set (Fin n))) owner p y)
    (sample witness : Point) (hy : sample.2 ∈ Set.Ioo lo hi)
    (hSample : StrictSupport (lift '' (R : Set (Fin n))) (lift owner) sample)
    (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) witness)
    (hOrdinary : ∀ w ∈ L ∪ R, value ((bridge sample.2).abscissa, sample.2) (lift w) =
      value ((bridge sample.2).abscissa, sample.2) (lift (bridge sample.2).left) →
      w = (bridge sample.2).left ∨ w = (bridge sample.2).right) :
    let line := bridgeLine (lift (bridge sample.2).left) (lift (bridge sample.2).right)
    let selected := (classifySeamRight p (bridge sample.2).left line sample.2).out
    (selected = none ∨ selected = some p) ∧
      ∀ y ∈ Set.Ioo lo hi, ∀ x, optionalSliceAllows y x selected ↔
        ∀ w ∈ L ∪ R, value (x, y) (lift w) ≤ value (x, y) (lift owner) := by
  let b := bridge sample.2
  let line := bridgeLine (lift b.left) (lift b.right)
  let picked := (classifySeamRight p b.left line sample.2).out
  let S := lift '' (R : Set (Fin n))
  let T := lift '' (↑(L ∪ R) : Set (Fin n))
  let strip := {q : Point | q.2 ∈ Set.Ioo lo hi}
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun z : Lift => z.1.1) he)
  obtain ⟨hLeft, hRight, hTie, hMax⟩ := hValid sample.2
  have hB : b.abscissa = line.eval sample.2 := bridgeLine_unique _ _ (hX (hSep b.left hLeft b.right hRight)).ne hTie
  have hOwnerNe : owner ≠ b.right := (hGap sample.2 hy).symm
  have hOwnerOther : owner ≠ b.left := (hSep b.left hLeft owner hu).ne'
  have hLocal := hSlice sample.2 hy
  have hPositive := hLocal.strictAllows_of_support lift hLift hSample
  have hMiss : ¬ p.allows sample.2 (line.eval sample.2) := by
    intro hInside
    have hBest := (hLocal.exactAt _).mp hInside (lift b.right) ⟨b.right, hRight, rfl⟩
    rw [← hB] at hBest
    have hCap := (hMax owner (Finset.mem_union_right _ hu)).trans_eq hTie
    exact (hOrdinary owner (Finset.mem_union_right _ hu) ((le_antisymm hCap hBest).trans hTie.symm)).elim
      hOwnerOther hOwnerNe
  have hKind : picked = none ∨ picked = some p := classifySeamRight_misses p b.left line sample.2 hPositive.1 hMiss
  have hLocalA (w : Fin n) (hw : w ∈ R) (hNe : w ≠ owner) : value sample (lift w) < value sample (lift owner) :=
    hSample _ ⟨w, hw, rfl⟩ (fun h => hNe (hLift h))
  have hParentAtSample : StrictSupport T (lift owner) sample ↔ b.abscissa < sample.1 := by
    have h := mergedStrict_right_at lift hX sample.2 L R hSep b hLeft hRight hTie hMax owner hu sample.1 hLocalA
    exact ⟨fun hS => h.mp (fun w hw hn => hS _ ⟨w, hw, rfl⟩ (fun he => hn (hLift he))), by
      rintro hS _ ⟨i, hi, rfl⟩ hNe
      exact h.mpr hS i hi (fun he => hNe (congrArg lift he))⟩
  have hSampleFits : p.allows sample.2 sample.1 := (hLocal.exactAt _).mpr (fun w hw => by
    rcases eq_or_ne w (lift owner) with rfl | hn
    · exact le_rfl
    · exact (hSample w hw hn).le)
  have hPickedKeeps : optionalSliceAllows sample.2 sample.1 picked ↔ StrictSupport T (lift owner) sample := by
    change optionalSliceAllows sample.2 sample.1 (classifySeamRight p b.left line sample.2).out ↔ _
    rw [classifySeamRight_exact, hParentAtSample, hB]
    constructor
    · rintro ⟨_, hLe⟩
      exact hLe.lt_of_ne (fun he => hMiss (he.symm ▸ hSampleFits))
    · exact fun h => ⟨hSampleFits, h.le⟩
  have hWeak := childWeakCell_on_seamGap lift hX L R hSep bridge hValid owner false strip
    (upperStrip_convex lo hi) (upperStrip_open lo hi) hu (fun q hq => hGap q.2 hq) sample witness hy hSample hWitness
  refine ⟨hKind, fun y hy' x => ?_⟩
  have hWeak' := hWeak (x, y) hy'
  change (x, y) ∈ Cell Set.univ T (lift owner) ↔ (x, y) ∈ Cell Set.univ S (lift owner) ∧
    StrictSupport T (lift owner) sample at hWeak'
  have hLocalAt : p.allows y x ↔ (x, y) ∈ Cell Set.univ S (lift owner) := by
    simpa [Cell, S] using (hSlice y hy').exactAt x
  have hGlobalAt : (x, y) ∈ Cell Set.univ T (lift owner) ↔
      ∀ w ∈ L ∪ R, value (x, y) (lift w) ≤ value (x, y) (lift owner) := by
    exact ⟨fun h i hi => h.2 _ ⟨i, hi, rfl⟩, by rintro h; refine ⟨trivial, ?_⟩; rintro _ ⟨i, hi, rfl⟩; exact h i hi⟩
  change optionalSliceAllows y x picked ↔ _
  rw [← hGlobalAt, hWeak', ← hLocalAt, ← hPickedKeeps]
  rcases hKind with h | h <;> rw [h] <;> simp [optionalSliceAllows, hSampleFits]

end ConvexLean.AreaEnvelope
