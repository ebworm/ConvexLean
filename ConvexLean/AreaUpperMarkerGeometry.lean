import ConvexLean.AreaUpperRowUpdateSound
import ConvexLean.AreaIndexedUpperTransition

/-! A right-of-marker child slice and a right-of-marker bridge determine
the exact parent slice by the actual one-sided classifier. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem classifySeamLeftAfter_union {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (left right owner : Fin n) (hL : left ∈ L) (hR : right ∈ R) (hOwner : owner ∈ L)
    (piece : BoundaryPiece (Fin n)) (start radius : ℝ) (hRadius : 0 < radius)
    (hChild : ∀ t ∈ Set.Ioo start (start + radius), BoundarySlice lift (lift '' (L : Set (Fin n))) owner piece t)
    (hSeam : ∀ t ∈ Set.Ioo start (start + radius), upperPairAt lift (L ∪ R) left right t) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo start (start + δ), ∀ x,
      optionalSliceAllows t x (classifySeamLeftAfter piece right (bridgeLine (lift left) (lift right)) start).out ↔
      ∀ w ∈ L ∪ R, value (x, t) (lift w) ≤ value (x, t) (lift owner) := by
  let line := bridgeLine (lift left) (lift right)
  obtain ⟨other, hOther, hAfter⟩ := classifySeamLeftAfter_spec piece right line start
  refine ⟨min radius other, lt_min hRadius hOther, fun t ht x => ?_⟩
  have hNear : t ∈ Set.Ioo start (start + radius) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_left radius other])⟩
  have hNear' : t ∈ Set.Ioo start (start + other) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_right radius other])⟩
  change optionalSliceAllows t x (classifySeamLeftAfter piece right line start).out ↔ _
  rw [hAfter t hNear', classifySeamLeft_exact, (hChild t hNear).exactAt]
  let bridge : SpatialBridge (Fin n) := ⟨left, right, line.eval t⟩
  have hCoefficient : (lift left).1.1 ≠ (lift right).1.1 := (hX (hSep left hL right hR)).ne
  have hLocal : (∀ w ∈ lift '' (L : Set (Fin n)), value (x, t) w ≤ value (x, t) (lift owner)) ↔
      ∀ i ∈ L, value (x, t) (lift i) ≤ value (x, t) (lift owner) := by
    exact ⟨fun h i hi => h _ ⟨i, hi, rfl⟩, by rintro h _ ⟨i, hi, rfl⟩; exact h i hi⟩
  rw [hLocal, and_comm]
  exact (mergedOptimum_left_at lift hX t L R hSep bridge hL hR (bridgeLine_tie _ _ hCoefficient t)
    (hSeam t hNear) owner hOwner x).symm

theorem classifySeamRightAfter_union {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (left right owner : Fin n) (hL : left ∈ L) (hR : right ∈ R) (hOwner : owner ∈ R)
    (piece : BoundaryPiece (Fin n)) (start radius : ℝ) (hRadius : 0 < radius)
    (hChild : ∀ t ∈ Set.Ioo start (start + radius), BoundarySlice lift (lift '' (R : Set (Fin n))) owner piece t)
    (hSeam : ∀ t ∈ Set.Ioo start (start + radius), upperPairAt lift (L ∪ R) left right t) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo start (start + δ), ∀ x,
      optionalSliceAllows t x (classifySeamRightAfter piece left (bridgeLine (lift left) (lift right)) start).out ↔
      ∀ w ∈ L ∪ R, value (x, t) (lift w) ≤ value (x, t) (lift owner) := by
  let line := bridgeLine (lift left) (lift right)
  obtain ⟨other, hOther, hAfter⟩ := classifySeamRightAfter_spec piece left line start
  refine ⟨min radius other, lt_min hRadius hOther, fun t ht x => ?_⟩
  have hNear : t ∈ Set.Ioo start (start + radius) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_left radius other])⟩
  have hNear' : t ∈ Set.Ioo start (start + other) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_right radius other])⟩
  change optionalSliceAllows t x (classifySeamRightAfter piece left line start).out ↔ _
  rw [hAfter t hNear', classifySeamRight_exact, (hChild t hNear).exactAt]
  let bridge : SpatialBridge (Fin n) := ⟨left, right, line.eval t⟩
  have hCoefficient : (lift left).1.1 ≠ (lift right).1.1 := (hX (hSep left hL right hR)).ne
  have hLocal : (∀ w ∈ lift '' (R : Set (Fin n)), value (x, t) w ≤ value (x, t) (lift owner)) ↔
      ∀ i ∈ R, value (x, t) (lift i) ≤ value (x, t) (lift owner) := by
    exact ⟨fun h i hi => h _ ⟨i, hi, rfl⟩, by rintro h _ ⟨i, hi, rfl⟩; exact h i hi⟩
  rw [hLocal, and_comm]
  exact (mergedOptimum_right_at lift hX t L R hSep bridge hL hR (bridgeLine_tie _ _ hCoefficient t)
    (hSeam t hNear) owner hOwner x).symm

end ConvexLean.AreaEnvelope
