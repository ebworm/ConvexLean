import ConvexLean.AreaUpperRejectedWrite
import ConvexLean.AreaUpperMarkerGeometry

/-! An inactive marker window is rejected by the physical width test,
even when an extrapolated child slice has a weak boundary point. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

theorem classifySeamLeftAfter_preserves_end {V : Type*} (p q : BoundaryPiece V) (right : V) (line : AffineLine) (y : ℝ)
    (hPick : (classifySeamLeftAfter p right line y).out = some q) : q.endsAt = p.endsAt := by
  unfold classifySeamLeftAfter at hPick
  split at hPick
  · cases hPick
  · split at hPick
    · cases Option.some.inj hPick
      rfl
    · cases Option.some.inj hPick
      rfl

theorem classifySeamRightAfter_preserves_end {V : Type*} (p q : BoundaryPiece V) (left : V) (line : AffineLine) (y : ℝ)
    (hPick : (classifySeamRightAfter p left line y).out = some q) : q.endsAt = p.endsAt := by
  unfold classifySeamRightAfter at hPick
  split at hPick
  · cases hPick
  · split at hPick
    · cases Option.some.inj hPick
      rfl
    · cases Option.some.inj hPick
      rfl

theorem rejectLeftMarkerWrite {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (left right owner : Fin n)
    (hl : left ∈ L) (hr : right ∈ R) (hOwner : owner ∈ L) (p : BoundaryPiece (Fin n)) (lo rad : ℝ)
    (hRad : 0 < rad) (hChild : ∀ y ∈ Set.Ioo lo (lo + rad), WithinEnd p.endsAt y ∧
      BoundarySlice lift (lift '' (L : Set (Fin n))) owner p y)
    (hSeam : ∀ y ∈ Set.Ioo lo (lo + rad), upperPairAt lift (L ∪ R) left right y)
    (hNo : ∀ y ∈ Set.Ioo lo (lo + rad), ∀ x, ¬ StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) (x, y)) :
    ((classifySeamLeftAfter p right (bridgeLine (lift left) (lift right)) lo).out.filter (fun q => positiveWidthAfter q lo)) = none := by
  let S := lift '' (↑(L ∪ R) : Set (Fin n))
  let line := bridgeLine (lift left) (lift right)
  let picked := (classifySeamLeftAfter p right line lo).out
  obtain ⟨r, hr', hExact⟩ := classifySeamLeftAfter_union lift hX L R hSep left right owner hl hr hOwner p lo rad hRad
    (fun y hy => (hChild y hy).2) hSeam
  let width := min r rad
  have hWidth : 0 < width := lt_min hr' hRad
  have hSmall (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + width)) : y ∈ Set.Ioo lo (lo + rad) :=
    ⟨hy.1, hy.2.trans_le (by dsimp [width]; linarith only [min_le_right r rad])⟩
  have hS : S.Finite := (Finset.finite_toSet (L ∪ R)).image lift
  have hSlope : Set.InjOn (fun w : Lift => w.1.1) S := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ he
    exact congrArg lift (hX.injective he)
  apply upperCandidate_rejected_after picked lo width hWidth S hS (lift owner)
    ⟨owner, Finset.mem_union_left _ hOwner, rfl⟩ hSlope
  · intro q hPick y hy
    rw [classifySeamLeftAfter_preserves_end p q right line lo hPick]
    exact (hChild y (hSmall y hy)).1
  · intro y hy x
    have hNear : y ∈ Set.Ioo lo (lo + r) := ⟨hy.1, hy.2.trans_le (by dsimp [width]; linarith only [min_le_left r rad])⟩
    refine (hExact y hNear x).trans ⟨?_, ?_⟩
    · rintro h _ ⟨i, hi, rfl⟩
      exact h i hi
    · intro h i hi
      exact h _ ⟨i, hi, rfl⟩
  · exact fun y hy x => hNo y (hSmall y hy) x

theorem rejectRightMarkerWrite {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (left right owner : Fin n)
    (hl : left ∈ L) (hr : right ∈ R) (hOwner : owner ∈ R) (p : BoundaryPiece (Fin n)) (lo rad : ℝ)
    (hRad : 0 < rad) (hChild : ∀ y ∈ Set.Ioo lo (lo + rad), WithinEnd p.endsAt y ∧
      BoundarySlice lift (lift '' (R : Set (Fin n))) owner p y)
    (hSeam : ∀ y ∈ Set.Ioo lo (lo + rad), upperPairAt lift (L ∪ R) left right y)
    (hNo : ∀ y ∈ Set.Ioo lo (lo + rad), ∀ x, ¬ StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) (x, y)) :
    ((classifySeamRightAfter p left (bridgeLine (lift left) (lift right)) lo).out.filter (fun q => positiveWidthAfter q lo)) = none := by
  let S := lift '' (↑(L ∪ R) : Set (Fin n))
  let line := bridgeLine (lift left) (lift right)
  let picked := (classifySeamRightAfter p left line lo).out
  obtain ⟨r, hr', hExact⟩ := classifySeamRightAfter_union lift hX L R hSep left right owner hl hr hOwner p lo rad hRad
    (fun y hy => (hChild y hy).2) hSeam
  let width := min r rad
  have hWidth : 0 < width := lt_min hr' hRad
  have hSmall (y : ℝ) (hy : y ∈ Set.Ioo lo (lo + width)) : y ∈ Set.Ioo lo (lo + rad) :=
    ⟨hy.1, hy.2.trans_le (by dsimp [width]; linarith only [min_le_right r rad])⟩
  have hS : S.Finite := (Finset.finite_toSet (L ∪ R)).image lift
  have hSlope : Set.InjOn (fun w : Lift => w.1.1) S := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ he
    exact congrArg lift (hX.injective he)
  apply upperCandidate_rejected_after picked lo width hWidth S hS (lift owner)
    ⟨owner, Finset.mem_union_right _ hOwner, rfl⟩ hSlope
  · intro q hPick y hy
    rw [classifySeamRightAfter_preserves_end p q left line lo hPick]
    exact (hChild y (hSmall y hy)).1
  · intro y hy x
    have hNear : y ∈ Set.Ioo lo (lo + r) := ⟨hy.1, hy.2.trans_le (by dsimp [width]; linarith only [min_le_left r rad])⟩
    refine (hExact y hNear x).trans ⟨?_, ?_⟩
    · rintro h _ ⟨i, hi, rfl⟩
      exact h i hi
    · intro h i hi
      exact h _ ⟨i, hi, rfl⟩
  · exact fun y hy x => hNo y (hSmall y hy) x

end ConvexLean.AreaEnvelope
