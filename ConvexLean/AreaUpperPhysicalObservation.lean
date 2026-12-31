import ConvexLean.AreaUpperMarkerWrite
import ConvexLean.AreaUpperCursorWindow

/-! The exact marker-window geometry applies to the actual indexed
child-array observation used by the row replay. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem upperRowObservation_on_window {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (isLeft : Fin n → Bool) (hLeft : ∀ i ∈ L, isLeft i = true) (hRight : ∀ i ∈ R, isLeft i = false)
    (rows : Array (BoundaryCursorData (Fin n))) (leftCaps rightCaps : List (UpperMergeMarker n))
    (hClosedLeft : ClosedUpperBoundaryDirectory lift L rows) (hClosedRight : ClosedUpperBoundaryDirectory lift R rows)
    (hCapLeft : UpperChildCapTape lift L rows leftCaps) (hCapRight : UpperChildCapTape lift R rows rightCaps)
    (bridge : ℝ → SpatialBridge (Fin n)) (owner left right : Fin n) (lo upper : ℝ) (hSpan : lo < upper)
    (hStrip : UpperMarkerStrip lift L R bridge owner left right lo upper) (hOwner : owner ∈ L ∪ R)
    (hGapLeft : ∀ y ∈ Set.Ioo lo upper, (⟨y, .childCap owner⟩ : UpperMergeMarker n) ∉ leftCaps)
    (hGapRight : ∀ y ∈ Set.Ioo lo upper, (⟨y, .childCap owner⟩ : UpperMergeMarker n) ∉ rightCaps)
    (witness : Point) (hWitness : StrictSupport (lift '' (↑(L ∪ R) : Set (Fin n))) (lift owner) witness) :
    ∀ y ∈ Set.Ioo lo upper, UpperSliceObservation lift (lift '' (↑(L ∪ R) : Set (Fin n))) owner
      (upperRowObservation lift isLeft rows left right owner lo) y := by
  let child := boundaryCursorAt rows lo owner
  rcases Finset.mem_union.mp hOwner with hOL | hOR
  · have hWindow := hClosedLeft.cursor_window lift L rows leftCaps hCapLeft owner hOL lo upper hGapLeft
    have hDomain := hCapLeft.domain_gap lift L rows leftCaps owner hOL lo upper hGapLeft
    cases hHead : child.remaining.head? with
    | none =>
      change (boundaryCursorAt rows lo owner).remaining.head? = none at hHead
      rw [hHead] at hWindow
      intro y hy
      simp only [upperRowObservation, chooseUpperRowAfter, hHead, Option.filter_none]
      intro x hOpt
      exact hWindow y hy x (by rintro _ ⟨i, hi, rfl⟩; exact hOpt _ ⟨i, Finset.mem_union_left _ hi, rfl⟩)
    | some p =>
      change (boundaryCursorAt rows lo owner).remaining.head? = some p at hHead
      rw [hHead] at hWindow
      have hOther (y : ℝ) (hy : y ∈ Set.Ioo lo upper) (hPair : ((bridge y).left, (bridge y).right) = (left, right)) :
          ∃ rp, BoundarySlice lift (lift '' (R : Set (Fin n))) right rp y := by
        let line := bridgeLine (lift left) (lift right)
        have hTie := bridgeLine_tie (lift left) (lift right) (hX (hSep left hStrip.left_mem right hStrip.right_mem)).ne y
        obtain ⟨rp, _, hSlice⟩ := hClosedRight.cover right hStrip.right_mem y (line.eval y) (by
          rintro _ ⟨i, hi, rfl⟩
          exact ((hStrip.pair_at y hPair) i (Finset.mem_union_right _ hi)).trans_eq hTie)
        exact ⟨rp, hSlice⟩
      simpa only [upperRowObservation, chooseUpperRowAfter, hHead, hLeft owner hOL, ite_true] using
        hStrip.left_write hX hSep hOL p hSpan hWindow hOther hDomain witness hWitness
  · have hWindow := hClosedRight.cursor_window lift R rows rightCaps hCapRight owner hOR lo upper hGapRight
    have hDomain := hCapRight.domain_gap lift R rows rightCaps owner hOR lo upper hGapRight
    cases hHead : child.remaining.head? with
    | none =>
      change (boundaryCursorAt rows lo owner).remaining.head? = none at hHead
      rw [hHead] at hWindow
      intro y hy
      simp only [upperRowObservation, chooseUpperRowAfter, hHead, Option.filter_none]
      intro x hOpt
      exact hWindow y hy x (by rintro _ ⟨i, hi, rfl⟩; exact hOpt _ ⟨i, Finset.mem_union_right _ hi, rfl⟩)
    | some p =>
      change (boundaryCursorAt rows lo owner).remaining.head? = some p at hHead
      rw [hHead] at hWindow
      have hOther (y : ℝ) (hy : y ∈ Set.Ioo lo upper) (hPair : ((bridge y).left, (bridge y).right) = (left, right)) :
          ∃ lp, BoundarySlice lift (lift '' (L : Set (Fin n))) left lp y := by
        let line := bridgeLine (lift left) (lift right)
        obtain ⟨lp, _, hSlice⟩ := hClosedLeft.cover left hStrip.left_mem y (line.eval y) (by
          rintro _ ⟨i, hi, rfl⟩
          exact (hStrip.pair_at y hPair) i (Finset.mem_union_left _ hi))
        exact ⟨lp, hSlice⟩
      simpa only [upperRowObservation, chooseUpperRowAfter, hHead, hRight owner hOR, Bool.false_eq_true, ite_false] using
        hStrip.right_write hX hSep hOR p hSpan hWindow hOther hDomain witness hWitness

end ConvexLean.AreaEnvelope
