import ConvexLean.AreaContactUpperSlice
import ConvexLean.AreaUpperObservationGeometry

/-! A positive contact interval causes the actual one-sided write to
keep exactly the clipped piece, including its incident labels. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

theorem upperContactLeft_kept {n : Nat} (p : BoundaryPiece (Fin n)) (other : Fin n) (line : AffineLine) (start : ℝ)
    (hProbe : ∀ δ > 0, ∃ t ∈ Set.Ioo start (start + δ), p.strictAllows t (line.eval t)) :
    (classifySeamLeftAfter p other line start).out.filter (fun q => positiveWidthAfter q start) =
      some (seamLeftBoundary p other line).out := by
  let piece := (seamLeftBoundary p other line).out
  obtain ⟨a, ha, hClassify⟩ := classifySeamLeftAfter_spec p other line start
  obtain ⟨b, hb, hWidth⟩ := positiveWidthAfter_spec piece start
  obtain ⟨t, ht, hChild⟩ := hProbe (min a b) (lt_min ha hb)
  have hTa : t ∈ Set.Ioo start (start + a) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_left a b])⟩
  have hTb : t ∈ Set.Ioo start (start + b) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_right a b])⟩
  have hPositive : positiveWidthAt piece t := by
    cases hw : p.west with
    | none => simp [piece, seamLeftBoundary, positiveWidthAt, hw]
    | some w => simpa only [piece, seamLeftBoundary, positiveWidthAt, hw] using hChild.2.1 w hw
  rw [hClassify t hTa, classifySeamLeft_hits p other line t hChild]
  change (some piece).filter (fun q => positiveWidthAfter q start) = some piece
  simp [(hWidth t hTb).mpr hPositive]

theorem upperContactRight_kept {n : Nat} (p : BoundaryPiece (Fin n)) (other : Fin n) (line : AffineLine) (start : ℝ)
    (hProbe : ∀ δ > 0, ∃ t ∈ Set.Ioo start (start + δ), p.strictAllows t (line.eval t)) :
    (classifySeamRightAfter p other line start).out.filter (fun q => positiveWidthAfter q start) =
      some (seamRightBoundary p other line).out := by
  let piece := (seamRightBoundary p other line).out
  obtain ⟨a, ha, hClassify⟩ := classifySeamRightAfter_spec p other line start
  obtain ⟨b, hb, hWidth⟩ := positiveWidthAfter_spec piece start
  obtain ⟨t, ht, hChild⟩ := hProbe (min a b) (lt_min ha hb)
  have hTa : t ∈ Set.Ioo start (start + a) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_left a b])⟩
  have hTb : t ∈ Set.Ioo start (start + b) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_right a b])⟩
  have hPositive : positiveWidthAt piece t := by
    cases he : p.east with
    | none => simp [piece, seamRightBoundary, positiveWidthAt, he]
    | some e => simpa only [piece, seamRightBoundary, positiveWidthAt, he] using hChild.2.2 e he
  rw [hClassify t hTa, classifySeamRight_hits p other line t hChild]
  change (some piece).filter (fun q => positiveWidthAfter q start) = some piece
  simp [(hWidth t hTb).mpr hPositive]

theorem ordinaryBridge_strict_children {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (left right : Fin n) (hl : left ∈ L) (hr : right ∈ R)
    (y : ℝ) (hBest : upperPairAt lift (L ∪ R) left right y)
    (hTieOnly : ∀ w ∈ L ∪ R,
      value ((bridgeLine (lift left) (lift right)).eval y, y) (lift w) =
        value ((bridgeLine (lift left) (lift right)).eval y, y) (lift left) → w = left ∨ w = right) :
    let q := ((bridgeLine (lift left) (lift right)).eval y, y)
    StrictSupport (lift '' (L : Set (Fin n))) (lift left) q ∧
      StrictSupport (lift '' (R : Set (Fin n))) (lift right) q := by
  have hTie := bridgeLine_tie (lift left) (lift right) (hX (hSep left hl right hr)).ne y
  constructor
  · rintro _ ⟨i, hi, rfl⟩ hNe
    have hm : i ∈ L ∪ R := Finset.mem_union_left _ hi
    exact (hBest i hm).lt_of_ne fun he => (hTieOnly i hm he).elim (fun h => hNe (congrArg lift h))
      (fun h => (hSep i hi right hr).ne h)
  · rintro _ ⟨i, hi, rfl⟩ hNe
    have hm : i ∈ L ∪ R := Finset.mem_union_right _ hi
    exact ((hBest i hm).trans_eq hTie).lt_of_ne fun he =>
      (hTieOnly i hm (he.trans hTie.symm)).elim (fun h => (hSep left hl i hi).ne' h)
        (fun h => hNe (congrArg lift h))

theorem upperContactLeftNegative_kept {n : Nat} (p : BoundaryPiece (Fin n)) (other : Fin n) (line : AffineLine)
    (hProbe : ∀ lower : ℝ, ∃ t < lower, p.strictAllows t (line.eval t)) :
    (classifySeamLeftNegative p other line).out.filter positiveWidthNegative = some (seamLeftBoundary p other line).out := by
  let piece := (seamLeftBoundary p other line).out
  obtain ⟨a, hClassify⟩ := classifySeamLeftNegative_spec p other line
  obtain ⟨b, hWidth⟩ := positiveWidthNegative_spec piece
  obtain ⟨t, ht, hChild⟩ := hProbe (min a b)
  have hPositive : positiveWidthAt piece t := by
    cases hw : p.west with
    | none => simp [piece, seamLeftBoundary, positiveWidthAt, hw]
    | some w => simpa only [piece, seamLeftBoundary, positiveWidthAt, hw] using hChild.2.1 w hw
  rw [hClassify t (ht.trans_le (min_le_left _ _)), classifySeamLeft_hits p other line t hChild]
  change (some piece).filter positiveWidthNegative = some piece
  simp [(hWidth t (ht.trans_le (min_le_right _ _))).mpr hPositive]

theorem upperContactRightNegative_kept {n : Nat} (p : BoundaryPiece (Fin n)) (other : Fin n) (line : AffineLine)
    (hProbe : ∀ lower : ℝ, ∃ t < lower, p.strictAllows t (line.eval t)) :
    (classifySeamRightNegative p other line).out.filter positiveWidthNegative = some (seamRightBoundary p other line).out := by
  let piece := (seamRightBoundary p other line).out
  obtain ⟨a, hClassify⟩ := classifySeamRightNegative_spec p other line
  obtain ⟨b, hWidth⟩ := positiveWidthNegative_spec piece
  obtain ⟨t, ht, hChild⟩ := hProbe (min a b)
  have hPositive : positiveWidthAt piece t := by
    cases he : p.east with
    | none => simp [piece, seamRightBoundary, positiveWidthAt, he]
    | some e => simpa only [piece, seamRightBoundary, positiveWidthAt, he] using hChild.2.2 e he
  rw [hClassify t (ht.trans_le (min_le_left _ _)), classifySeamRight_hits p other line t hChild]
  change (some piece).filter positiveWidthNegative = some piece
  simp [(hWidth t (ht.trans_le (min_le_right _ _))).mpr hPositive]

end ConvexLean.AreaEnvelope
