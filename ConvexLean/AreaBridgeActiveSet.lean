import ConvexLean.AreaBridgeCharge
import ConvexLean.AreaSpatialBridge

/-! A pair remains a bridge over an interval. Along an open interval with
distinct projected slopes, no third site can tie the active pair. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

def BridgeActive (sites : Set Lift) (u v : Lift) (y : ℝ) : Prop :=
  ∀ w ∈ sites, value ((bridgeLine u v).eval y, y) w ≤ value ((bridgeLine u v).eval y, y) u

private def bridgeMargin (u v w : Lift) (y : ℝ) : ℝ :=
  value ((bridgeLine u v).eval y, y) w - value ((bridgeLine u v).eval y, y) u

private def marginSlope (u v w : Lift) : ℝ :=
  (w.1.1 - u.1.1) * (bridgeLine u v).slope + (w.1.2 - u.1.2)

private theorem margin_change (u v w : Lift) (x y : ℝ) :
    bridgeMargin u v w y - bridgeMargin u v w x = marginSlope u v w * (y - x) := by
  unfold bridgeMargin marginSlope value AffineLine.eval
  dsimp only
  ring

theorem bridgeActive_between {sites : Set Lift} {u v : Lift} {lo hi y : ℝ}
    (hLow : BridgeActive sites u v lo) (hHigh : BridgeActive sites u v hi) (hy : y ∈ Set.Icc lo hi) :
    BridgeActive sites u v y := by
  intro w hw
  have hAtLow : bridgeMargin u v w lo ≤ 0 := sub_nonpos.mpr (hLow w hw)
  have hAtHigh : bridgeMargin u v w hi ≤ 0 := sub_nonpos.mpr (hHigh w hw)
  apply sub_nonpos.mp
  change bridgeMargin u v w y ≤ 0
  by_cases h : 0 ≤ marginSlope u v w
  · have hStep := margin_change u v w y hi
    have hNonneg := mul_nonneg h (sub_nonneg.mpr hy.2)
    linarith only [hStep, hNonneg, hAtHigh]
  · have hStep := margin_change u v w lo y
    have hNonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sub_nonneg.mpr hy.1)
    linarith only [hStep, hNonpos, hAtLow]

private theorem marginSlope_orientation (u v w : Lift) (hX : u.1.1 ≠ v.1.1) :
    marginSlope u v w * (v.1.1 - u.1.1) = orient u.1 v.1 w.1 := by
  have hCross : (bridgeLine u v).slope * (v.1.1 - u.1.1) = u.1.2 - v.1.2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hX))
  unfold marginSlope orient
  linear_combination (w.1.1 - u.1.1) * hCross

theorem bridgeActive_strict_at_interior {sites : Set Lift} {u v : Lift} {lo hi y : ℝ}
    (hX : u.1.1 ≠ v.1.1) (hLow : BridgeActive sites u v lo) (hHigh : BridgeActive sites u v hi)
    (hy : y ∈ Set.Ioo lo hi) (hTurn : ∀ w ∈ sites, w ≠ u → w ≠ v → orient u.1 v.1 w.1 ≠ 0) :
    ∀ w ∈ sites, value ((bridgeLine u v).eval y, y) w ≤ value ((bridgeLine u v).eval y, y) u ∧
      (value ((bridgeLine u v).eval y, y) w = value ((bridgeLine u v).eval y, y) u ↔ w = u ∨ w = v) := by
  have hAt := bridgeActive_between hLow hHigh ⟨hy.1.le, hy.2.le⟩
  intro w hw
  refine ⟨hAt w hw, ⟨?_, ?_⟩⟩
  · intro hEq
    by_contra! hDiff
    have hAtLow : bridgeMargin u v w lo ≤ 0 := sub_nonpos.mpr (hLow w hw)
    have hAtHigh : bridgeMargin u v w hi ≤ 0 := sub_nonpos.mpr (hHigh w hw)
    have hZero : bridgeMargin u v w y = 0 := sub_eq_zero.mpr hEq
    have hOri := marginSlope_orientation u v w hX
    have hNe : marginSlope u v w ≠ 0 := by
      intro h
      rw [h, zero_mul] at hOri
      exact hTurn w hw hDiff.1 hDiff.2 hOri.symm
    rcases lt_or_gt_of_ne hNe with hNeg | hPos
    · have hStep := margin_change u v w lo y
      have hProd := mul_neg_of_neg_of_pos hNeg (sub_pos.mpr hy.1)
      linarith only [hZero, hAtLow, hStep, hProd]
    · have hStep := margin_change u v w y hi
      have hProd := mul_pos hPos (sub_pos.mpr hy.2)
      linarith only [hZero, hAtHigh, hStep, hProd]
  · rintro (he | he)
    · rw [he]
    · rw [he]
      exact (bridgeLine_tie u v hX y).symm

theorem bridgePair_eq_of_strict {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun i => (lift i).1.1) (L R : Finset (Fin n))
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) {a b u v : Fin n}
    (ha : a ∈ L) (hb : b ∈ R) (hu : u ∈ L) (hv : v ∈ R) {y : ℝ}
    (hPair : BridgeActive (Set.range lift) (lift a) (lift b) y)
    (hStrict : ∀ w ∈ Set.range lift, value ((bridgeLine (lift u) (lift v)).eval y, y) w ≤
      value ((bridgeLine (lift u) (lift v)).eval y, y) (lift u) ∧
      (value ((bridgeLine (lift u) (lift v)).eval y, y) w =
        value ((bridgeLine (lift u) (lift v)).eval y, y) (lift u) ↔ w = lift u ∨ w = lift v)) :
    a = u ∧ b = v := by
  let first : SpatialBridge (Fin n) := ⟨a, b, (bridgeLine (lift a) (lift b)).eval y⟩
  let second : SpatialBridge (Fin n) := ⟨u, v, (bridgeLine (lift u) (lift v)).eval y⟩
  have hA := bridgeLine_tie (lift a) (lift b) (hX (hSep a ha b hb)).ne y
  have hB := bridgeLine_tie (lift u) (lift v) (hX (hSep u hu v hv)).ne y
  have hEqual : first.abscissa = second.abscissa := spatialBridge_abscissa_unique lift hX y hSep first second
    ⟨ha, hb, hA, fun w _ => hPair _ ⟨w, rfl⟩⟩
    ⟨hu, hv, hB, fun w _ => (hStrict _ ⟨w, rfl⟩).1⟩
  change (bridgeLine (lift a) (lift b)).eval y = (bridgeLine (lift u) (lift v)).eval y at hEqual
  have hMax := hPair (lift u) ⟨u, rfl⟩
  rw [hEqual] at hMax hA
  have hLeft := le_antisymm (hStrict (lift a) ⟨a, rfl⟩).1 hMax
  have hRight := hA.symm.trans hLeft
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun z : Lift => z.1.1) he)
  refine ⟨?_, ?_⟩
  · rcases (hStrict (lift a) ⟨a, rfl⟩).2.mp hLeft with he | he
    · exact hLift he
    · exact ((hSep a ha v hv).ne (hLift he)).elim
  · rcases (hStrict (lift b) ⟨b, rfl⟩).2.mp hRight with he | he
    · exact ((hSep u hu b hb).ne' (hLift he)).elim
    · exact hLift he

theorem bridgePair_no_return {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun i => (lift i).1.1) (L R : Finset (Fin n))
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) {a b u v : Fin n}
    (ha : a ∈ L) (hb : b ∈ R) (hu : u ∈ L) (hv : v ∈ R) {lo before after hi : ℝ}
    (hLeft : lo ≤ before) (hWidth : before < after) (hRight : after ≤ hi)
    (hFirst : BridgeActive (Set.range lift) (lift a) (lift b) lo)
    (hLast : BridgeActive (Set.range lift) (lift a) (lift b) hi)
    (hBefore : BridgeActive (Set.range lift) (lift u) (lift v) before)
    (hAfter : BridgeActive (Set.range lift) (lift u) (lift v) after)
    (hTurn : ∀ w ∈ Set.range lift, w ≠ lift u → w ≠ lift v → orient (lift u).1 (lift v).1 w.1 ≠ 0) :
    a = u ∧ b = v := by
  let y := (before + after) / 2
  have hMid : y ∈ Set.Ioo before after := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hPair := bridgeActive_between hFirst hLast ⟨hLeft.trans hMid.1.le, hMid.2.le.trans hRight⟩
  exact bridgePair_eq_of_strict lift hX L R hSep ha hb hu hv hPair
    (bridgeActive_strict_at_interior (hX (hSep u hu v hv)).ne hBefore hAfter hMid hTurn)

end ConvexLean.AreaEnvelope
