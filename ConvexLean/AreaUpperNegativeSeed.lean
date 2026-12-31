import ConvexLean.AreaBridgeActiveSet

/-! A single projected bridge determines the first contacts of the full
upper merge. A second linear scan supplies a finite starting ordinate with
the same contacts for the entire preceding unbounded interval. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

private def zeroHeight (z : Lift) : Lift := (z.1, 0)

private def negativeSlope (u v w : Lift) : ℝ :=
  (w.1.1 - u.1.1) * (bridgeLine u v).slope + (w.1.2 - u.1.2)

private def negativeIntercept (u v w : Lift) : ℝ :=
  (w.1.1 - u.1.1) * (bridgeLine u v).intercept + (w.2 - u.2)

private theorem negativeMargin (u v w : Lift) (y : ℝ) :
    value ((bridgeLine u v).eval y, y) w - value ((bridgeLine u v).eval y, y) u =
      negativeSlope u v w * y + negativeIntercept u v w := by
  unfold negativeSlope negativeIntercept AffineLine.eval value
  dsimp only
  ring

private theorem negativeSlope_zero (u v w : Lift) :
    value ((bridgeLine (zeroHeight u) (zeroHeight v)).eval (-1), -1) (zeroHeight w) -
      value ((bridgeLine (zeroHeight u) (zeroHeight v)).eval (-1), -1) (zeroHeight u) =
        -negativeSlope u v w := by
  have h := negativeMargin (zeroHeight u) (zeroHeight v) (zeroHeight w) (-1)
  rw [h]
  simp [negativeSlope, negativeIntercept, bridgeLine, zeroHeight]

private theorem negativeSlope_ne (u v w : Lift) (hX : u.1.1 ≠ v.1.1)
    (hTurn : orient u.1 v.1 w.1 ≠ 0) :
    negativeSlope u v w ≠ 0 := by
  intro hZero
  have hLine : (bridgeLine u v).slope * (v.1.1 - u.1.1) = u.1.2 - v.1.2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hX.symm)
  apply hTurn
  unfold negativeSlope at hZero
  unfold orient
  linear_combination (v.1.1 - u.1.1) * hZero - (w.1.1 - u.1.1) * hLine

private def negativeCut (u v w : Lift) : ℝ :=
  -negativeIntercept u v w / negativeSlope u v w - 1

private theorem negativeMargin_lt (u v w : Lift) (hSlope : 0 < negativeSlope u v w)
    (y : ℝ) (hy : y ≤ negativeCut u v w) :
    value ((bridgeLine u v).eval y, y) w < value ((bridgeLine u v).eval y, y) u := by
  have hBelow : y < -negativeIntercept u v w / negativeSlope u v w := by
    unfold negativeCut at hy
    linarith only [hy]
  have h := (lt_div_iff₀ hSlope).mp hBelow
  apply sub_neg.mp
  rw [negativeMargin]
  linarith only [h]

private def negativeCuts {V : Type*} (lift : V → Lift) (u v : V) [DecidableEq V] : List V → Counted ℝ
  | [] => ⟨0, 4⟩
  | w :: ws =>
    let tail := negativeCuts lift u v ws
    if w = u ∨ w = v then ⟨tail.out, tail.steps + 8⟩
    else ⟨min (negativeCut (lift u) (lift v) (lift w)) tail.out, tail.steps + 40⟩

private theorem negativeCuts_steps {V : Type*} (lift : V → Lift) (u v : V) [DecidableEq V] (ws : List V) :
    (negativeCuts lift u v ws).steps ≤ 40 * ws.length + 4 := by
  induction ws with
  | nil => simp [negativeCuts]
  | cons w ws ih =>
    by_cases h : w = u ∨ w = v <;> simp only [negativeCuts, h, if_true, if_false, List.length_cons] <;> omega

private theorem negativeCuts_le {V : Type*} (lift : V → Lift) (u v : V) [DecidableEq V] (ws : List V)
    (w : V) (hw : w ∈ ws) (hu : w ≠ u) (hv : w ≠ v) :
    (negativeCuts lift u v ws).out ≤ negativeCut (lift u) (lift v) (lift w) := by
  induction ws with
  | nil => simp at hw
  | cons z ws ih =>
    rcases List.mem_cons.mp hw with he | hw
    · subst z
      simp [negativeCuts, hu, hv]
    · by_cases hz : z = u ∨ z = v
      · simpa only [negativeCuts, ite_eq_left hz] using ih hw
      · rw [negativeCuts, ite_eq_right hz]
        exact (min_le_right _ _).trans (ih hw)

structure UpperNegativeSeed (V : Type*) where
  left : V
  right : V
  ordinate : ℝ

def prepareUpperNegativeSeed {V : Type*} [LinearOrder V] (lift : V → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (isLeft : V → Bool) (sites : List V) :
    Counted (Option (UpperNegativeSeed V)) :=
  let projected := prepareSpatialBridge (zeroHeight ∘ lift) hX (-1) isLeft sites
  match projected.out with
  | none => ⟨none, projected.steps + 12⟩
  | some b =>
    let cuts := negativeCuts lift b.left b.right sites
    ⟨some ⟨b.left, b.right, cuts.out⟩, projected.steps + cuts.steps + 12⟩

theorem prepareUpperNegativeSeed_steps {V : Type*} [LinearOrder V] (lift : V → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (isLeft : V → Bool) (sites : List V) :
    (prepareUpperNegativeSeed lift hX isLeft sites).steps ≤ 192 * sites.length + 60 := by
  let projected := prepareSpatialBridge (zeroHeight ∘ lift) hX (-1) isLeft sites
  have hWork := prepareSpatialBridge_steps (zeroHeight ∘ lift) hX (-1) isLeft sites
  change projected.steps ≤ 152 * sites.length + 44 at hWork
  change (match projected.out with
    | none => (⟨none, projected.steps + 12⟩ : Counted (Option (UpperNegativeSeed V)))
    | some b => ⟨some ⟨b.left, b.right, (negativeCuts lift b.left b.right sites).out⟩,
        projected.steps + (negativeCuts lift b.left b.right sites).steps + 12⟩).steps ≤ _
  cases h : projected.out with
  | none => simp only; omega
  | some b =>
    simp only
    have hCuts := negativeCuts_steps lift b.left b.right sites
    omega

def UpperNegativeSeed.Valid {V : Type*} [LinearOrder V] (lift : V → Lift) (sites : List V)
    (L R : Finset V) : Option (UpperNegativeSeed V) → Prop
  | none => L = ∅ ∨ R = ∅
  | some b => b.left ∈ L ∧ b.right ∈ R ∧
      ∀ y ≤ b.ordinate, ∀ w ∈ sites,
        value ((bridgeLine (lift b.left) (lift b.right)).eval y, y) (lift w) ≤
          value ((bridgeLine (lift b.left) (lift b.right)).eval y, y) (lift b.left) ∧
        (value ((bridgeLine (lift b.left) (lift b.right)).eval y, y) (lift w) =
          value ((bridgeLine (lift b.left) (lift b.right)).eval y, y) (lift b.left) ↔
          w = b.left ∨ w = b.right)

set_option maxHeartbeats 500000 in
theorem prepareUpperNegativeSeed_correct {V : Type*} [LinearOrder V] (lift : V → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (isLeft : V → Bool) (sites : List V) (L R : Finset V)
    (hSorted : sites.Pairwise (· < ·)) (hSet : sites.toFinset = L ∪ R)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hSelect : ∀ v ∈ sites, isLeft v = true ↔ v ∈ L)
    (hTurn : ∀ l ∈ L, ∀ r ∈ R, ∀ w ∈ sites, w ≠ l → w ≠ r → orient (lift l).1 (lift r).1 (lift w).1 ≠ 0) :
    UpperNegativeSeed.Valid lift sites L R (prepareUpperNegativeSeed lift hX isLeft sites).out := by
  let flat := zeroHeight ∘ lift
  let projected := prepareSpatialBridge flat hX (-1) isLeft sites
  have hCorrect := prepareSpatialBridge_correct flat hX (-1) isLeft sites L R hSorted hSet hSep hSelect
  change SpatialBridge.Valid flat (-1) sites L R projected.out at hCorrect
  change UpperNegativeSeed.Valid lift sites L R (match projected.out with
    | none => (⟨none, projected.steps + 12⟩ : Counted (Option (UpperNegativeSeed V)))
    | some b => ⟨some ⟨b.left, b.right, (negativeCuts lift b.left b.right sites).out⟩,
        projected.steps + (negativeCuts lift b.left b.right sites).steps + 12⟩).out
  cases hb : projected.out with
  | none =>
    rw [hb] at hCorrect
    exact hCorrect
  | some b =>
    rw [hb] at hCorrect
    obtain ⟨hL, hR, hTie, hMax⟩ := hCorrect
    have hNe : (lift b.left).1.1 ≠ (lift b.right).1.1 := (hX (hSep _ hL _ hR)).ne
    have hab := bridgeLine_unique (flat b.left) (flat b.right) hNe hTie
    refine ⟨hL, hR, fun y hy w hw => ?_⟩
    by_cases hPair : w = b.left ∨ w = b.right
    · have he : value ((bridgeLine (lift b.left) (lift b.right)).eval y, y) (lift w) =
          value ((bridgeLine (lift b.left) (lift b.right)).eval y, y) (lift b.left) := by
        rcases hPair with he | he
        · rw [he]
        · rw [he]
          exact (bridgeLine_tie _ _ hNe y).symm
      exact ⟨he.le, ⟨fun _ => hPair, fun _ => he⟩⟩
    · have hDiff := not_or.mp hPair
      have hBound := hMax w hw
      rw [hab] at hBound
      have hMargin := sub_nonpos.mpr hBound
      change value ((bridgeLine (zeroHeight (lift b.left)) (zeroHeight (lift b.right))).eval (-1), -1)
        (zeroHeight (lift w)) - value ((bridgeLine (zeroHeight (lift b.left)) (zeroHeight (lift b.right))).eval (-1), -1)
        (zeroHeight (lift b.left)) ≤ 0 at hMargin
      rw [negativeSlope_zero] at hMargin
      have hNonneg := neg_nonpos.mp hMargin
      have hSlope := lt_of_le_of_ne hNonneg
        (negativeSlope_ne _ _ _ hNe (hTurn _ hL _ hR _ hw hDiff.1 hDiff.2)).symm
      have hLow := negativeCuts_le lift b.left b.right sites w hw hDiff.1 hDiff.2
      have hStrict := negativeMargin_lt _ _ _ hSlope y (hy.trans hLow)
      exact ⟨hStrict.le, ⟨fun h => (hStrict.ne h).elim, fun h => (hPair h).elim⟩⟩

end ConvexLean.AreaEnvelope
