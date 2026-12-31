import ConvexLean.AreaBridgeInterval
import ConvexLean.AreaUpperHullPlanarity

/-! A bridge pair present over a positive interval exposes a projected hull
edge. The planar edge budget then bounds the number of such pairs. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private def bridgeDifference (u v w : Lift) (y : ℝ) : ℝ :=
  value ((bridgeLine u v).eval y, y) w - value ((bridgeLine u v).eval y, y) u

private theorem bridgeDifference_change (u v w : Lift) (x y : ℝ) :
    bridgeDifference u v w y - bridgeDifference u v w x =
      ((w.1.1 - u.1.1) * (bridgeLine u v).slope + (w.1.2 - u.1.2)) * (y - x) := by
  unfold bridgeDifference value AffineLine.eval
  dsimp only
  ring

private theorem bridgeDifference_slope (u v w : Lift) (h : u.1.1 ≠ v.1.1) :
    ((w.1.1 - u.1.1) * (bridgeLine u v).slope + (w.1.2 - u.1.2)) * (v.1.1 - u.1.1) =
      orient u.1 v.1 w.1 := by
  have hDx : v.1.1 - u.1.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hSlope : (bridgeLine u v).slope * (v.1.1 - u.1.1) = u.1.2 - v.1.2 := by
    exact div_mul_cancel₀ _ hDx
  unfold orient
  linear_combination (w.1.1 - u.1.1) * hSlope

theorem upperHullEdge_of_bridge_interval {S : Set Lift} {u v : Lift} (hX : u.1.1 ≠ v.1.1)
    (hTurn : ∀ w ∈ S, w ≠ u → w ≠ v → orient u.1 v.1 w.1 ≠ 0)
    {lo hi : ℝ} (hWidth : lo < hi)
    (hLow : ∀ w ∈ S, value ((bridgeLine u v).eval lo, lo) w ≤ value ((bridgeLine u v).eval lo, lo) u)
    (hHigh : ∀ w ∈ S, value ((bridgeLine u v).eval hi, hi) w ≤ value ((bridgeLine u v).eval hi, hi) u) :
    UpperHullEdge S u v := by
  let mid := (lo + hi) / 2
  let q := ((bridgeLine u v).eval mid, mid)
  refine ⟨q, fun w hw => ?_⟩
  have hAvg : bridgeDifference u v w mid =
      (bridgeDifference u v w lo + bridgeDifference u v w hi) / 2 := by
    unfold bridgeDifference value AffineLine.eval mid
    dsimp only
    ring
  have hLo : bridgeDifference u v w lo ≤ 0 := sub_nonpos.mpr (hLow w hw)
  have hHi : bridgeDifference u v w hi ≤ 0 := sub_nonpos.mpr (hHigh w hw)
  have hLe : value q w ≤ value q u := sub_nonpos.mp (show bridgeDifference u v w mid ≤ 0 by linarith)
  refine ⟨hLe, ⟨?_, ?_⟩⟩
  · intro hEqual
    by_contra! hNe
    have hZero : bridgeDifference u v w mid = 0 := sub_eq_zero.mpr hEqual
    have hZeroLo : bridgeDifference u v w lo = 0 := by linarith
    have hZeroHi : bridgeDifference u v w hi = 0 := by linarith
    have hDelta := bridgeDifference_change u v w lo hi
    rw [hZeroLo, hZeroHi, sub_self] at hDelta
    have hSlopeZero := (mul_eq_zero.mp hDelta.symm).resolve_right (sub_ne_zero.mpr hWidth.ne')
    have hOrient := bridgeDifference_slope u v w hX
    rw [hSlopeZero, zero_mul] at hOrient
    exact hTurn w hw hNe.1 hNe.2 hOrient.symm
  · rintro (he | he)
    · rw [he]
    · rw [he]
      exact (bridgeLine_tie u v hX mid).symm

theorem bridge_interval_of_upperHullEdge {S : Set Lift} {u v : Lift} (hFinite : S.Finite)
    (hv : v ∈ S) (hX : u.1.1 ≠ v.1.1) (hEdge : UpperHullEdge S u v) :
    ∃ lo hi : ℝ, lo < hi ∧ ∀ y ∈ Set.Icc lo hi, ∀ w ∈ S,
      value ((bridgeLine u v).eval y, y) w ≤ value ((bridgeLine u v).eval y, y) u := by
  obtain ⟨q, hMax⟩ := hEdge
  let other := S \ ({u, v} : Set Lift)
  let good := ⋂ w ∈ other, {y : ℝ | bridgeDifference u v w y < 0}
  have hOther : other.Finite := hFinite.subset Set.sdiff_subset
  have hOpen : IsOpen good := by
    apply hOther.isOpen_biInter
    intro w hw
    have hc : Continuous (bridgeDifference u v w) := by
      unfold bridgeDifference value AffineLine.eval
      fun_prop
    exact isOpen_lt hc continuous_const
  have hXAt : q.1 = (bridgeLine u v).eval q.2 :=
    bridgeLine_unique u v hX ((hMax v hv).2.mpr (Or.inr rfl)).symm
  have hQ : ((bridgeLine u v).eval q.2, q.2) = q := Prod.ext hXAt.symm rfl
  have hInside : q.2 ∈ good := by
    simp only [good, Set.mem_iInter, Set.mem_setOf_eq]
    intro w hw
    have hLt := (hMax w hw.1).1.lt_of_ne (fun he => hw.2 ((hMax w hw.1).2.mp he))
    simpa only [bridgeDifference, hQ, sub_neg] using hLt
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen q.2 hInside
  refine ⟨q.2, q.2 + r / 2, by linarith, ?_⟩
  intro y hy w hw
  rcases eq_or_ne w u with he | hU
  · rw [he]
  rcases eq_or_ne w v with he | hV
  · rw [he]
    exact (bridgeLine_tie u v hX y).ge
  have hyBall : y ∈ Metric.ball q.2 r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith only [hr, hy.2]
  have hyGood := hBall hyBall
  simp only [good, Set.mem_iInter, Set.mem_setOf_eq] at hyGood
  exact sub_nonpos.mp (hyGood w ⟨hw, fun he => he.elim hU hV⟩).le

theorem prepareBridgeInterval_upperEdge (low high : ℝ) {S T : Set Lift} (u v : Lift)
    (un vn : List Lift) (hUn : ∀ w ∈ un, w ∈ S) (hVn : ∀ w ∈ vn, w ∈ T)
    (hUCone : ConeGenerated S u un.toFinset) (hVCone : ConeGenerated T v vn.toFinset)
    (hX : u.1.1 ≠ v.1.1) (hTurn : ∀ w ∈ S ∪ T, w ≠ u → w ≠ v → orient u.1 v.1 w.1 ≠ 0)
    (hPossible : (prepareBridgeInterval low high u v un vn).out.possible = true)
    (hWidth : (prepareBridgeInterval low high u v un vn).out.minX <
      (prepareBridgeInterval low high u v un vn).out.maxX) : UpperHullEdge (S ∪ T) u v := by
  let range := (prepareBridgeInterval low high u v un vn).out
  have hBoth (y : ℝ) (hy : y ∈ Set.Icc range.minX range.maxX) :
      ∀ w ∈ S ∪ T, value ((bridgeLine u v).eval y, y) w ≤ value ((bridgeLine u v).eval y, y) u := by
    have hBounds := (prepareBridgeInterval_endpoints low high u v un vn y).mpr ⟨hPossible, hy⟩
    have hOpt := (prepareBridgeInterval_correct low high u v un vn hUn hVn hUCone hVCone y).mp hBounds
    intro w hw
    rcases hw with hS | hT
    · exact hOpt.2.1 w hS
    · exact (hOpt.2.2 w hT).trans_eq (bridgeLine_tie u v hX y).symm
  exact upperHullEdge_of_bridge_interval hX hTurn hWidth
    (hBoth range.minX ⟨le_rfl, hWidth.le⟩) (hBoth range.maxX ⟨hWidth.le, le_rfl⟩)

theorem bridgeIntervals_card_le {n : Nat} (lift : Fin n → Lift)
    (hX : Function.Injective fun i => (lift i).1.1) (pairs : Finset (Fin n × Fin n))
    (hOrder : ∀ e ∈ pairs, (lift e.1).1.1 < (lift e.2).1.1)
    (hTurn : ∀ e ∈ pairs, ∀ w ∈ Set.range lift, w ≠ lift e.1 → w ≠ lift e.2 →
      orient (lift e.1).1 (lift e.2).1 w.1 ≠ 0)
    (hInterval : ∀ e ∈ pairs, ∃ lo hi : ℝ, lo < hi ∧
      ∀ y ∈ Set.Icc lo hi, ∀ w ∈ Set.range lift,
        value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) w ≤
          value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) (lift e.1)) :
    pairs.card ≤ 3 * n := by
  apply upperHullEdge_card_le lift hX pairs hOrder
  intro e he
  obtain ⟨lo, hi, hWidth, hBoth⟩ := hInterval e he
  exact upperHullEdge_of_bridge_interval (hOrder e he).ne (hTurn e he) hWidth
    (hBoth lo ⟨le_rfl, hWidth.le⟩) (hBoth hi ⟨hWidth.le, le_rfl⟩)

end ConvexLean.AreaEnvelope
