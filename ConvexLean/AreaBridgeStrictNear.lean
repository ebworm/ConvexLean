import ConvexLean.AreaBridgeActiveSet

/-! At an event that contains an exposed edge, its two contacts are strict
on one neighboring ordinate interval. Hence an exposed face edge can be
read from one of the two boundary pieces adjacent to the event. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

def BridgeStrictAt (S : Set Lift) (u v : Lift) (y : ℝ) : Prop :=
  ∀ w ∈ S, value ((bridgeLine u v).eval y, y) w ≤ value ((bridgeLine u v).eval y, y) u ∧
    (value ((bridgeLine u v).eval y, y) w = value ((bridgeLine u v).eval y, y) u ↔ w = u ∨ w = v)

theorem bridgeStrict_oneSide {S : Set Lift} (hFinite : S.Finite) {u v : Lift} (hv : v ∈ S)
    (hX : u.1.1 ≠ v.1.1) (center : ℝ) (hCenter : BridgeActive S u v center)
    (hTurn : ∀ w ∈ S, w ≠ u → w ≠ v → orient u.1 v.1 w.1 ≠ 0)
    (hUpper : UpperHullEdge S u v) :
    ∃ δ > 0, (∀ y ∈ Set.Ioo (center - δ) center, BridgeStrictAt S u v y) ∨
      ∀ y ∈ Set.Ioo center (center + δ), BridgeStrictAt S u v y := by
  obtain ⟨q, hOpt⟩ := hUpper
  have hTopTie := (hOpt v hv).2.mpr (Or.inr rfl)
  have hQuery := bridgeLine_unique u v hX hTopTie.symm
  have hPair : ((bridgeLine u v).eval q.2, q.2) = q := Prod.ext hQuery.symm rfl
  have hThere : BridgeActive S u v q.2 := by
    intro w hw
    rw [hPair]
    exact (hOpt w hw).1
  rcases lt_trichotomy q.2 center with hBefore | hSame | hAfter
  · refine ⟨center - q.2, sub_pos.mpr hBefore, Or.inl ?_⟩
    intro y hy
    have hInterior : y ∈ Set.Ioo q.2 center := ⟨by linarith [hy.1], hy.2⟩
    exact bridgeActive_strict_at_interior hX hThere hCenter hInterior hTurn
  · let other := S \ ({u, v} : Set Lift)
    let good := ⋂ w ∈ other, {y : ℝ | value ((bridgeLine u v).eval y, y) w < value ((bridgeLine u v).eval y, y) u}
    have hOther : other.Finite := hFinite.subset Set.sdiff_subset
    have hOpen : IsOpen good := by
      apply hOther.isOpen_biInter
      intro w hw
      have hC (z : Lift) : Continuous (fun y : ℝ => value ((bridgeLine u v).eval y, y) z) := by
        unfold value AffineLine.eval
        fun_prop
      exact isOpen_lt (hC w) (hC u)
    have hIn : center ∈ good := by
      simp only [good, Set.mem_iInter, Set.mem_ofPred_eq]
      intro w hw
      rw [← hSame, hPair]
      exact (hOpt w hw.1).1.lt_of_ne (fun he => hw.2 ((hOpt w hw.1).2.mp he))
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen center hIn
    refine ⟨δ, hδ, Or.inr fun y hy w hw => ?_⟩
    by_cases hU : w = u
    · rw [hU]
      simp
    by_cases hv' : w = v
    · rw [hv']
      simp [(bridgeLine_tie u v hX y).symm]
    have hyBall : y ∈ Metric.ball center δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith only [hy.2]
    have hGood := hBall hyBall
    simp only [good, Set.mem_iInter, Set.mem_ofPred_eq] at hGood
    have hLt := hGood w ⟨hw, fun he => he.elim hU hv'⟩
    exact ⟨hLt.le, ⟨fun heq => (hLt.ne heq).elim, fun h => (h.elim hU hv').elim⟩⟩
  · refine ⟨q.2 - center, sub_pos.mpr hAfter, Or.inr ?_⟩
    intro y hy
    have hInterior : y ∈ Set.Ioo center q.2 := ⟨hy.1, by linarith [hy.2]⟩
    exact bridgeActive_strict_at_interior hX hCenter hThere hInterior hTurn

end ConvexLean.AreaEnvelope
