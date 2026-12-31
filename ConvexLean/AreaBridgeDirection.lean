import ConvexLean.AreaSpatialBridge

/-! At a simultaneous contact event, take the linear support of the tied
face to obtain the outgoing bridge. The result remains valid immediately
beyond the event, including when more than two sites tie there. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

variable {V : Type*} [LinearOrder V]

def bridgeDerivativeLift (w : Lift) : Lift := (w.1, 0)

def prepareBridgeDirection (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : V → Bool) (face : List V) : Counted (Option (SpatialBridge V)) :=
  prepareSpatialBridge (bridgeDerivativeLift ∘ lift) hX 1 isLeft face

theorem prepareBridgeDirection_steps (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : V → Bool) (face : List V) :
    (prepareBridgeDirection lift hX isLeft face).steps ≤ 152 * face.length + 44 :=
  prepareSpatialBridge_steps (bridgeDerivativeLift ∘ lift) hX 1 isLeft face

theorem prepareBridgeDirection_correct (lift : V → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : V → Bool) (face : List V) (L R : Finset V)
    (hSorted : face.Pairwise (· < ·)) (hSet : face.toFinset = L ∪ R)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hSelect : ∀ v ∈ face, isLeft v = true ↔ v ∈ L) :
    SpatialBridge.Valid (bridgeDerivativeLift ∘ lift) 1 face L R (prepareBridgeDirection lift hX isLeft face).out :=
  prepareSpatialBridge_correct (bridgeDerivativeLift ∘ lift) hX 1 isLeft face L R hSorted hSet hSep hSelect

def bridgeRay (q : Point) (slope t : ℝ) : Point := (q.1 + slope * t, q.2 + t)

theorem bridgeRay_value (q : Point) (w : Lift) (slope t : ℝ) :
    value (bridgeRay q slope t) w = value q w + t * value (slope, 1) (bridgeDerivativeLift w) := by
  unfold bridgeRay bridgeDerivativeLift value
  dsimp only
  ring

theorem outgoingBridge_eventually_supports (lift : V → Lift) (q : Point) (sites face : List V)
    (L R : Finset V) (bridge : SpatialBridge V) (hSet : face.toFinset = L ∪ R)
    (hDirection : SpatialBridge.Valid (bridgeDerivativeLift ∘ lift) 1 face L R (some bridge))
    (hFace : ∀ w ∈ sites, w ∈ face ↔ value q (lift w) = value q (lift bridge.left))
    (hInput : ∀ w ∈ face, w ∈ sites) (hMax : ∀ w ∈ sites, value q (lift w) ≤ value q (lift bridge.left)) :
    ∃ r > 0, ∀ t ∈ Set.Ioo (0 : ℝ) r,
      value (bridgeRay q bridge.abscissa t) (lift bridge.left) =
        value (bridgeRay q bridge.abscissa t) (lift bridge.right) ∧
      ∀ w ∈ sites, value (bridgeRay q bridge.abscissa t) (lift w) ≤
        value (bridgeRay q bridge.abscissa t) (lift bridge.left) := by
  obtain ⟨hL, hR, hTie, hBest⟩ := hDirection
  have hRight : bridge.right ∈ face := List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union.mpr (Or.inr hR))
  have hTieRight := (hFace _ (hInput _ hRight)).mp hRight
  let other : Set V := (sites.toFinset : Set V) \ (face.toFinset : Set V)
  let good := ⋂ w ∈ other, {t : ℝ | value (bridgeRay q bridge.abscissa t) (lift w) <
    value (bridgeRay q bridge.abscissa t) (lift bridge.left)}
  have hFinite : other.Finite := (Finset.finite_toSet _).subset Set.sdiff_subset
  have hOpen : IsOpen good := by
    apply hFinite.isOpen_biInter
    intro w hw
    have hc (z : V) : Continuous (fun t => value (bridgeRay q bridge.abscissa t) (lift z)) := by
      unfold bridgeRay value
      fun_prop
    exact isOpen_lt (hc w) (hc bridge.left)
  have hZero : (0 : ℝ) ∈ good := by
    simp only [good, Set.mem_iInter, Set.mem_setOf_eq]
    intro w hw
    have hwS : w ∈ sites := List.mem_toFinset.mp hw.1
    have hLt := (hMax w hwS).lt_of_ne (fun he => hw.2 (List.mem_toFinset.mpr ((hFace w hwS).mpr he)))
    simpa [bridgeRay_value] using hLt
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen 0 hZero
  refine ⟨r, hr, fun t ht => ⟨?_, ?_⟩⟩
  · simp only [bridgeRay_value, Function.comp_apply] at hTie ⊢
    rw [hTie, hTieRight]
  · intro w hw
    by_cases hW : w ∈ face
    · simp only [bridgeRay_value]
      rw [(hFace w hw).mp hW]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBest w hW) ht.1.le)
    · have htBall : t ∈ Metric.ball (0 : ℝ) r := by
        simpa [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht.1] using ht.2
      have htGood := hBall htBall
      simp only [good, Set.mem_iInter, Set.mem_setOf_eq] at htGood
      exact (htGood w ⟨List.mem_toFinset.mpr hw, fun he => hW (List.mem_toFinset.mp he)⟩).le

end ConvexLean.AreaEnvelope
