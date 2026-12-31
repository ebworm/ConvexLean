import ConvexLean.AreaBridgeTiedBudget

/-! The small tied events consume child ordinate caps. All larger events
share the linear exposed-edge budget, so both the event count and the
sum of the face sizes are linear. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

theorem upperChargedFinsetBudget (times caps : Finset ℝ) (volume : ℝ → Nat) (bound : Nat)
    (hCharge : ∀ y ∈ times, y ∈ caps ∨ 3 ≤ volume y)
    (hLarge : (∑ y ∈ times.filter (fun y => 3 ≤ volume y), volume y) ≤ 3 * bound) :
    times.card ≤ caps.card + bound ∧ (∑ y ∈ times, volume y) ≤ 2 * caps.card + 3 * bound := by
  let large := times.filter (fun y => 3 ≤ volume y)
  let small := times.filter (fun y => ¬ 3 ≤ volume y)
  change (∑ y ∈ large, volume y) ≤ 3 * bound at hLarge
  have hLargeCount : 3 * large.card ≤ ∑ y ∈ large, volume y := by
    calc
      _ = ∑ _ ∈ large, 3 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
  have hSmallSub : small ⊆ caps := fun y hy => (hCharge y (Finset.mem_filter.mp hy).1).resolve_right (Finset.mem_filter.mp hy).2
  have hSmallCount := Finset.card_le_card hSmallSub
  have hSmall : (∑ y ∈ small, volume y) ≤ 2 * caps.card := by
    calc
      _ ≤ ∑ _ ∈ small, 2 := Finset.sum_le_sum fun y hy => by
        have h := (Finset.mem_filter.mp hy).2
        omega
      _ = 2 * small.card := by simp [Nat.mul_comm]
      _ ≤ _ := by omega
  have hUnion : small ∪ large = times := by
    ext y
    simp only [small, large, Finset.mem_union, Finset.mem_filter]
    tauto
  have hDisjoint : Disjoint small large := Finset.disjoint_left.mpr fun _ hy hz =>
    (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
  constructor
  · rw [← hUnion, Finset.card_union_of_disjoint hDisjoint]
    omega
  · rw [← hUnion, Finset.sum_union hDisjoint]
    omega

theorem upperEventChargedBudget {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (hExtreme : Set.range lift ⊆ (convexHull ℝ (Set.range lift)).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (times caps : Finset ℝ) (query : ℝ → Point) (top : ℝ → Fin n)
    (hY : ∀ y ∈ times, (query y).2 = y)
    (hSupport : ∀ y ∈ times, ∀ w, value (query y) (lift w) ≤ value (query y) (lift (top y)))
    (face : ℝ → Finset (Fin n))
    (hFace : ∀ y ∈ times, ∀ i, i ∈ face y ↔ value (query y) (lift i) = value (query y) (lift (top y)))
    (hCharge : ∀ y ∈ times, y ∈ caps ∨ 3 ≤ (face y).card) :
    times.card ≤ caps.card + 4 * n ∧ (∑ y ∈ times, (face y).card) ≤ 2 * caps.card + 12 * n := by
  let large := times.filter (fun y => 3 ≤ (face y).card)
  have hLarge : (∑ y ∈ large, (face y).card) ≤ 12 * n :=
    bridgeTiedVolume_le lift hX hExtreme hTurn large query top
      (fun y hy => hY y (Finset.mem_filter.mp hy).1) (fun y hy => hSupport y (Finset.mem_filter.mp hy).1)
      face (fun y hy => hFace y (Finset.mem_filter.mp hy).1) (fun _ hy => (Finset.mem_filter.mp hy).2)
  simpa only [← Nat.mul_assoc] using upperChargedFinsetBudget times caps (fun y => (face y).card) (4 * n) hCharge
    (by simpa only [← Nat.mul_assoc] using hLarge)

end ConvexLean.AreaEnvelope
