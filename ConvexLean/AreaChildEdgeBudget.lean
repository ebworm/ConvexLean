import ConvexLean.AreaBridgeEventCharge

/-! Transfer the planar edge bound to a child block, retaining the
original indices used by the bridge sweep. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

theorem upperChildEdge_card_le {n : Nat} (lift : Fin n → Lift) (hX : Function.Injective fun i => (lift i).1.1)
    (block : Finset (Fin n)) (edges : Finset (Fin n × Fin n))
    (hEnds : ∀ e ∈ edges, e.1 ∈ block ∧ e.2 ∈ block)
    (hRight : ∀ e ∈ edges, (lift e.1).1.1 < (lift e.2).1.1)
    (hEdge : ∀ e ∈ edges, UpperHullEdge (lift '' (block : Set (Fin n))) (lift e.1) (lift e.2)) :
    edges.card ≤ 3 * block.card := by
  let rank : ↥block ≃ Fin block.card := Fintype.equivFinOfCardEq (Fintype.card_coe block)
  let localLift (i : Fin block.card) := lift (rank.symm i).val
  let remap (e : ↥edges) : Fin block.card × Fin block.card :=
    (rank ⟨e.val.1, (hEnds e.val e.property).1⟩, rank ⟨e.val.2, (hEnds e.val e.property).2⟩)
  let localEdges := edges.attach.image remap
  have hInject : Function.Injective remap := by
    intro e f h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (rank.injective (congrArg Prod.fst h)))
      (congrArg Subtype.val (rank.injective (congrArg Prod.snd h))))
  have hLocalX : Function.Injective fun i => (localLift i).1.1 := fun _ _ h =>
    rank.symm.injective (Subtype.ext (hX h))
  have hRange : Set.range localLift = lift '' (block : Set (Fin n)) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(rank.symm i).val, (rank.symm i).property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨rank ⟨i, hi⟩, by simp [localLift]⟩
  have hMap (e : ↥edges) : localLift (remap e).1 = lift e.val.1 ∧ localLift (remap e).2 = lift e.val.2 := by
    simp [localLift, remap]
  have hCount : localEdges.card ≤ 3 * block.card := by
    apply upperHullEdge_card_le localLift hLocalX localEdges
    · intro e he
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
      rw [(hMap f).1, (hMap f).2]
      exact hRight f.val f.property
    · intro e he
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
      rw [hRange, (hMap f).1, (hMap f).2]
      exact hEdge f.val f.property
  simpa only [localEdges, Finset.card_image_of_injective _ hInject, Finset.card_attach] using hCount

theorem bridgeEventTotal_edgeCharge_of_card {n : Nat} (lift : Fin n → Lift)
    (edges : Finset (Fin n × Fin n)) (bound : Nat) (hCard : edges.card ≤ bound)
    (hX : ∀ e ∈ edges, (lift e.1).1.1 ≠ (lift e.2).1.1)
    (hTurn : ∀ e ∈ edges, ∀ w ∈ Set.range lift, w ≠ lift e.1 → w ≠ lift e.2 → orient (lift e.1).1 (lift e.2).1 w.1 ≠ 0)
    (times : Finset ℝ) (active : ℝ → Finset (Fin n × Fin n))
    (hSubset : ∀ y ∈ times, active y ⊆ edges)
    (hEvent : ∀ y ∈ times, ∀ e ∈ active y, BridgeActive (Set.range lift) (lift e.1) (lift e.2) y ∧
      ∃ w ∈ Set.range lift, w ≠ lift e.1 ∧ w ≠ lift e.2 ∧
        value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) w =
          value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) (lift e.1)) :
    (∑ y ∈ times, (active y).card) ≤ 2 * bound := by
  have hEach (e : Fin n × Fin n) (he : e ∈ edges) : (times.filter fun y => e ∈ active y).card ≤ 2 := by
    apply bridgeEdge_event_ordinates_le_two (Set.range lift) (lift e.1) (lift e.2) _ (hX e he) (hTurn e he)
    intro y hy
    obtain ⟨hy', hyEdge⟩ := Finset.mem_filter.mp hy
    exact hEvent y hy' e hyEdge
  have hCount : (∑ y ∈ times, (active y).card) = ∑ e ∈ edges, (times.filter fun y => e ∈ active y).card := by
    calc
      _ = ∑ y ∈ times, ∑ e ∈ edges, (if e ∈ active y then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro y hy
        have hFilter : edges.filter (fun e => e ∈ active y) = active y := by
          ext e
          exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hSubset y hy h, h⟩⟩
        rw [← Finset.sum_filter, hFilter]
        simp
      _ = ∑ e ∈ edges, ∑ y ∈ times, (if e ∈ active y then 1 else 0) := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.sum_filter]
        simp
  rw [hCount]
  calc
    _ ≤ ∑ _ ∈ edges, 2 := Finset.sum_le_sum hEach
    _ = 2 * edges.card := by simp [Nat.mul_comm]
    _ ≤ _ := by omega

end ConvexLean.AreaEnvelope
