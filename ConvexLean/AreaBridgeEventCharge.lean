import ConvexLean.AreaBridgeActiveSet

/-! A multi-site event can occur at either endpoint of an exposed edge's
bridge interval. Charging each event face through its edges bounds the
total size of the faces along the merge. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

theorem bridgeEdge_event_ordinates_le_two (sites : Set Lift) (u v : Lift) (times : Finset ℝ)
    (hX : u.1.1 ≠ v.1.1) (hTurn : ∀ w ∈ sites, w ≠ u → w ≠ v → orient u.1 v.1 w.1 ≠ 0)
    (hEvent : ∀ y ∈ times, BridgeActive sites u v y ∧
      ∃ w ∈ sites, w ≠ u ∧ w ≠ v ∧
        value ((bridgeLine u v).eval y, y) w = value ((bridgeLine u v).eval y, y) u) : times.card ≤ 2 := by
  by_contra! hBig
  have hNonempty : times.Nonempty := Finset.card_pos.mp (by omega)
  let lo := times.min' hNonempty
  let hi := times.max' hNonempty
  have hlo : lo ∈ times := Finset.min'_mem _ _
  have hhi : hi ∈ times := Finset.max'_mem _ _
  have hSome : ∃ y ∈ times, y ∉ ({lo, hi} : Finset ℝ) := by
    by_contra! hSubset
    exact hBig.not_ge ((Finset.card_le_card (show times ⊆ {lo, hi} from hSubset)).trans Finset.card_le_two)
  obtain ⟨y, hy, hOther⟩ := hSome
  have hyNe : y ≠ lo ∧ y ≠ hi := by simpa using hOther
  have hIn : y ∈ Set.Ioo lo hi :=
    ⟨lt_of_le_of_ne (Finset.min'_le _ _ hy) hyNe.1.symm, lt_of_le_of_ne (Finset.le_max' _ _ hy) hyNe.2⟩
  obtain ⟨w, hw, hwu, hwv, hEq⟩ := (hEvent y hy).2
  have hStrict := bridgeActive_strict_at_interior hX (hEvent lo hlo).1 (hEvent hi hhi).1 hIn hTurn w hw
  exact hwv ((hStrict.2.mp hEq).resolve_left hwu)

theorem bridgeEventTotal_edgeBudget {n : Nat} (lift : Fin n → Lift)
    (hX : Function.Injective fun i => (lift i).1.1) (edges : Finset (Fin n × Fin n))
    (hOrder : ∀ e ∈ edges, (lift e.1).1.1 < (lift e.2).1.1)
    (hUpper : ∀ e ∈ edges, UpperHullEdge (Set.range lift) (lift e.1) (lift e.2))
    (hTurn : ∀ e ∈ edges, ∀ w ∈ Set.range lift, w ≠ lift e.1 → w ≠ lift e.2 → orient (lift e.1).1 (lift e.2).1 w.1 ≠ 0)
    (times : Finset ℝ) (active : ℝ → Finset (Fin n × Fin n))
    (hSubset : ∀ y ∈ times, active y ⊆ edges)
    (hEvent : ∀ y ∈ times, ∀ e ∈ active y, BridgeActive (Set.range lift) (lift e.1) (lift e.2) y ∧
      ∃ w ∈ Set.range lift, w ≠ lift e.1 ∧ w ≠ lift e.2 ∧
        value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) w =
          value ((bridgeLine (lift e.1) (lift e.2)).eval y, y) (lift e.1)) :
    (∑ y ∈ times, (active y).card) ≤ 6 * n := by
  have hEach (e : Fin n × Fin n) (he : e ∈ edges) : (times.filter fun y => e ∈ active y).card ≤ 2 := by
    apply bridgeEdge_event_ordinates_le_two (Set.range lift) (lift e.1) (lift e.2) _
      (hOrder e he).ne (hTurn e he)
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
      _ = ∑ e ∈ edges, ∑ y ∈ times, (if e ∈ active y then 1 else 0) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.sum_filter]
        simp
  rw [hCount]
  calc
    _ ≤ ∑ _ ∈ edges, 2 := Finset.sum_le_sum hEach
    _ = 2 * edges.card := by simp [Nat.mul_comm]
    _ ≤ _ := by
      have hEdges := upperHullEdge_card_le lift hX edges hOrder hUpper
      omega

theorem bridgeEventTotal_vertexBudget {n : Nat} (times : Finset ℝ) (active : ℝ → Finset (Fin n × Fin n))
    (vertices : ℝ → Finset (Fin n))
    (hCover : ∀ y ∈ times, vertices y ⊆ (active y).image Prod.fst ∪ (active y).image Prod.snd)
    (hEdges : (∑ y ∈ times, (active y).card) ≤ 6 * n) :
    (∑ y ∈ times, (vertices y).card) ≤ 12 * n := by
  calc
    _ ≤ ∑ y ∈ times, 2 * (active y).card := by
      apply Finset.sum_le_sum
      intro y hy
      have hOne := Finset.card_le_card (hCover y hy)
      have hUnion := Finset.card_union_le ((active y).image Prod.fst) ((active y).image Prod.snd)
      have hFst : ((active y).image Prod.fst).card ≤ (active y).card := Finset.card_image_le
      have hSnd : ((active y).image Prod.snd).card ≤ (active y).card := Finset.card_image_le
      omega
    _ = 2 * ∑ y ∈ times, (active y).card := by rw [Finset.mul_sum]
    _ ≤ _ := by omega

end ConvexLean.AreaEnvelope
