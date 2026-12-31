import ConvexLean.RaisedPairs

/-! A linear-sized family of usable spoke pairs at each raised center. -/

namespace ConvexLean.DyadicWitnesses

noncomputable section

def unusable (k : ℕ) : Finset ℕ :=
  notRecords k (2 * 2 ^ k) ∪ largeCorrections (2 * 2 ^ k)

def rejected (k : ℕ) (distance : Choice k → ℕ) : Finset (Choice k) :=
  Finset.univ.filter fun j => distance j ∈ unusable k

def accepted (k : ℕ) : Finset (Choice k) :=
  SDiff.sdiff Finset.univ (rejected k (leftDistance k) ∪ rejected k (rightDistance k))

private theorem rejected_card (k : ℕ) {distance : Choice k → ℕ} (hInj : Function.Injective distance) :
    (rejected k distance).card ≤ (unusable k).card :=
  Finset.card_le_card_of_injOn distance (fun _ hj => (Finset.mem_filter.mp hj).2) hInj.injOn

theorem accepted_card (k : ℕ) : (2 : ℝ) ^ k / 20 ≤ ((accepted k).card : ℝ) := by
  let bad := rejected k (leftDistance k) ∪ rejected k (rightDistance k)
  have hBadN : bad.card ≤ 2 * (unusable k).card := by
    have hUnion := Finset.card_union_le (s := rejected k (leftDistance k)) (t := rejected k (rightDistance k))
    have hl := rejected_card k (left_injective k)
    have hr := rejected_card k (right_injective k)
    change bad.card ≤ _ at hUnion
    omega
  have hBadR : (bad.card : ℝ) ≤ 2 * ((unusable k).card : ℝ) := by exact_mod_cast hBadN
  have hCorrection : ((unusable k).card : ℝ) ≤ (2 : ℝ) ^ k / 256 := unusable_count_cap k
  have hBoth := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  change (accepted k).card + bad.card = (Finset.univ : Finset (Choice k)).card at hBoth
  rw [Finset.card_univ, Fintype.card_fin] at hBoth
  have hBothR : ((accepted k).card : ℝ) + (bad.card : ℝ) = ((2 ^ k / 16 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hBoth
  have hN : (2 : ℕ) ^ k ≤ 16 * (2 ^ k / 16 + 1) := by
    have h := Nat.div_add_mod (2 ^ k) 16
    have hMod := Nat.mod_lt (2 ^ k) (by decide : 0 < 16)
    omega
  have hR : (2 : ℝ) ^ k ≤ 16 * ((2 ^ k / 16 + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  linarith only [hBadR, hCorrection, hBothR, hR, show 0 ≤ (2 : ℝ) ^ k by positivity]

private theorem good_distance {k d : ℕ} (hD : d ∈ Finset.Icc 1 (2 * 2 ^ k)) (hOk : d ∉ unusable k) :
    IsRecord k d ∧ correction d ≤ 1 := by
  classical
  constructor
  · by_contra hn
    exact hOk (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hn⟩))
  · by_contra! hh
    exact hOk (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, hh⟩))

theorem accepted_distances {k : ℕ} {j : Choice k} (h : j ∈ accepted k) :
    (IsRecord k (leftDistance k j) ∧ correction (leftDistance k j) ≤ 1) ∧
    (IsRecord k (rightDistance k j) ∧ correction (rightDistance k j) ≤ 1) := by
  have hFresh := (Finset.mem_sdiff.mp h).2
  have hLeft : leftDistance k j ∉ unusable k := fun hb =>
    hFresh (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
  have hRight : rightDistance k j ∉ unusable k := fun hb =>
    hFresh (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
  exact ⟨good_distance (Finset.mem_Icc.mpr ⟨(left_bounds k j).1, left_near k j⟩) hLeft,
    good_distance (Finset.mem_Icc.mpr ⟨(right_bounds k j).1, right_near k j⟩) hRight⟩

theorem accepted_clique {v k : ℕ} (hv : v.factorization 2 = k + 6) {j : Choice k} (h : j ∈ accepted k) :
    List.Pairwise raisedTerrain.Visible [v - leftDistance k j, v, v + rightDistance k j] := by
  obtain ⟨⟨hl, _⟩, ⟨hr, _⟩⟩ := accepted_distances h
  exact matched_visible_triangle hv (left_bounds k j).1 (right_bounds k j).1
    (left_near k j) (right_near k j) hl hr (pairing_turn_positive k j)

theorem accepted_forbidden_exchange {v k : ℕ} (hv : v.factorization 2 = k + 6)
    {i j : Choice k} (hi : i ∈ accepted k) (hj : j ∈ accepted k) (h : i < j) :
    orient (raisedPoint (v - leftDistance k i)) (raisedPoint v) (raisedPoint (v + rightDistance k j)) < 0 :=
  exchanged_triangle_clockwise hv (left_bounds k i).1 (right_bounds k j).1 (left_near k i) (right_near k j)
    (exchanged_pair_turn_negative h (accepted_distances hi).1.2 (accepted_distances hj).2.2)

end
end ConvexLean.DyadicWitnesses
