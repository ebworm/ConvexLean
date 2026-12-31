import ConvexLean.CellGroupCharge

/-! Chronological monotone traces for the individual event rules. -/
namespace ConvexLean.OccupiedCells

open scoped BigOperators

/-- Replacing positions by their event times retains original global
    times. Within one position events take the stated key tie order. -/
def TieOrder (increasing : Bool) (time : Mark → ℕ) : Prop :=
  ∀ a b : Mark, a.1 ≤ b.1 → (if increasing then a.2 ≤ b.2 else b.2 ≤ a.2) → time a ≤ time b

def retime (time : Mark → ℕ) (marks : List Mark) : List Mark :=
  marks.map fun a => (time a, a.2)

theorem retime_monotone {increasing : Bool} {time : Mark → ℕ} {marks : List Mark}
    (hTie : TieOrder increasing time) (hOrder : Monotone increasing marks) :
    Monotone increasing (retime time marks) := by
  unfold Monotone retime
  rw [List.pairwise_map]
  exact hOrder.imp (fun h => ⟨hTie _ _ h.1 h.2, h.2⟩)

theorem initialization_and_C1 {α : Type*} {xs : List α} (source first internal : α → ℕ)
    (h : xs.Pairwise fun a b => source a ≤ source b ∧ first a ≤ first b ∧ internal b ≤ internal a) :
    Monotone true (xs.map fun z => (first z, source z)) ∧
      Monotone false (xs.map fun z => (first z, internal z)) := by
  simp only [Monotone, List.pairwise_map]
  exact ⟨h.imp (fun hx => ⟨hx.2.1, hx.1⟩), h.imp (fun hx => ⟨hx.2.1, hx.2.2⟩)⟩

theorem right_endpoints {α : Type*} {xs : List α} (source last : α → ℕ)
    (h : xs.Pairwise fun a b => source a ≤ source b ∧ last a ≤ last b) :
    Monotone true (xs.map fun z => (source z, last z)) := by
  simpa only [Monotone, List.pairwise_map, Bool.true_eq, ite_true] using h

theorem S1_endpoints {α : Type*} {xs : List α} (internal last : α → ℕ)
    (h : xs.Pairwise fun a b => internal b ≤ internal a ∧ last a ≤ last b) (offset : ℕ) :
    Monotone false (xs.reverse.map fun z => (internal z, last z + offset)) := by
  unfold Monotone
  rw [List.pairwise_map, List.pairwise_reverse]
  exact h.imp (fun hx => ⟨hx.1, Nat.add_le_add_right hx.2 offset⟩)

theorem C2_marks {α : Type*} {xs : List α} (source least : α → ℕ)
    (h : xs.Pairwise fun a b => source a ≤ source b ∧ least b ≤ least a) :
    Monotone false (xs.map fun z => (source z + 1, least z)) := by
  unfold Monotone
  rw [List.pairwise_map]
  exact h.imp (fun hx => ⟨Nat.succ_le_succ hx.1, hx.2⟩)

theorem S2_endpoints {α : Type*} {xs : List α} (source greatest : α → ℕ)
    (h : xs.Pairwise fun a b => source a ≤ source b ∧ greatest b ≤ greatest a) (drop : ℕ) :
    Monotone false (xs.reverse.map fun z => (greatest z, source z - drop)) := by
  unfold Monotone
  rw [List.pairwise_map, List.pairwise_reverse]
  exact h.imp (fun hx => ⟨hx.2, Nat.sub_le_sub_right hx.1 drop⟩)

theorem fixed_endpoint {α : Type*} {xs : List α} (source : α → ℕ) (key : ℕ)
    (h : xs.Pairwise fun a b => source a ≤ source b) :
    Monotone true (xs.map fun z => (source z, key)) := by
  unfold Monotone
  rw [List.pairwise_map]
  exact h.imp (fun hx => ⟨hx, le_rfl⟩)

/-- The grouped cut bound expressed directly as a sum over active
    vertices and their reaches. The scheduler supplies the cover of its
    original-time marks by the rule-specific traces. -/
theorem active_vertex_grid_bound {U : Type*} (H c e : ℕ) (active : Finset U) (reach pos : U → ℕ)
    (traces : ℕ → ℕ → Fin c → List Mark) (extra : Fin e → List Mark) (whole : List Mark)
    (hCard : active.card ≤ 2 ^ H) (hPos : ∀ u ∈ active, pos u < 2 ^ H)
    (hTrace : ∀ h j i, j < 2 ^ h → (traces h j i).length ≤ (blockMembers H h j active reach pos).card ∧
      Inside (2 ^ H) (traces h j i) ∧ ∃ dir, Monotone dir (traces h j i))
    (hExtra : ∀ i, (extra i).length ≤ 2 ^ H ∧ Inside (2 ^ H) (extra i) ∧ ∃ dir, Monotone dir (extra i))
    (hCover : ∀ x ∈ whole, (∃ h ≤ H, ∃ j < 2 ^ h, ∃ i, x ∈ traces h j i) ∨ ∃ i, x ∈ extra i) :
    total H whole ≤ c * ((∑ u ∈ active, (3 + 2 * spanClass H (reach u))) + 4 * 2 ^ H) +
      e * (3 * 2 ^ H) := by
  let groups := fun h => (Finset.range (2 ^ h)).image fun j => (h, j)
  let size := fun g : ℕ × ℕ => (blockMembers H g.1 g.2 active reach pos).card
  have hGroup : ∀ h, (groups h).card ≤ 2 ^ h := by
    intro h
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  have hCount (g : ℕ × ℕ) : size g ≤ 2 ^ H :=
    (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans hCard
  have hT (h : ℕ) (g : ℕ × ℕ) (i : Fin c) (hg : g ∈ groups h) :
      size g ≤ 2 ^ H ∧ (traces h g.2 i).length ≤ size g ∧
        Inside (2 ^ H) (traces h g.2 i) ∧ ∃ dir, Monotone dir (traces h g.2 i) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨hCount _, hTrace h j i (Finset.mem_range.mp hj)⟩
  have hCov : ∀ x ∈ whole, (∃ h ≤ H, ∃ g ∈ groups h, ∃ i, x ∈ traces h g.2 i) ∨ ∃ i, x ∈ extra i := by
    intro x hx
    rcases hCover x hx with ⟨h, hh, j, hj, i, hi⟩ | he
    · exact Or.inl ⟨h, hh, (h,j), Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, i, hi⟩
    · exact Or.inr he
  have hBound := cut_total_le H c e groups size (fun h g => traces h g.2) extra whole hGroup hT hExtra hCov
  have hEach (h : ℕ) : (∑ g ∈ groups h, (3 + 2 * h) * size g) =
      ∑ j ∈ Finset.range (2 ^ h), (3 + 2 * h) * (blockMembers H h j active reach pos).card := by
    change (∑ g ∈ (Finset.range (2 ^ h)).image (fun j => (h,j)), (3 + 2 * h) * size g) = _
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact congrArg Prod.snd hij
  simp only [hEach, group_charge_eq_vertices H active reach pos hPos] at hBound
  exact hBound

end ConvexLean.OccupiedCells

namespace ConvexLean.OrderedGraph

open OccupiedCells

theorem left_group_traces (G : OrderedGraph ℕ) (hX : G.Capped) (cut : Cut ℕ)
    (H h j : ℕ) {xs : List ℕ} (first internal : ℕ → ℕ) (hSorted : xs.Pairwise (· < ·))
    (hGroup : ∀ z ∈ xs, z / blockWidth H h = j ∧ spanClass H (max 1 (internal z - z)) = h)
    (hReach : ∀ z ∈ xs, max 1 (internal z - z) ≤ 2 ^ H)
    (hFirst : ∀ z ∈ xs, G.firstAcross cut z = (first z : WithTop ℕ))
    (hInternal : ∀ z ∈ xs, z < internal z → G.lastInsideLeft cut z = (internal z : WithBot ℕ)) :
    Monotone true (xs.map fun z => (first z, z)) ∧ Monotone false (xs.map fun z => (first z, internal z)) := by
  apply initialization_and_C1 id first internal
  rw [List.pairwise_iff_getElem]
  intro i j' hi hj hij
  let z := xs[i]
  let z' := xs[j']
  have hz : z ∈ xs := List.getElem_mem hi
  have hz' : z' ∈ xs := List.getElem_mem hj
  have hlt : z < z' := List.pairwise_iff_getElem.mp hSorted i j' hi hj hij
  have hWidth := blockWidth_spanClass_le (H := H) (by omega : 0 < max 1 (internal z - z)) (hReach z hz)
  rw [(hGroup z hz).2] at hWidth
  have hr : z' < internal z := same_dyadic_block_lt_reach hlt (Nat.pow_pos (by decide))
    ((hGroup z hz).1.trans ((hGroup z' hz').1.symm)) hWidth
  obtain ⟨hF, hR⟩ := G.left_group_order hX hlt hr (hInternal z hz (hlt.trans hr)) (hFirst z' hz')
  rw [hFirst z hz, hFirst z' hz', WithTop.coe_le_coe] at hF
  have hR' : internal z' ≤ internal z := by
    by_cases ht : z' < internal z'
    · rw [hInternal z' hz' ht, hInternal z hz (hlt.trans hr), WithBot.coe_le_coe] at hR
      exact hR
    · omega
  exact ⟨hlt.le, hF, hR'⟩

theorem right_group_traces (G : OrderedGraph ℕ) (hX : G.Capped) (cut : Cut ℕ)
    (H h j : ℕ) {xs : List ℕ} (internal last : ℕ → ℕ) (offset : ℕ) (hSorted : xs.Pairwise (· < ·))
    (hGroup : ∀ z ∈ xs, z / blockWidth H h = j ∧ spanClass H (max 1 (z - internal z)) = h)
    (hReach : ∀ z ∈ xs, max 1 (z - internal z) ≤ 2 ^ H)
    (hLast : ∀ z ∈ xs, G.lastAcross cut z = (last z : WithBot ℕ))
    (hInternal : ∀ z ∈ xs, internal z < z → G.firstInsideRight cut z = (internal z : WithTop ℕ)) :
    Monotone true (xs.map fun z => (z, last z)) ∧
      Monotone false (xs.reverse.map fun z => (internal z, last z + offset)) := by
  have hOrd : xs.Pairwise (fun a b => a ≤ b ∧ internal b ≤ internal a ∧ last a ≤ last b) := by
    rw [List.pairwise_iff_getElem]
    intro i j' hi hj hij
    let z := xs[i]
    let z' := xs[j']
    have hz : z ∈ xs := List.getElem_mem hi
    have hz' : z' ∈ xs := List.getElem_mem hj
    have hlt : z < z' := List.pairwise_iff_getElem.mp hSorted i j' hi hj hij
    have hWidth := blockWidth_spanClass_le (H := H) (by omega : 0 < max 1 (z' - internal z')) (hReach z' hz')
    rw [(hGroup z' hz').2] at hWidth
    have hl : internal z' < z := same_dyadic_block_gt_reach hlt (Nat.pow_pos (by decide))
      ((hGroup z hz).1.trans ((hGroup z' hz').1.symm)) hWidth
    obtain ⟨hG, hL⟩ := G.right_group_order_original hX hlt hl (hInternal z' hz' (hl.trans hlt)) (hLast z hz)
    rw [hLast z hz, hLast z' hz', WithBot.coe_le_coe] at hG
    have hL' : internal z' ≤ internal z := by
      by_cases ht : internal z < z
      · rw [hInternal z hz ht, hInternal z' hz' (hl.trans hlt), WithTop.coe_le_coe] at hL
        exact hL
      · omega
    exact ⟨hlt.le, hL', hG⟩
  exact ⟨right_endpoints id last (hOrd.imp fun h => ⟨h.1, h.2.2⟩),
    S1_endpoints internal last (hOrd.imp fun h => h.2) offset⟩

end ConvexLean.OrderedGraph
