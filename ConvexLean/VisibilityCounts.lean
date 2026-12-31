import ConvexLean.CutArrays
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The range-sum reduction for prescribed visible-predecessor suffixes. -/

namespace ConvexLean.OrderedGraph

open scoped BigOperators

variable {V : Type*} [LinearOrder V] (G : OrderedGraph V)

noncomputable def suffixKeys (cut : Cut V) (first y : V) : Finset V := by
  classical
  exact (G.qualifyingLeft cut y).filter fun x => first ≤ x ∧ (x : WithBot V) ≤ G.lastAcross cut y

theorem mem_suffixKeys {cut : Cut V} {first x y : V} (hX : G.Capped) (hy : y ∈ cut.right) :
    x ∈ G.suffixKeys cut first y ↔ x ∈ cut.left ∧ first ≤ x ∧ G.edge x y := by
  classical
  simp only [suffixKeys, Finset.mem_filter, mem_qualifyingLeft]
  constructor
  · rintro ⟨⟨hx, hf⟩, hFirst, hLast⟩
    exact ⟨hx, hFirst, (G.cut_adj_iff hX cut hx hy).mpr ⟨hf, hLast⟩⟩
  · rintro ⟨hx, hFirst, hEdge⟩
    exact ⟨⟨hx, G.firstAcross_le hy hEdge⟩, hFirst, G.le_lastAcross hx hEdge⟩

theorem live_keys_inserted_at_first (cut : Cut V) {x y : V} :
    x ∈ G.qualifyingLeft cut y ↔
      x ∈ cut.left ∧ ∃ v ∈ cut.right, G.firstAcross cut x = v ∧ v ≤ y := by
  constructor
  · intro h
    obtain ⟨hx, hf⟩ := G.mem_qualifyingLeft.mp h
    have hnt : G.firstAcross cut x ≠ ⊤ := fun he => WithTop.not_top_le_coe y (he ▸ hf)
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hnt
    have hLe : (v : WithTop V) ≤ y := hv ▸ hf
    exact ⟨hx, v, (G.firstAcross_mem hv.symm).1, hv.symm, WithTop.coe_le_coe.mp hLe⟩
  · rintro ⟨hx, v, _, hf, hLe⟩
    refine G.mem_qualifyingLeft.mpr ⟨hx, ?_⟩
    rw [hf]
    exact WithTop.coe_le_coe.mpr hLe

noncomputable def suffixContribution {I : Type*} (cuts : I → Cut V) (i : I) (first y : V) : Finset V := by
  classical
  exact if y ∈ (cuts i).right then G.suffixKeys (cuts i) first y else ∅

theorem suffixContribution_spec {I : Type*} (cuts : I → Cut V) (hX : G.Capped) (i : I) {first y x : V} :
    x ∈ G.suffixContribution cuts i first y ↔ y ∈ (cuts i).right ∧ x ∈ (cuts i).left ∧ first ≤ x ∧ G.edge x y := by
  classical
  by_cases hy : y ∈ (cuts i).right
  · simp [suffixContribution, hy, G.mem_suffixKeys hX hy]
  · simp [suffixContribution, hy]

noncomputable def visiblePredecessors [Fintype V] (first y : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => first ≤ x ∧ G.edge x y

theorem total_suffix_count {I : Type*} [Fintype V] [Fintype I] (cuts : I → Cut V) (hX : G.Capped)
    (uniqueCut : ∀ {a b : V}, a < b → ∃! i, a ∈ (cuts i).left ∧ b ∈ (cuts i).right) (first y : V) :
    (∑ i : I, (G.suffixContribution cuts i first y).card) =
      (G.visiblePredecessors first y).card := by
  classical
  have hDisj : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint fun i => G.suffixContribution cuts i first y := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨hyi, hxi, _, hE⟩ := (G.suffixContribution_spec cuts hX i).mp hi
    obtain ⟨hyj, hxj, _, _⟩ := (G.suffixContribution_spec cuts hX j).mp hj
    obtain ⟨k, _, hk⟩ := uniqueCut (G.edge_lt hE)
    exact hij ((hk i ⟨hxi, hyi⟩).trans (hk j ⟨hxj, hyj⟩).symm)
  rw [← Finset.card_biUnion hDisj]
  apply congrArg Finset.card
  ext x
  simp only [visiblePredecessors, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
    G.suffixContribution_spec cuts hX]
  constructor
  · rintro ⟨_, _, _, hFirst, hEdge⟩
    exact ⟨hFirst, hEdge⟩
  · rintro ⟨hFirst, hEdge⟩
    obtain ⟨i, hi, _⟩ := uniqueCut (G.edge_lt hEdge)
    exact ⟨i, hi.2, hi.1, hFirst, hEdge⟩

end ConvexLean.OrderedGraph
