import ConvexLean.CutProgram
import Mathlib.Order.Interval.Finset.Nat

/-! Relate the concrete local-index event records to the ordered graph.
    The right sibling is shifted by `side` in the graph's order. -/
namespace ConvexLean.CutSchedule

open OrderedGraph

def graphCut (side : ℕ) : OrderedGraph.Cut ℕ where
  left := Finset.range side
  right := Finset.Ico side (2 * side)
  separated x hx y hy := (Finset.mem_range.mp hx).trans_le (Finset.mem_Ico.mp hy).1

theorem graphCut_left {side x : ℕ} : x ∈ (graphCut side).left ↔ x < side := Finset.mem_range

theorem graphCut_right {side y : ℕ} : side + y ∈ (graphCut side).right ↔ y < side := by
  simp only [graphCut, Finset.mem_Ico]
  omega

theorem graphCut_right_coord {side z : ℕ} (hz : z ∈ (graphCut side).right) :
    ∃ y < side, z = side + y := by
  obtain ⟨hLo, hHi⟩ := Finset.mem_Ico.mp hz
  exact ⟨z - side, by omega, by omega⟩

theorem graphCut_interval (side : ℕ) : (graphCut side).LeftInterval := by
  intro a b z _ hb _ hz
  exact Finset.mem_range.mpr (hz.trans_lt (Finset.mem_range.mp hb))

structure Models (G : OrderedGraph ℕ) (A : Arrays) : Prop where
  first : ∀ {x y}, x < A.side → y < A.side →
    (A.f x = some y ↔ G.firstAcross (graphCut A.side) x = ((A.side + y : ℕ) : WithTop ℕ))
  last : ∀ {x y}, x < A.side → y < A.side →
    (A.g y = some x ↔ G.lastAcross (graphCut A.side) (A.side + y) = (x : WithBot ℕ))
  firstLeft : ∀ {x y}, x < A.side → y < A.side →
    (A.a y = some x ↔ (G.qualifyingLeft (graphCut A.side) (A.side + y)).min = (x : WithTop ℕ))
  lastRight : ∀ {x y}, x < A.side → y < A.side →
    (A.b x = some y ↔ (G.qualifyingRight (graphCut A.side) x).max = ((A.side + y : ℕ) : WithBot ℕ))
  internalLeft : ∀ {x z}, x < A.side → z < A.side →
    (A.r z = some x ↔ G.lastInsideLeft (graphCut A.side) z = (x : WithBot ℕ))
  internalRight : ∀ {y w}, y < A.side → w < A.side →
    (A.l w = some y ↔ G.firstInsideRight (graphCut A.side) (A.side + w) = ((A.side + y : ℕ) : WithTop ℕ))

theorem row_initial_iff {A : Arrays} {y x : ℕ} {es : List Event} :
    Operation.write y x true ∈ row A y es ↔ x ∈ keysOf .initial es := by
  constructor
  · intro h
    simp only [row, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      cases he
      exact hk
    · obtain ⟨k, _, he⟩ := List.mem_map.mp h
      cases he
    · cases hg : A.g y with
      | none => simp [hg] at h
      | some last =>
        rw [hg] at h
        obtain ⟨lo, hi, he, _, _⟩ := partition_nonempty y (last + 1) (keysOf .split es) h
        contradiction
  · intro h
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem row_change_iff {A : Arrays} {y x : ℕ} {es : List Event} :
    Operation.write y x false ∈ row A y es ↔ x ∈ keysOf .change es := by
  constructor
  · intro h
    simp only [row, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨k, _, he⟩ := List.mem_map.mp h
      cases he
    · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      cases he
      exact (squash_mem _ _).mp hk
    · cases hg : A.g y with
      | none => simp [hg] at h
      | some last =>
        rw [hg] at h
        obtain ⟨lo, hi, he, _, _⟩ := partition_nonempty y (last + 1) (keysOf .split es) h
        contradiction
  · intro h
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ((squash_mem _ _).mpr h)))

theorem row_query_iff {A : Arrays} {y lo hi : ℕ} {es : List Event} :
    Operation.query y lo hi ∈ row A y es ↔
      ∃ last, A.g y = some last ∧ Operation.query y lo hi ∈ partition y (last + 1) (keysOf .split es) := by
  constructor
  · intro h
    simp only [row, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨k, _, he⟩ := List.mem_map.mp h
      contradiction
    · obtain ⟨k, _, he⟩ := List.mem_map.mp h
      contradiction
    · cases hg : A.g y with
      | none => simp [hg] at h
      | some last => exact ⟨last, rfl, by simpa only [hg] using h⟩
  · rintro ⟨last, hg, h⟩
    exact List.mem_append_right _ (by rw [hg]; exact h)

theorem program_has_initial {A : Arrays} {x y : ℕ} (hx : x < A.side) (hy : y < A.side) (hf : A.f x = some y) :
    Operation.write y x true ∈ (program A).out := by
  apply (program_mem A).mpr
  refine ⟨hy, row_initial_iff.mpr (keysOf_mem.mpr ⟨⟨y, x, .initial⟩, ?_, rfl, rfl⟩)⟩
  exact (eventsAt_mem hy).mpr ⟨⟨x, hx, Or.inl (by simp [initial, hf, emit, hx, hy])⟩, rfl⟩

theorem program_has_change {A : Arrays} {x y : ℕ} (hy : y < A.side)
    (h : Generated A ⟨y, x, .change⟩) : Operation.write y x false ∈ (program A).out :=
  (program_mem A).mpr ⟨hy, row_change_iff.mpr (keysOf_mem.mpr
    ⟨⟨y, x, .change⟩, (eventsAt_mem hy).mpr ⟨h, rfl⟩, rfl, rfl⟩)⟩

theorem program_has_boundary {A : Arrays} {x y : ℕ} (hy : y < A.side)
    (h : Generated A ⟨y, x, .split⟩) : x ∈ keysOf .split (eventsAt A y) :=
  keysOf_mem.mpr ⟨⟨y, x, .split⟩, (eventsAt_mem hy).mpr ⟨h, rfl⟩, rfl, rfl⟩

theorem program_query_coverage {A : Arrays} {x y last : ℕ} (hy : y < A.side) (hg : A.g y = some last) :
    (∃ lo hi, Operation.query y lo hi ∈ (program A).out ∧ lo ≤ x ∧ x < hi) ↔ x ≤ last := by
  constructor
  · rintro ⟨lo, hi, hq, hL, hR⟩
    obtain ⟨last', he, h⟩ := row_query_iff.mp ((program_mem A).mp hq).2
    have he' : last' = last := Option.some.inj (he.symm.trans hg)
    subst last'
    exact Nat.le_of_lt_succ ((partition_coverage y (last + 1) x _).mp ⟨_, h, hL, hR⟩)
  · intro h
    obtain ⟨q, hq, hx⟩ := (partition_coverage y (last + 1) x (keysOf .split (eventsAt A y))).mpr (Nat.lt_succ_of_le h)
    obtain ⟨lo, hi, rfl, _, _⟩ := partition_nonempty y (last + 1) _ hq
    exact ⟨lo, hi, (program_mem A).mpr ⟨hy, row_query_iff.mpr ⟨last, hg, hq⟩⟩, hx⟩

theorem edge_of_initialized_in_query {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A) (hX : G.Capped)
    {x y first last : ℕ} (hx : x < A.side) (hy : y < A.side) (hfB : first < A.side) (hgB : last < A.side)
    (hf : A.f x = some first) (hg : A.g y = some last) :
    G.edge x (A.side + y) ↔ first ≤ y ∧ x ≤ last := by
  rw [G.cut_adj_iff hX (graphCut A.side) (graphCut_left.mpr hx) (graphCut_right.mpr hy),
    (hA.first hx hfB).mp hf, (hA.last hgB hy).mp hg, WithTop.coe_le_coe, WithBot.coe_le_coe]
  omega

theorem first_compiles {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A)
    {x y : ℕ} (hx : x < A.side) (hy : y < A.side) (he : G.edge x (A.side+y)) :
    ∃ first < A.side, A.f x = some first ∧ first ≤ y := by
  have hLe := G.firstAcross_le (graphCut_right.mpr hy) he
  have hFinite : G.firstAcross (graphCut A.side) x ≠ ⊤ := by
    intro h
    rw [h] at hLe
    exact WithTop.not_top_le_coe _ hLe
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hFinite
  obtain ⟨first, hB, rfl⟩ := graphCut_right_coord (G.firstAcross_mem hz.symm).1
  have hF := (hA.first hx hB).mpr hz.symm
  rw [← hz, WithTop.coe_le_coe] at hLe
  exact ⟨first, hB, hF, by omega⟩

theorem last_compiles {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A)
    {x y : ℕ} (hx : x < A.side) (hy : y < A.side) (he : G.edge x (A.side+y)) :
    ∃ last < A.side, A.g y = some last ∧ x ≤ last := by
  have hLe := G.le_lastAcross (graphCut_left.mpr hx) he
  have hFinite : G.lastAcross (graphCut A.side) (A.side+y) ≠ ⊥ := by
    intro h
    rw [h] at hLe
    exact WithBot.not_coe_le_bot _ hLe
  obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp hFinite
  have hzB := graphCut_left.mp (G.lastAcross_mem hz.symm).1
  have hg := (hA.last hzB hy).mpr hz.symm
  rw [← hz, WithBot.coe_le_coe] at hLe
  exact ⟨z, hzB, hg, hLe⟩

theorem emitted_separator {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A) {x y₁ y₂ : ℕ}
    (hx : x < A.side) (hy₁₂ : y₁ < y₂) (hy₂ : y₂ < A.side) (hEdge : G.edge x (A.side + y₁))
    {p : ChangePosition ℕ} (hChange : G.ColumnChange (graphCut A.side) x p)
    (hSep : p.separates (A.side + y₁) (A.side + y₂)) :
    ∃ y, y₁ < y ∧ y ≤ y₂ ∧ Operation.write y x false ∈ (program A).out := by
  have hy₁ := hy₁₂.trans hy₂
  cases hChange with
  | @internal z f hz hzx hr hF hf =>
    obtain ⟨y, hy, rfl⟩ := graphCut_right_coord (G.firstAcross_mem hf).1
    obtain ⟨first, hB, hfx, _⟩ := first_compiles hA hx hy₁ hEdge
    have hlt : first < y := by
      rw [(hA.first hx hB).mp hfx, WithTop.coe_lt_coe] at hF
      omega
    have hz' := graphCut_left.mp hz
    have hR := (hA.internalLeft hx hz').mpr hr
    have hZ := (hA.first hz' hy).mpr hf
    have hC : c1 A z = some ⟨y, x, .change⟩ := by
      simp [c1, hR, hZ, hfx, hzx, hlt, emit, hy, hx]
    change A.side + y₁ < A.side + y ∧ A.side + y ≤ A.side + y₂ at hSep
    exact ⟨y, by omega, by omega, program_has_change hy ⟨z, hz', Or.inr (Or.inl hC)⟩⟩
  | @next z hz _ hMin =>
    change A.side + y₁ ≤ z ∧ z < A.side + y₂ at hSep
    have he : (G.qualifyingLeft (graphCut A.side) (A.side + y₁)).min = (x : WithTop ℕ) := by
      apply le_antisymm
      · exact Finset.min_le (G.mem_qualifyingLeft.mpr ⟨graphCut_left.mpr hx,
          G.firstAcross_le (graphCut_right.mpr hy₁) hEdge⟩)
      · simpa only [hMin] using G.qualifyingLeft_min_antitone
          (cut := graphCut A.side) hSep.1
    have ha := (hA.firstLeft hx hy₁).mpr he
    obtain ⟨last, _, hg, _⟩ := last_compiles hA hx hy₁ hEdge
    have hy : y₁ + 1 < A.side := (Nat.succ_le_of_lt hy₁₂).trans_lt hy₂
    have hC : c2 A y₁ = some ⟨y₁+1, x, .change⟩ := by simp [c2, ha, hg, emit, hx, hy]
    exact ⟨y₁ + 1, Nat.lt_succ_self _, Nat.succ_le_of_lt hy₁₂,
      program_has_change hy ⟨y₁, hy₁, Or.inr (Or.inr (Or.inl hC))⟩⟩

theorem concrete_same_column {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A) (hX : G.Capped)
    {x y₁ y₂ : ℕ} (hx : x < A.side) (hy₁₂ : y₁ < y₂) (hy₂ : y₂ < A.side)
    (he₁ : G.edge x (A.side + y₁)) (he₂ : G.edge x (A.side + y₂))
    (hNo : ∀ y, y₁ < y → y ≤ y₂ → Operation.write y x false ∉ (program A).out) :
    G.SameColumn x (A.side + y₁) (A.side + y₂) := by
  by_contra hn
  obtain ⟨p, hP, hSep⟩ := G.separate_columns hX _ (graphCut_interval A.side)
    (graphCut_left.mpr hx) (graphCut_right.mpr (hy₁₂.trans hy₂)) (graphCut_right.mpr hy₂)
    he₁ he₂ (by omega) hn
  obtain ⟨y, hy₁, hy₂, hy⟩ := emitted_separator hA hx hy₁₂ hy₂ he₁ hP hSep
  exact hNo y hy₁ hy₂ hy

private theorem graphCut_reverse_interval (side : ℕ) : (graphCut side).reverse.LeftInterval := by
  intro a b z ha hb haz hzb
  have ha' := Finset.mem_Ico.mp (show OrderDual.ofDual a ∈ Finset.Ico side (2 * side) from ha)
  have hb' := Finset.mem_Ico.mp (show OrderDual.ofDual b ∈ Finset.Ico side (2 * side) from hb)
  change (OrderDual.ofDual z : ℕ) ≤ (OrderDual.ofDual a : ℕ) at haz
  change (OrderDual.ofDual b : ℕ) ≤ (OrderDual.ofDual z : ℕ) at hzb
  exact (show (OrderDual.ofDual z : ℕ) ∈ Finset.Ico side (2 * side) from
    Finset.mem_Ico.mpr ⟨hb'.1.trans hzb, haz.trans_lt ha'.2⟩)

theorem reverse_first_last {V : Type*} [LinearOrder V] (G : OrderedGraph V) (cut : OrderedGraph.Cut V) {x y : V}
    (h : G.reverse.firstAcross cut.reverse (OrderDual.toDual y) =
      ((OrderDual.toDual x : Vᵒᵈ) : WithTop Vᵒᵈ)) :
    G.lastAcross cut y = (x : WithBot V) := by
  obtain ⟨hx, he⟩ := G.reverse.firstAcross_mem h
  apply le_antisymm _ (G.le_lastAcross hx he)
  apply Finset.max_le
  intro z hz
  have hz' := G.mem_leftNeighbors.mp hz
  have hZ := G.reverse.firstAcross_le (cut := cut.reverse) (x := OrderDual.toDual y) (y := OrderDual.toDual z) hz'.1 hz'.2
  rw [h, WithTop.coe_le_coe] at hZ
  exact WithBot.coe_le_coe.mpr hZ

theorem reverse_internal {V : Type*} [LinearOrder V] (G : OrderedGraph V) (cut : OrderedGraph.Cut V) {y w : V}
    (h : G.reverse.lastInsideLeft cut.reverse (OrderDual.toDual w) =
      ((OrderDual.toDual y : Vᵒᵈ) : WithBot Vᵒᵈ)) :
    G.firstInsideRight cut w = (y : WithTop V) := by
  classical
  obtain ⟨hy, he⟩ := G.reverse.lastInsideLeft_mem h
  have hMem : y ∈ cut.right.filter (G.edge · w) := Finset.mem_filter.mpr ⟨hy, he⟩
  change (cut.right.filter (G.edge · w)).min = (y : WithTop V)
  apply le_antisymm (Finset.min_le hMem)
  apply Finset.le_min
  intro z hz
  obtain ⟨hz, hzE⟩ := Finset.mem_filter.mp hz
  have hZ := G.reverse.le_lastInsideLeft (cut := cut.reverse) (z := OrderDual.toDual w) (r := OrderDual.toDual z) hz hzE
  rw [h, WithBot.coe_le_coe] at hZ
  exact WithTop.coe_le_coe.mpr hZ

theorem reverse_qualifying {V : Type*} [LinearOrder V] (G : OrderedGraph V) (cut : OrderedGraph.Cut V) {x y : V}
    (h : (G.reverse.qualifyingLeft cut.reverse (OrderDual.toDual x)).min =
      ((OrderDual.toDual y : Vᵒᵈ) : WithTop Vᵒᵈ)) :
    (G.qualifyingRight cut x).max = (y : WithBot V) := by
  have he {z : V} : G.reverse.firstAcross cut.reverse (OrderDual.toDual z) ≤
      ((OrderDual.toDual x : Vᵒᵈ) : WithTop Vᵒᵈ) ↔ (x : WithBot V) ≤ G.lastAcross cut z := by
    by_cases hTop : G.reverse.firstAcross cut.reverse (OrderDual.toDual z) = ⊤
    · have hBot : G.lastAcross cut z = ⊥ := by
        by_contra hBot
        obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hBot
        obtain ⟨hL, hE⟩ := G.lastAcross_mem ha.symm
        have hLe := G.reverse.firstAcross_le (cut := cut.reverse) (x := OrderDual.toDual z) (y := OrderDual.toDual a) hL hE
        rw [hTop] at hLe
        exact WithTop.not_top_le_coe _ hLe
      simp [hTop, hBot]
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hTop
      have hG := reverse_first_last G cut (x := OrderDual.ofDual a) (y := z) ha.symm
      rw [← ha, hG, WithTop.coe_le_coe, WithBot.coe_le_coe]
      rfl
  have hy := G.reverse.mem_qualifyingLeft.mp (Finset.mem_of_min h)
  refine le_antisymm (Finset.max_le ?_) (Finset.le_max (G.mem_qualifyingRight.mpr ⟨hy.1, he.mp hy.2⟩))
  intro z hz
  obtain ⟨hzR, hzG⟩ := G.mem_qualifyingRight.mp hz
  have hZ := Finset.min_le ((G.reverse.mem_qualifyingLeft (cut := cut.reverse) (a := OrderDual.toDual z)
    (y := OrderDual.toDual x)).mpr ⟨hzR, he.mpr hzG⟩)
  rw [h, WithTop.coe_le_coe] at hZ
  exact WithBot.coe_le_coe.mpr hZ

theorem emitted_row_boundary {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A)
    {y x₁ x₂ : ℕ} (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < A.side) (hy : y < A.side)
    (he₂ : G.edge x₂ (A.side + y)) {p : ChangePosition ℕᵒᵈ}
    (hChange : G.RowSplit (graphCut A.side) (A.side + y) p)
    (hSep : p.separates (OrderDual.toDual x₂) (OrderDual.toDual x₁)) :
    ∃ b, x₁ < b ∧ b ≤ x₂ ∧ b ∈ keysOf .split (eventsAt A y) := by
  change G.reverse.ColumnChange (graphCut A.side).reverse (OrderDual.toDual (A.side + y)) p at hChange
  cases hChange with
  | @internal w x hw hwy hInt hMax hF =>
    obtain ⟨w', hw', heW⟩ := graphCut_right_coord (show OrderDual.ofDual w ∈ (graphCut A.side).right from hw)
    have hW : w = OrderDual.toDual (A.side + w') := heW
    subst w
    have hYw : y < w' := by change A.side + y < A.side + w' at hwy; omega
    let x' : ℕ := OrderDual.ofDual x
    have hG := reverse_first_last G (graphCut A.side) (x := x') (y := A.side + w') hF
    have hx' := graphCut_left.mp (G.lastAcross_mem hG).1
    have hGw := (hA.last hx' hw').mpr hG
    have hL := (hA.internalRight hy hw').mpr (reverse_internal G _ hInt)
    obtain ⟨last, hB, hGy, _⟩ := last_compiles hA hx₂ hy he₂
    have hRev : G.reverse.firstAcross (graphCut A.side).reverse (OrderDual.toDual (A.side + y)) =
        ((OrderDual.toDual last : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
      have hOrig := (hA.last hB hy).mp hGy
      obtain ⟨hL', hEdge⟩ := G.lastAcross_mem hOrig
      apply le_antisymm (G.reverse.firstAcross_le hL' hEdge)
      apply Finset.le_min
      intro a ha
      obtain ⟨haL, haE⟩ := G.reverse.mem_rightNeighbors.mp ha
      have hLe := G.le_lastAcross (x := OrderDual.ofDual a) haL haE
      change ((OrderDual.ofDual a : ℕ) : WithBot ℕ) ≤ G.lastAcross (graphCut A.side) (A.side+y) at hLe
      rw [hOrig, WithBot.coe_le_coe] at hLe
      exact WithTop.coe_le_coe.mpr hLe
    have hLt : x' < last := by
      rw [hRev, WithTop.coe_lt_coe] at hMax
      exact hMax
    change x' < x₂ ∧ x₁ ≤ x' at hSep
    have hb : x' + 1 < A.side := by omega
    have hS : s1 A w' = some ⟨y, x'+1, .split⟩ := by
      simp [s1, hL, hGw, hGy, hYw, hLt, emit, hy, hb]
    exact ⟨x' + 1, by omega, by omega, program_has_boundary hy ⟨w', hw', Or.inr (Or.inr (Or.inr (Or.inl hS)))⟩⟩
  | @next z hz _ hMin =>
    change OrderDual.ofDual z ≤ x₂ ∧ x₁ < OrderDual.ofDual z at hSep
    have hMax := reverse_qualifying G (graphCut A.side) (x := OrderDual.ofDual z) (y := A.side+y) hMin
    have hQ : (G.qualifyingRight (graphCut A.side) x₂).max = ((A.side+y : ℕ) : WithBot ℕ) := by
      apply le_antisymm
      · simpa only [hMax] using G.qualifyingRight_max_antitone (cut := graphCut A.side) hSep.1
      · exact Finset.le_max (G.mem_qualifyingRight.mpr ⟨graphCut_right.mpr hy,
          G.le_lastAcross (graphCut_left.mpr hx₂) he₂⟩)
    have hB := (hA.lastRight hx₂ hy).mpr hQ
    obtain ⟨first, _, hf, _⟩ := first_compiles hA hx₂ hy he₂
    obtain ⟨last, _, hg, hLe⟩ := last_compiles hA hx₂ hy he₂
    have hxPos : 0 < x₂ := by omega
    have hS : s2 A x₂ = some ⟨y, x₂, .split⟩ := by simp [s2, hf, hB, hg, hxPos, hLe, emit, hy, hx₂]
    exact ⟨x₂, hx₁₂, le_rfl, program_has_boundary hy ⟨x₂, hx₂, Or.inr (Or.inr (Or.inr (Or.inr hS)))⟩⟩

theorem concrete_same_row {G : OrderedGraph ℕ} {A : Arrays} (hA : Models G A) (hX : G.Capped)
    {y x₁ x₂ lo hi : ℕ} (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < A.side) (hy : y < A.side)
    (he₁ : G.edge x₁ (A.side + y)) (he₂ : G.edge x₂ (A.side + y)) (hLo : lo ≤ x₁) (hHi : x₂ < hi)
    (hQuery : Operation.query y lo hi ∈ (program A).out) : G.SameRow (A.side + y) x₁ x₂ := by
  by_contra hn
  obtain ⟨p, hP, hSep⟩ := G.separate_rows hX _ (graphCut_reverse_interval A.side) (graphCut_right.mpr hy)
    (graphCut_left.mpr (hx₁₂.trans hx₂)) (graphCut_left.mpr hx₂) he₁ he₂ hx₁₂ hn
  obtain ⟨b, hL, hH, hB⟩ := emitted_row_boundary hA hx₁₂ hx₂ hy he₂ hP hSep
  obtain ⟨last, _, hQ⟩ := row_query_iff.mp ((program_mem A).mp hQuery).2
  obtain ⟨l, r, hEq, _, hBound⟩ := partition_nonempty y (last + 1) _ hQ
  cases hEq
  have hSorted : (keysOf .split (eventsAt A y)).Pairwise (· ≥ ·) := keysOf_order hy .split
  have hb0 : 0 < b := by omega
  have hbS : b ≤ last + 1 := by omega
  rcases partition_respects_boundary y (last + 1) hSorted hB hb0 hbS hQ with h | h <;> omega

end ConvexLean.CutSchedule
