import ConvexLean.CutPorts

/-! Offset-indexed cut coordinates preserve comparisons with vertices outside
    the cut while the executable event array continues to use local keys. -/
namespace ConvexLean.CutSchedule.Offset

open OrderedGraph

def cut (base side : ℕ) : OrderedGraph.Cut ℕ where
  left := Finset.Ico base (base + side)
  right := Finset.Ico (base + side) (base + side + side)
  separated x hx y hy := (Finset.mem_Ico.mp hx).2.trans_le (Finset.mem_Ico.mp hy).1

theorem left_mem {base side x : ℕ} : base + x ∈ (cut base side).left ↔ x < side := by
  simp only [cut, Finset.mem_Ico]
  omega

theorem right_mem {base side y : ℕ} : base + side + y ∈ (cut base side).right ↔ y < side := by
  simp only [cut, Finset.mem_Ico]
  omega

theorem left_coord {base side z : ℕ} (hz : z ∈ (cut base side).left) :
    ∃ x < side, z = base + x := by
  have h := Finset.mem_Ico.mp hz
  exact ⟨z - base, by omega, by omega⟩

theorem right_coord {base side z : ℕ} (hz : z ∈ (cut base side).right) :
    ∃ y < side, z = base + side + y := by
  have h := Finset.mem_Ico.mp hz
  exact ⟨z - (base + side), by omega, by omega⟩

theorem left_interval (base side : ℕ) : (cut base side).LeftInterval := by
  intro a b z ha hb haz hzb
  exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ha).1.trans haz, hzb.trans_lt (Finset.mem_Ico.mp hb).2⟩

theorem right_interval (base side : ℕ) : (cut base side).reverse.LeftInterval := by
  intro a b z ha hb haz hzb
  obtain ⟨_, hA⟩ := Finset.mem_Ico.mp
    (show OrderDual.ofDual a ∈ Finset.Ico (base+side) (base+side+side) from ha)
  obtain ⟨hB, _⟩ := Finset.mem_Ico.mp
    (show OrderDual.ofDual b ∈ Finset.Ico (base+side) (base+side+side) from hb)
  change OrderDual.ofDual z ≤ OrderDual.ofDual a at haz
  change OrderDual.ofDual b ≤ OrderDual.ofDual z at hzb
  exact (show OrderDual.ofDual z ∈ Finset.Ico (base+side) (base+side+side) from
    Finset.mem_Ico.mpr ⟨hB.trans hzb, haz.trans_lt hA⟩)

structure Models (G : OrderedGraph ℕ) (base : ℕ) (A : Arrays) : Prop where
  first : ∀ {x y}, x < A.side → y < A.side →
    (A.f x = some y ↔ G.firstAcross (cut base A.side) (base+x) = (base+A.side+y : ℕ))
  last : ∀ {x y}, x < A.side → y < A.side →
    (A.g y = some x ↔ G.lastAcross (cut base A.side) (base+A.side+y) = (base+x : ℕ))
  firstLeft : ∀ {x y}, x < A.side → y < A.side →
    (A.a y = some x ↔ (G.qualifyingLeft (cut base A.side) (base+A.side+y)).min = (base+x : ℕ))
  lastRight : ∀ {x y}, x < A.side → y < A.side →
    (A.b x = some y ↔ (G.qualifyingRight (cut base A.side) (base+x)).max = (base+A.side+y : ℕ))
  internalLeft : ∀ {x z}, x < A.side → z < A.side →
    (A.r z = some x ↔ G.lastInsideLeft (cut base A.side) (base+z) = (base+x : ℕ))
  internalRight : ∀ {y w}, y < A.side → w < A.side →
    (A.l w = some y ↔ G.firstInsideRight (cut base A.side) (base+A.side+w) = (base+A.side+y : ℕ))

theorem edge_iff {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : Models G base A) (hX : G.Capped)
    {x y first last : ℕ} (hx : x < A.side) (hy : y < A.side) (hfB : first < A.side) (hgB : last < A.side)
    (hf : A.f x = some first) (hg : A.g y = some last) :
    G.edge (base+x) (base+A.side+y) ↔ first ≤ y ∧ x ≤ last := by
  rw [G.cut_adj_iff hX (cut base A.side) (left_mem.mpr hx) (right_mem.mpr hy),
    (hA.first hx hfB).mp hf, (hA.last hgB hy).mp hg, WithTop.coe_le_coe, WithBot.coe_le_coe]
  omega

theorem first_compiles {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : Models G base A)
    {x y : ℕ} (hx : x < A.side) (hy : y < A.side) (he : G.edge (base+x) (base+A.side+y)) :
    ∃ first < A.side, A.f x = some first ∧ first ≤ y := by
  have hLe := G.firstAcross_le (cut := cut base A.side) (right_mem.mpr hy) he
  have hFinite : G.firstAcross (cut base A.side) (base+x) ≠ ⊤ := by
    intro h
    rw [h] at hLe
    exact WithTop.not_top_le_coe _ hLe
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hFinite
  obtain ⟨first, hB, rfl⟩ := right_coord (G.firstAcross_mem hz.symm).1
  have hF := (hA.first hx hB).mpr hz.symm
  rw [← hz, WithTop.coe_le_coe] at hLe
  exact ⟨first, hB, hF, by omega⟩

theorem last_compiles {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : Models G base A)
    {x y : ℕ} (hx : x < A.side) (hy : y < A.side) (he : G.edge (base+x) (base+A.side+y)) :
    ∃ last < A.side, A.g y = some last ∧ x ≤ last := by
  have hLe := G.le_lastAcross (cut := cut base A.side) (left_mem.mpr hx) he
  have hFinite : G.lastAcross (cut base A.side) (base+A.side+y) ≠ ⊥ := by
    intro h
    rw [h] at hLe
    exact WithBot.not_coe_le_bot _ hLe
  obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp hFinite
  obtain ⟨last, hB, rfl⟩ := left_coord (G.lastAcross_mem hz.symm).1
  have hG := (hA.last hB hy).mpr hz.symm
  rw [← hz, WithBot.coe_le_coe] at hLe
  exact ⟨last, hB, hG, by omega⟩

theorem emitted_separator {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : Models G base A)
    {x y₁ y₂ : ℕ} (hx : x < A.side) (hy₁₂ : y₁ < y₂) (hy₂ : y₂ < A.side)
    (he : G.edge (base+x) (base+A.side+y₁)) {p : ChangePosition ℕ}
    (hChange : G.ColumnChange (cut base A.side) (base+x) p)
    (hSep : p.separates (base+A.side+y₁) (base+A.side+y₂)) :
    ∃ y, y₁ < y ∧ y ≤ y₂ ∧ Operation.write y x false ∈ (program A).out := by
  have hy₁ := hy₁₂.trans hy₂
  cases hChange with
  | @internal z f hz hzx hr hF hf =>
    obtain ⟨y, hy, rfl⟩ := right_coord (G.firstAcross_mem hf).1
    obtain ⟨key, hK, rfl⟩ := left_coord hz
    have hKey : key < x := by omega
    obtain ⟨first, hB, hfx, _⟩ := first_compiles hA hx hy₁ he
    have hlt : first < y := by
      rw [(hA.first hx hB).mp hfx, WithTop.coe_lt_coe] at hF
      omega
    have hR := (hA.internalLeft hx hK).mpr hr
    have hZ := (hA.first hK hy).mpr hf
    have hC : c1 A key = some ⟨y, x, .change⟩ := by
      simp [c1, hR, hZ, hfx, hKey, hlt, emit, hy, hx]
    change base+A.side+y₁ < base+A.side+y ∧ base+A.side+y ≤ base+A.side+y₂ at hSep
    exact ⟨y, by omega, by omega, program_has_change hy ⟨key, hK, Or.inr (Or.inl hC)⟩⟩
  | @next z hz _ hMin =>
    change base+A.side+y₁ ≤ z ∧ z < base+A.side+y₂ at hSep
    have hArg : (G.qualifyingLeft (cut base A.side) (base+A.side+y₁)).min = (base+x : ℕ) := by
      apply le_antisymm
      · exact Finset.min_le (G.mem_qualifyingLeft.mpr ⟨left_mem.mpr hx, G.firstAcross_le (right_mem.mpr hy₁) he⟩)
      · simpa only [hMin] using G.qualifyingLeft_min_antitone (cut := cut base A.side) hSep.1
    have ha := (hA.firstLeft hx hy₁).mpr hArg
    obtain ⟨last, _, hg, _⟩ := last_compiles hA hx hy₁ he
    have hy : y₁ + 1 < A.side := (Nat.succ_le_of_lt hy₁₂).trans_lt hy₂
    have hC : c2 A y₁ = some ⟨y₁+1, x, .change⟩ := by simp [c2, ha, hg, emit, hx, hy]
    exact ⟨y₁ + 1, Nat.lt_succ_self _, Nat.succ_le_of_lt hy₁₂,
      program_has_change hy ⟨y₁, hy₁, Or.inr (Or.inr (Or.inl hC))⟩⟩

theorem concrete_same_column {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : Models G base A) (hX : G.Capped)
    {x y₁ y₂ : ℕ} (hx : x < A.side) (hy₁₂ : y₁ < y₂) (hy₂ : y₂ < A.side)
    (he₁ : G.edge (base+x) (base+A.side+y₁)) (he₂ : G.edge (base+x) (base+A.side+y₂))
    (hNo : ∀ y, y₁ < y → y ≤ y₂ → Operation.write y x false ∉ (program A).out) :
    G.SameColumn (base+x) (base+A.side+y₁) (base+A.side+y₂) := by
  by_contra hn
  obtain ⟨p, hP, hSep⟩ := G.separate_columns hX _ (left_interval base A.side)
    (left_mem.mpr hx) (right_mem.mpr (hy₁₂.trans hy₂)) (right_mem.mpr hy₂) he₁ he₂ (by omega) hn
  obtain ⟨y, hy₁, hy₂, hy⟩ := emitted_separator hA hx hy₁₂ hy₂ he₁ hP hSep
  exact hNo y hy₁ hy₂ hy

theorem emitted_row_boundary {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : Models G base A)
    {y x₁ x₂ : ℕ} (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < A.side) (hy : y < A.side)
    (he₂ : G.edge (base+x₂) (base+A.side+y)) {p : ChangePosition ℕᵒᵈ}
    (hChange : G.RowSplit (cut base A.side) (base+A.side+y) p)
    (hSep : p.separates (OrderDual.toDual (base+x₂)) (OrderDual.toDual (base+x₁))) :
    ∃ b, x₁ < b ∧ b ≤ x₂ ∧ b ∈ keysOf .split (eventsAt A y) := by
  change G.reverse.ColumnChange (cut base A.side).reverse (OrderDual.toDual (base+A.side+y)) p at hChange
  cases hChange with
  | @internal w x hw hwy hInt hMax hF =>
    obtain ⟨w', hw', heW⟩ := right_coord (show OrderDual.ofDual w ∈ (cut base A.side).right from hw)
    have hW : w = OrderDual.toDual (base+A.side+w') := heW
    subst w
    have hYw : y < w' := by change base+A.side+y < base+A.side+w' at hwy; omega
    have hG := reverse_first_last G (cut base A.side) (x := OrderDual.ofDual x) (y := base+A.side+w') hF
    obtain ⟨x', hx', hX'⟩ := left_coord (G.lastAcross_mem hG).1
    rw [hX'] at hG
    have hGw := (hA.last hx' hw').mpr hG
    have hL := (hA.internalRight hy hw').mpr (reverse_internal G _ hInt)
    obtain ⟨last, hB, hGy, _⟩ := last_compiles hA hx₂ hy he₂
    have hRev : G.reverse.firstAcross (cut base A.side).reverse (OrderDual.toDual (base+A.side+y)) =
        ((OrderDual.toDual (base+last) : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by
      have hOrig := (hA.last hB hy).mp hGy
      obtain ⟨hL', hEdge⟩ := G.lastAcross_mem hOrig
      apply le_antisymm (G.reverse.firstAcross_le hL' hEdge)
      apply Finset.le_min
      intro a ha
      obtain ⟨haL, haE⟩ := G.reverse.mem_rightNeighbors.mp ha
      have hLe := G.le_lastAcross (x := OrderDual.ofDual a) haL haE
      change ((OrderDual.ofDual a : ℕ) : WithBot ℕ) ≤ G.lastAcross (cut base A.side) (base+A.side+y) at hLe
      rw [hOrig, WithBot.coe_le_coe] at hLe
      exact WithTop.coe_le_coe.mpr hLe
    have hLt : x' < last := by
      rw [hRev, WithTop.coe_lt_coe] at hMax
      change OrderDual.ofDual x < base+last at hMax
      omega
    change OrderDual.ofDual x < base+x₂ ∧ base+x₁ ≤ OrderDual.ofDual x at hSep
    have hb : x' + 1 < A.side := by omega
    have hS : s1 A w' = some ⟨y, x'+1, .split⟩ := by
      simp [s1, hL, hGw, hGy, hYw, hLt, emit, hy, hb]
    exact ⟨x' + 1, by omega, by omega, program_has_boundary hy ⟨w', hw', Or.inr (Or.inr (Or.inr (Or.inl hS)))⟩⟩
  | @next z hz _ hMin =>
    change OrderDual.ofDual z ≤ base+x₂ ∧ base+x₁ < OrderDual.ofDual z at hSep
    have hMax := reverse_qualifying G (cut base A.side) (x := OrderDual.ofDual z) (y := base+A.side+y) hMin
    have hQ : (G.qualifyingRight (cut base A.side) (base+x₂)).max = (base+A.side+y : ℕ) := by
      apply le_antisymm
      · simpa only [hMax] using G.qualifyingRight_max_antitone (cut := cut base A.side) hSep.1
      · exact Finset.le_max (G.mem_qualifyingRight.mpr ⟨right_mem.mpr hy, G.le_lastAcross (left_mem.mpr hx₂) he₂⟩)
    have hB := (hA.lastRight hx₂ hy).mpr hQ
    obtain ⟨_, _, hf, _⟩ := first_compiles hA hx₂ hy he₂
    obtain ⟨_, _, hg, hLe⟩ := last_compiles hA hx₂ hy he₂
    have hxPos : 0 < x₂ := by omega
    have hS : s2 A x₂ = some ⟨y, x₂, .split⟩ := by simp [s2, hf, hB, hg, hxPos, hLe, emit, hy, hx₂]
    exact ⟨x₂, hx₁₂, le_rfl, program_has_boundary hy ⟨x₂, hx₂, Or.inr (Or.inr (Or.inr (Or.inr hS)))⟩⟩

theorem concrete_same_row {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : Models G base A) (hX : G.Capped)
    {y x₁ x₂ lo hi : ℕ} (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < A.side) (hy : y < A.side)
    (he₁ : G.edge (base+x₁) (base+A.side+y)) (he₂ : G.edge (base+x₂) (base+A.side+y))
    (hLo : lo ≤ x₁) (hHi : x₂ < hi) (hQuery : Operation.query y lo hi ∈ (program A).out) :
    G.SameRow (base+A.side+y) (base+x₁) (base+x₂) := by
  by_contra hn
  obtain ⟨p, hP, hSep⟩ := G.separate_rows hX _ (right_interval base A.side) (right_mem.mpr hy)
    (left_mem.mpr (hx₁₂.trans hx₂)) (left_mem.mpr hx₂) he₁ he₂ (by omega) hn
  obtain ⟨b, hL, hH, hB⟩ := emitted_row_boundary hA hx₁₂ hx₂ hy he₂ hP hSep
  obtain ⟨last, _, hQ⟩ := row_query_iff.mp ((program_mem A).mp hQuery).2
  obtain ⟨l, r, hEq, _, hBound⟩ := partition_nonempty y (last + 1) _ hQ
  cases hEq
  have hSorted : (keysOf .split (eventsAt A y)).Pairwise (· ≥ ·) := keysOf_order hy .split
  rcases partition_respects_boundary y (last + 1) hSorted hB (by omega) (by omega) hQ with h | h <;> omega

theorem departure_same_column {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hA : Models G base A) (hX : G.Capped) {x y₁ y₂ : ℕ}
    (hx : x < A.side) (hy₁ : y₁ < A.side) (hy₂ : y₂ < A.side)
    (he₁ : G.edge (base+x) (base+A.side+y₁)) (he₂ : G.edge (base+x) (base+A.side+y₂))
    (hSame : departure A x y₁ = departure A x y₂) :
    G.SameColumn (base+x) (base+A.side+y₁) (base+A.side+y₂) := by
  rcases lt_trichotomy y₁ y₂ with h | rfl | h
  · exact concrete_same_column hA hX hx h hy₂ he₁ he₂ (departure_equal_no_change hSame)
  · intro u hu; rfl
  · intro u hu
    exact (concrete_same_column hA hX hx h hy₁ he₂ he₁ (departure_equal_no_change hSame.symm) u hu).symm

theorem arrival_some {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : Models G base A) {x y : ℕ}
    (hx : x < A.side) (hy : y < A.side) (he : G.edge (base+x) (base+A.side+y)) :
    (arrival A x y).isSome := by
  obtain ⟨last, _, hg, hLe⟩ := last_compiles hA hx hy he
  obtain ⟨lo, hi, hQ, hCover⟩ := (program_query_coverage hy hg).mpr hLe
  exact List.find?_isSome.mpr ⟨.query y lo hi, hQ, by simp [queryContains, hCover.1, hCover.2]⟩

theorem arrival_same_row {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hA : Models G base A) (hX : G.Capped) {x₁ x₂ y : ℕ}
    (hx₁ : x₁ < A.side) (hx₂ : x₂ < A.side) (hy : y < A.side)
    (he₁ : G.edge (base+x₁) (base+A.side+y)) (he₂ : G.edge (base+x₂) (base+A.side+y))
    (hSame : arrival A x₁ y = arrival A x₂ y) : G.SameRow (base+A.side+y) (base+x₁) (base+x₂) := by
  obtain ⟨q, hQ₁⟩ := Option.isSome_iff_exists.mp (arrival_some hA hx₁ hy he₁)
  have hQ₂ := hSame.symm.trans hQ₁
  obtain ⟨lo, hi, rfl, hMem, hL₁, hR₁⟩ := arrival_spec hQ₁
  obtain ⟨lo', hi', he, _, hL₂, hR₂⟩ := arrival_spec hQ₂
  cases he
  rcases lt_trichotomy x₁ x₂ with h | rfl | h
  · exact concrete_same_row hA hX h hx₂ hy he₁ he₂ hL₁ hR₂ hMem
  · intro w hw; rfl
  · intro w hw
    exact (concrete_same_row hA hX h hx₁ hy he₂ he₁ hL₂ hR₁ hMem w hw).symm

end ConvexLean.CutSchedule.Offset
