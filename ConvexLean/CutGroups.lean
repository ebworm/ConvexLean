import ConvexLean.CutArrays

/-! Rules (C1) and (C2) of Section 3.4 separate columns of the full
compatibility matrix, including distinctions caused outside the current cut. -/

namespace ConvexLean.OrderedGraph

variable {V : Type*} [LinearOrder V] (G : OrderedGraph V)

def Cut.LeftInterval (cut : Cut V) : Prop :=
  ∀ ⦃a b z : V⦄, a ∈ cut.left → b ∈ cut.left → a ≤ z → z ≤ b → z ∈ cut.left

noncomputable section

open Classical in
def lastInsideLeft (cut : Cut V) (z : V) : WithBot V :=
  (cut.left.filter (G.edge z ·)).max

inductive ChangePosition (V : Type*)
  | before (y : V)
  | after (y : V)

def ChangePosition.separates (y₁ y₂ : V) : ChangePosition V → Prop
  | .before y => y₁ < y ∧ y ≤ y₂
  | .after y => y₁ ≤ y ∧ y < y₂

/-- An `after` event occurs after the indicated position's queries and before
the next position's queries, including when the next vertex is inactive. -/
inductive ColumnChange (cut : Cut V) (x : V) : ChangePosition V → Prop
  | internal {z f : V} : z ∈ cut.left → z < x →
      G.lastInsideLeft cut z = x → G.firstAcross cut x < (f : WithTop V) →
      G.firstAcross cut z = f → ColumnChange cut x (.before f)
  | next {y : V} : y ∈ cut.right → (∃ y' ∈ cut.right, y < y') →
      (G.qualifyingLeft cut y).min = x → ColumnChange cut x (.after y)

def SameColumn (x y₁ y₂ : V) : Prop :=
  ∀ z, G.edge z x → (G.edge z y₁ ↔ G.edge z y₂)

/-- The scheduled changes distinguish any two different successor columns. -/
theorem separate_columns (hX : G.Capped) (cut : Cut V) (hInterval : cut.LeftInterval)
    {x y₁ y₂ : V} (hx : x ∈ cut.left) (hy₁ : y₁ ∈ cut.right) (hy₂ : y₂ ∈ cut.right)
    (h₁ : G.edge x y₁) (h₂ : G.edge x y₂) (hY : y₁ < y₂)
    (hDiff : ¬ G.SameColumn x y₁ y₂) :
    ∃ p, G.ColumnChange cut x p ∧ p.separates y₁ y₂ := by
  classical
  have hWitness : ∃ z, G.edge z x ∧ ¬ (G.edge z y₁ ↔ G.edge z y₂) := by
    by_contra hnone
    apply hDiff
    intro z hzx
    by_contra hz
    exact hnone ⟨z, hzx, hz⟩
  obtain ⟨z, hzx, hzDiff⟩ := hWitness
  have himpl := G.row_suffix hX hzx h₁ hY h₂
  have hzy₁ : ¬ G.edge z y₁ := fun he => hzDiff ⟨himpl, fun _ => he⟩
  have hzy₂ : G.edge z y₂ := by
    by_contra he
    exact hzDiff ⟨himpl, fun h => (he h).elim⟩
  have noBetween (u : V) (hxu : x < u) (huy : u < y₁) : ¬ G.edge z u :=
    fun he => hzy₁ (hX (G.edge_lt hzx) hxu huy he h₁)
  by_cases hz : z ∈ cut.left
  · have hLast : G.lastInsideLeft cut z = (x : WithBot V) := by
      apply le_antisymm
      · apply Finset.max_le
        intro u hu
        obtain ⟨huL, huE⟩ := Finset.mem_filter.mp hu
        apply WithBot.coe_le_coe.mpr
        by_contra! hxu
        exact noBetween u hxu (cut.separated u huL y₁ hy₁) huE
      · exact Finset.le_max (Finset.mem_filter.mpr ⟨hx, hzx⟩)
    have hfy₂ := G.firstAcross_le hy₂ hzy₂
    have hfne : G.firstAcross cut z ≠ ⊤ := by
      intro he
      rw [he] at hfy₂
      exact WithTop.not_top_le_coe y₂ hfy₂
    obtain ⟨f, hf⟩ := WithTop.ne_top_iff_exists.mp hfne
    obtain ⟨hfR, hzf⟩ := G.firstAcross_mem hf.symm
    have hy₁f : y₁ < f := by
      by_contra! hfy₁
      rcases hfy₁.eq_or_lt with he | hl
      · exact hzy₁ (he ▸ hzf)
      · exact noBetween f (cut.separated x hx f hfR) hl hzf
    have hfx := (G.firstAcross_le hy₁ h₁).trans_lt (WithTop.coe_lt_coe.mpr hy₁f)
    rw [← hf, WithTop.coe_le_coe] at hfy₂
    exact ⟨.before f, .internal hz (G.edge_lt hzx) hLast hfx hf.symm, hy₁f, hfy₂⟩
  · have hlMin : (G.leftNeighbors cut y₁).min = (x : WithTop V) := by
      apply le_antisymm
      · exact Finset.min_le (G.mem_leftNeighbors.mpr ⟨hx, h₁⟩)
      · apply Finset.le_min
        intro u hu
        obtain ⟨huL, huE⟩ := G.mem_leftNeighbors.mp hu
        apply WithTop.coe_le_coe.mpr
        by_contra! hux
        have hzu : z < u := by
          by_contra! huz
          exact hz (hInterval huL hx huz (G.edge_lt hzx).le)
        exact hzy₁ (hX hzu hux (G.edge_lt h₁) hzx huE)
    have hlast := G.le_lastAcross hx h₁
    have hlast_ne : G.lastAcross cut y₁ ≠ ⊥ := by
      intro he
      rw [he] at hlast
      exact WithBot.not_coe_le_bot x hlast
    obtain ⟨g, hg⟩ := WithBot.ne_bot_iff_exists.mp hlast_ne
    have hMin : (G.qualifyingLeft cut y₁).min = (x : WithTop V) := by
      rw [← G.first_left_eq hX cut hy₁ hg.symm]
      exact hlMin
    exact ⟨.after y₁, .next hy₁ ⟨y₂, hy₂, hY⟩ hMin, le_rfl, hY⟩

/-- Successors that stay under one write have identical full columns. -/
theorem same_column_without_change (hX : G.Capped) (cut : Cut V) (hInterval : cut.LeftInterval)
    {x y₁ y₂ : V} (hx : x ∈ cut.left) (hy₁ : y₁ ∈ cut.right) (hy₂ : y₂ ∈ cut.right)
    (h₁ : G.edge x y₁) (h₂ : G.edge x y₂) (hY : y₁ < y₂)
    (hSameWrite : ∀ p, G.ColumnChange cut x p → ¬ p.separates y₁ y₂) : G.SameColumn x y₁ y₂ := by
  by_contra hn
  obtain ⟨p, hc, hp⟩ := G.separate_columns hX cut hInterval hx hy₁ hy₂ h₁ h₂ hY hn
  exact hSameWrite p hc hp

/-- Reverse both the linear order and the orientation in which edges are stored. -/
def reverse : OrderedGraph Vᵒᵈ where
  edge a b := G.edge (OrderDual.ofDual b) (OrderDual.ofDual a)
  edge_lt h := G.edge_lt h

theorem reverse_capped (hX : G.Capped) : G.reverse.Capped := by
  intro a b c d hab hbc hcd hac hbd
  exact hX hcd hbc hab hbd hac

def Cut.reverse (cut : Cut V) : Cut Vᵒᵈ where
  left := cut.right
  right := cut.left
  separated x hx y hy := cut.separated (OrderDual.ofDual y) hy (OrderDual.ofDual x) hx

/-- Row splits (S1) and (S2) in reversed sweep coordinates. -/
def RowSplit (cut : Cut V) (y : V) : ChangePosition Vᵒᵈ → Prop :=
  G.reverse.ColumnChange cut.reverse (OrderDual.toDual y)

def SameRow (y x₁ x₂ : V) : Prop :=
  ∀ w, G.edge y w → (G.edge x₁ w ↔ G.edge x₂ w)

/-- Reflecting the cut turns column separation into full row separation. -/
theorem separate_rows (hX : G.Capped) (cut : Cut V) (hInterval : cut.reverse.LeftInterval)
    {y x₁ x₂ : V} (hy : y ∈ cut.right) (hx₁ : x₁ ∈ cut.left) (hx₂ : x₂ ∈ cut.left)
    (h₁ : G.edge x₁ y) (h₂ : G.edge x₂ y) (hX12 : x₁ < x₂)
    (hDiff : ¬ G.SameRow y x₁ x₂) :
    ∃ p, G.RowSplit cut y p ∧ p.separates (OrderDual.toDual x₂) (OrderDual.toDual x₁) := by
  apply G.reverse.separate_columns (G.reverse_capped hX) cut.reverse hInterval hy hx₂ hx₁ h₂ h₁ hX12
  intro h
  apply hDiff
  intro w hyw
  exact (h (OrderDual.toDual w) hyw).symm

theorem same_row_without_split (hX : G.Capped) (cut : Cut V) (hInterval : cut.reverse.LeftInterval)
    {y x₁ x₂ : V} (hy : y ∈ cut.right) (hx₁ : x₁ ∈ cut.left) (hx₂ : x₂ ∈ cut.left)
    (h₁ : G.edge x₁ y) (h₂ : G.edge x₂ y) (hX12 : x₁ < x₂)
    (hSame : ∀ p, G.RowSplit cut y p → ¬ p.separates (OrderDual.toDual x₂) (OrderDual.toDual x₁)) :
    G.SameRow y x₁ x₂ := by
  by_contra hn
  obtain ⟨p, hc, hp⟩ := G.separate_rows hX cut hInterval hy hx₁ hx₂ h₁ h₂ hX12 hn
  exact hSame p hc hp

end
end ConvexLean.OrderedGraph
