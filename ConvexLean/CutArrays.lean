import ConvexLean.OrderedGraph

/-! Extremal-neighbor arrays at a cut of an ordered capped graph (Section 3.4). -/

namespace ConvexLean.OrderedGraph

variable {V : Type*} [LinearOrder V]

structure Cut (V : Type*) [LinearOrder V] where
  left : Finset V
  right : Finset V
  separated : ∀ x ∈ left, ∀ y ∈ right, x < y

variable (G : OrderedGraph V)

noncomputable section

open Classical in
def rightNeighbors (cut : Cut V) (x : V) : Finset V := cut.right.filter (G.edge x ·)

open Classical in
def leftNeighbors (cut : Cut V) (y : V) : Finset V := cut.left.filter (G.edge · y)

@[simp] theorem mem_rightNeighbors {cut : Cut V} {x y : V} :
    y ∈ G.rightNeighbors cut x ↔ y ∈ cut.right ∧ G.edge x y := by
  classical
  simp [rightNeighbors]

@[simp] theorem mem_leftNeighbors {cut : Cut V} {x y : V} :
    x ∈ G.leftNeighbors cut y ↔ x ∈ cut.left ∧ G.edge x y := by
  classical
  simp [leftNeighbors]

/-- The first right neighbor, with positive infinity for an empty row. -/
def firstAcross (cut : Cut V) (x : V) : WithTop V := (G.rightNeighbors cut x).min

/-- The last left neighbor, with negative infinity for an empty column. -/
def lastAcross (cut : Cut V) (y : V) : WithBot V := (G.leftNeighbors cut y).max

theorem firstAcross_le {cut : Cut V} {x y : V} (hy : y ∈ cut.right) (he : G.edge x y) :
    G.firstAcross cut x ≤ (y : WithTop V) :=
  Finset.min_le ((G.mem_rightNeighbors).mpr ⟨hy, he⟩)

theorem le_lastAcross {cut : Cut V} {x y : V} (hx : x ∈ cut.left) (he : G.edge x y) :
    (x : WithBot V) ≤ G.lastAcross cut y :=
  Finset.le_max ((G.mem_leftNeighbors).mpr ⟨hx, he⟩)

theorem firstAcross_mem {cut : Cut V} {x f : V} (h : G.firstAcross cut x = f) :
    f ∈ cut.right ∧ G.edge x f :=
  G.mem_rightNeighbors.mp (Finset.mem_of_min h)

theorem lastAcross_mem {cut : Cut V} {y g : V} (h : G.lastAcross cut y = g) :
    g ∈ cut.left ∧ G.edge g y :=
  G.mem_leftNeighbors.mp (Finset.mem_of_max h)

/-- The two extremal entries encode all crossing edges (equation `eq:cutadj`). -/
theorem cut_adj_iff (hX : G.Capped) (cut : Cut V) {x y : V}
    (hx : x ∈ cut.left) (hy : y ∈ cut.right) :
    G.edge x y ↔ G.firstAcross cut x ≤ (y : WithTop V) ∧ (x : WithBot V) ≤ G.lastAcross cut y := by
  constructor
  · intro he
    exact ⟨G.firstAcross_le hy he, G.le_lastAcross hx he⟩
  · rintro ⟨hf, hg⟩
    have hfne : G.firstAcross cut x ≠ ⊤ := by
      intro he
      rw [he] at hf
      exact WithTop.not_top_le_coe y hf
    have hgne : G.lastAcross cut y ≠ ⊥ := by
      intro he
      rw [he] at hg
      exact WithBot.not_coe_le_bot x hg
    obtain ⟨f, heF⟩ := WithTop.ne_top_iff_exists.mp hfne
    obtain ⟨g, heG⟩ := WithBot.ne_bot_iff_exists.mp hgne
    have hFmem := G.firstAcross_mem heF.symm
    have hGmem := G.lastAcross_mem heG.symm
    rw [← heF, WithTop.coe_le_coe] at hf
    rw [← heG, WithBot.coe_le_coe] at hg
    rcases hf.eq_or_lt with rfl | hfy
    · exact hFmem.2
    rcases hg.eq_or_lt with rfl | hxg
    · exact hGmem.2
    exact hX hxg (cut.separated g hGmem.1 f hFmem.1) hfy hFmem.2 hGmem.2

open Classical in
def qualifyingLeft (cut : Cut V) (y : V) : Finset V :=
  cut.left.filter fun a => G.firstAcross cut a ≤ (y : WithTop V)

open Classical in
def qualifyingRight (cut : Cut V) (x : V) : Finset V :=
  cut.right.filter fun b => (x : WithBot V) ≤ G.lastAcross cut b

@[simp] theorem mem_qualifyingLeft {cut : Cut V} {a y : V} :
    a ∈ G.qualifyingLeft cut y ↔ a ∈ cut.left ∧ G.firstAcross cut a ≤ (y : WithTop V) := by
  classical
  simp [qualifyingLeft]

@[simp] theorem mem_qualifyingRight {cut : Cut V} {x b : V} :
    b ∈ G.qualifyingRight cut x ↔ b ∈ cut.right ∧ (x : WithBot V) ≤ G.lastAcross cut b := by
  classical
  simp [qualifyingRight]

/-- The first left neighbor is the least qualifying key for an active right vertex. -/
theorem first_left_eq (hX : G.Capped) (cut : Cut V) {y g : V}
    (hy : y ∈ cut.right) (hg : G.lastAcross cut y = g) :
    (G.leftNeighbors cut y).min = (G.qualifyingLeft cut y).min := by
  have hgn := G.lastAcross_mem hg
  have hgq := G.mem_qualifyingLeft.mpr ⟨hgn.1, G.firstAcross_le hy hgn.2⟩
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty (show (G.qualifyingLeft cut y).Nonempty from ⟨g, hgq⟩)
  have haq := G.mem_qualifyingLeft.mp (Finset.mem_of_min ha)
  have hna : G.edge a y := (G.cut_adj_iff hX cut haq.1 hy).mpr
    ⟨haq.2, hg ▸ (WithBot.coe_le_coe.mpr (Finset.min_le_of_eq hgq ha) :
      (a : WithBot V) ≤ (g : WithBot V))⟩
  apply le_antisymm
  · rw [ha]
    exact Finset.min_le (G.mem_leftNeighbors.mpr ⟨haq.1, hna⟩)
  · apply Finset.le_min
    intro z hz
    obtain ⟨hzl, hzE⟩ := G.mem_leftNeighbors.mp hz
    exact Finset.min_le (G.mem_qualifyingLeft.mpr ⟨hzl, G.firstAcross_le hy hzE⟩)

/-- The last right neighbor is the greatest qualifying key for an active left vertex. -/
theorem last_right_eq (hX : G.Capped) (cut : Cut V) {x f : V}
    (hx : x ∈ cut.left) (hf : G.firstAcross cut x = f) :
    (G.rightNeighbors cut x).max = (G.qualifyingRight cut x).max := by
  have hfn := G.firstAcross_mem hf
  have hfq := G.mem_qualifyingRight.mpr ⟨hfn.1, G.le_lastAcross hx hfn.2⟩
  obtain ⟨b, hb⟩ := Finset.max_of_nonempty (show (G.qualifyingRight cut x).Nonempty from ⟨f, hfq⟩)
  have hbq := G.mem_qualifyingRight.mp (Finset.mem_of_max hb)
  have hnb : G.edge x b := (G.cut_adj_iff hX cut hx hbq.1).mpr
    ⟨hf ▸ (WithTop.coe_le_coe.mpr (Finset.le_max_of_eq hfq hb) :
      (f : WithTop V) ≤ (b : WithTop V)), hbq.2⟩
  apply le_antisymm
  · apply Finset.max_le
    intro z hz
    obtain ⟨hzr, hzE⟩ := G.mem_rightNeighbors.mp hz
    exact Finset.le_max (G.mem_qualifyingRight.mpr ⟨hzr, G.le_lastAcross hx hzE⟩)
  · rw [hb]
    exact Finset.le_max (G.mem_rightNeighbors.mpr ⟨hbq.1, hnb⟩)

end
end ConvexLean.OrderedGraph
