import ConvexLean.CutOffset
import ConvexLean.DyadicCuts

/-! Dyadic cut coordinates use a padded natural-number graph. Padded
    positions have no incident edges and preserve the old comparisons. -/
namespace ConvexLean.OrderedGraph

def padNat {n : ℕ} (G : OrderedGraph (Fin n)) : OrderedGraph ℕ where
  edge a b := ∃ ha : a < n, ∃ hb : b < n, G.edge ⟨a,ha⟩ ⟨b,hb⟩
  edge_lt := by
    rintro a b ⟨_,_,he⟩
    exact G.edge_lt he

theorem padNat_edge {n : ℕ} (G : OrderedGraph (Fin n)) {a b : Fin n} :
    G.padNat.edge a.val b.val ↔ G.edge a b := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h
  · exact fun h => ⟨a.isLt,b.isLt,h⟩

theorem padNat_capped {n : ℕ} {G : OrderedGraph (Fin n)} (h : G.Capped) : G.padNat.Capped := by
  rintro a b c d hab hbc hcd ⟨ha,hc,hAC⟩ ⟨hb,hd,hBD⟩
  exact ⟨ha,hd,h (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨c,hc⟩) (d := ⟨d,hd⟩) hab hbc hcd hAC hBD⟩

theorem padNat_same_column {n : ℕ} {G : OrderedGraph (Fin n)} {x y z : Fin n}
    (h : G.padNat.SameColumn x.val y.val z.val) : G.SameColumn x y z := by
  intro a ha
  simpa only [padNat_edge] using h a.val ((padNat_edge G).mpr ha)

theorem padNat_same_row {n : ℕ} {G : OrderedGraph (Fin n)} {x y z : Fin n}
    (h : G.padNat.SameRow x.val y.val z.val) : G.SameRow x y z := by
  intro a ha
  simpa only [padNat_edge] using h a.val ((padNat_edge G).mpr ha)

end ConvexLean.OrderedGraph

namespace ConvexLean.DyadicCuts

def side {H : ℕ} (i : CutIndex H) : ℕ := 2 ^ i.1.val
def base {H : ℕ} (i : CutIndex H) : ℕ := (2 * i.2.val) * side i

theorem padded_left_iff {n H : ℕ} (i : CutIndex H) (x : Fin n) :
    x.val ∈ (CutSchedule.Offset.cut (base i) (side i)).left ↔ x ∈ (cut i).left := by
  have hs : 0 < side i := Nat.pow_pos (by decide)
  rw [left_iff,CutSchedule.Offset.cut,Finset.mem_Ico,Nat.div_eq_iff (Nat.pow_pos (by decide))]
  change base i ≤ x.val ∧ x.val < base i + side i ↔ base i ≤ x.val ∧ x.val ≤ base i + side i - 1
  omega

theorem padded_right_iff {n H : ℕ} (i : CutIndex H) (x : Fin n) :
    x.val ∈ (CutSchedule.Offset.cut (base i) (side i)).right ↔ x ∈ (cut i).right := by
  have hs : 0 < side i := Nat.pow_pos (by decide)
  rw [right_iff,CutSchedule.Offset.cut,Finset.mem_Ico,Nat.div_eq_iff (Nat.pow_pos (by decide))]
  change base i + side i ≤ x.val ∧ x.val < base i + side i + side i ↔
    (2*i.2.val+1)*side i ≤ x.val ∧ x.val ≤ (2*i.2.val+1)*side i + side i - 1
  rw [Nat.add_mul,Nat.one_mul]
  change base i + side i ≤ x.val ∧ x.val < base i + side i + side i ↔
    base i + side i ≤ x.val ∧ x.val ≤ base i + side i + side i - 1
  omega

theorem padded_separates_uniquely {n H : ℕ} (hPad : n ≤ 2 ^ H) {a b : Fin n} (hab : a < b) :
    ∃! i : CutIndex H, a.val ∈ (CutSchedule.Offset.cut (base i) (side i)).left ∧
      b.val ∈ (CutSchedule.Offset.cut (base i) (side i)).right := by
  simpa only [padded_left_iff,padded_right_iff] using separates_uniquely hPad hab

end ConvexLean.DyadicCuts
