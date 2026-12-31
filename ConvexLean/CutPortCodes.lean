import ConvexLean.CutCoordinates
import ConvexLean.CutDAGAdapter

/-! Use the unique cut of an edge to name its input and output group. -/
noncomputable section
namespace ConvexLean.DyadicCuts

open OrderedGraph CutSchedule CutDAGAdapter

variable {n H : ℕ} {G : OrderedGraph (Fin n)}

structure CutFamily (G : OrderedGraph (Fin n)) (H : ℕ) where
  arrays : CutIndex H → Arrays
  side_eq : ∀ i, (arrays i).side = side i
  models : ∀ i, Offset.Models G.padNat (base i) (arrays i)

private def separating {a b : Fin n} (h : n ≤ 2 ^ H) (hab : a < b) : CutIndex H :=
  Classical.choose (padded_separates_uniquely h hab).exists

private theorem separating_mem {a b : Fin n} (h : n ≤ 2 ^ H) (hab : a < b) :
    a.val ∈ (Offset.cut (base (separating h hab)) (side (separating h hab))).left ∧
    b.val ∈ (Offset.cut (base (separating h hab)) (side (separating h hab))).right :=
  Classical.choose_spec (padded_separates_uniquely h hab).exists

def CutFamily.inCode (F : CutFamily G H) (hPad : n ≤ 2 ^ H) (v x : Fin n) :
    Option (CutIndex H × Option Operation) :=
  if h : x < v then
    let i := separating hPad h
    some (i, arrival (F.arrays i) (x.val - base i) (v.val - (base i + side i)))
  else none

def CutFamily.outCode (F : CutFamily G H) (hPad : n ≤ 2 ^ H) (v y : Fin n) :
    Option (CutIndex H × WithBot ℕ) :=
  if h : v < y then
    let i := separating hPad h
    some (i, departure (F.arrays i) (v.val - base i) (y.val - (base i + side i)))
  else none

theorem CutFamily.outCode_at (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {i : CutIndex H}
    {v y : Fin n} (hv : v ∈ (cut i).left) (hy : y ∈ (cut i).right) :
    F.outCode hPad v y = some (i, departure (F.arrays i) (v.val - base i)
      (y.val - (base i + side i))) := by
  have h := (cut i).separated v hv y hy
  obtain ⟨j, _, hj⟩ := padded_separates_uniquely hPad h
  have he : separating hPad h = i :=
    (hj _ (separating_mem hPad h)).trans
      (hj i ⟨(padded_left_iff i v).mpr hv, (padded_right_iff i y).mpr hy⟩).symm
  simp [CutFamily.outCode, h, he]

theorem CutFamily.inCode_at (F : CutFamily G H) (hPad : n ≤ 2 ^ H) {i : CutIndex H}
    {x v : Fin n} (hx : x ∈ (cut i).left) (hv : v ∈ (cut i).right) :
    F.inCode hPad v x = some (i, arrival (F.arrays i) (x.val - base i)
      (v.val - (base i + side i))) := by
  have h := (cut i).separated x hx v hv
  obtain ⟨j, _, hj⟩ := padded_separates_uniquely hPad h
  have he : separating hPad h = i :=
    (hj _ (separating_mem hPad h)).trans
      (hj i ⟨(padded_left_iff i x).mpr hx, (padded_right_iff i v).mpr hv⟩).symm
  simp [CutFamily.inCode, h, he]

def CutFamily.portCodes (F : CutFamily G H) (hPad : n ≤ 2 ^ H) (hX : G.Capped) :
    CutDAGAdapter.PortCodes G (Option (CutIndex H × Option Operation)) (Option (CutIndex H × WithBot ℕ)) where
  input := F.inCode hPad
  output := F.outCode hPad
  same_row := by
    intro x z v hx hz hSame
    let i := separating hPad (G.edge_lt hx)
    let j := separating hPad (G.edge_lt hz)
    have hxi := separating_mem hPad (G.edge_lt hx)
    have hzj := separating_mem hPad (G.edge_lt hz)
    simp only [CutFamily.inCode, dif_pos (G.edge_lt hx), dif_pos (G.edge_lt hz), Option.some.injEq,
      Prod.mk.injEq] at hSame
    change i = j ∧ _ at hSame
    obtain ⟨hIJ,hSame⟩ := hSame
    change x.val ∈ (Offset.cut (base i) (side i)).left ∧ v.val ∈ (Offset.cut (base i) (side i)).right at hxi
    change z.val ∈ (Offset.cut (base j) (side j)).left ∧ v.val ∈ (Offset.cut (base j) (side j)).right at hzj
    rw [← hIJ] at hzj
    change arrival (F.arrays i) (x.val - base i) (v.val - (base i + side i)) =
      arrival (F.arrays j) (z.val - base j) (v.val - (base j + side j)) at hSame
    rw [← hIJ] at hSame
    obtain ⟨x',hx',hXe⟩ := Offset.left_coord hxi.1
    obtain ⟨z',hz',hZe⟩ := Offset.left_coord hzj.1
    obtain ⟨v',hv',hVe⟩ := Offset.right_coord hxi.2
    have hxB : x' < (F.arrays i).side := F.side_eq i ▸ hx'
    have hzB : z' < (F.arrays i).side := F.side_eq i ▸ hz'
    have hvB : v' < (F.arrays i).side := F.side_eq i ▸ hv'
    rw [hXe,hZe,hVe,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hSame
    have hEx := (padNat_edge G).mpr hx
    have hEz := (padNat_edge G).mpr hz
    rw [hXe,hVe,← F.side_eq i] at hEx
    rw [hZe,hVe,← F.side_eq i] at hEz
    have hRow := Offset.arrival_same_row (F.models i) (padNat_capped hX) hxB hzB hvB hEx hEz hSame
    rw [F.side_eq i,← hXe,← hZe,← hVe] at hRow
    exact padNat_same_row hRow
  same_column := by
    intro x v w hv hw hSame
    let i := separating hPad (G.edge_lt hv)
    let j := separating hPad (G.edge_lt hw)
    have hvi := separating_mem hPad (G.edge_lt hv)
    have hwj := separating_mem hPad (G.edge_lt hw)
    simp only [CutFamily.outCode, dif_pos (G.edge_lt hv), dif_pos (G.edge_lt hw), Option.some.injEq,
      Prod.mk.injEq] at hSame
    change i = j ∧ _ at hSame
    obtain ⟨hIJ,hSame⟩ := hSame
    change x.val ∈ (Offset.cut (base i) (side i)).left ∧ v.val ∈ (Offset.cut (base i) (side i)).right at hvi
    change x.val ∈ (Offset.cut (base j) (side j)).left ∧ w.val ∈ (Offset.cut (base j) (side j)).right at hwj
    rw [← hIJ] at hwj
    change departure (F.arrays i) (x.val - base i) (v.val - (base i + side i)) =
      departure (F.arrays j) (x.val - base j) (w.val - (base j + side j)) at hSame
    rw [← hIJ] at hSame
    obtain ⟨x',hx',hXe⟩ := Offset.left_coord hvi.1
    obtain ⟨v',hv',hVe⟩ := Offset.right_coord hvi.2
    obtain ⟨w',hw',hWe⟩ := Offset.right_coord hwj.2
    have hxB : x' < (F.arrays i).side := F.side_eq i ▸ hx'
    have hvB : v' < (F.arrays i).side := F.side_eq i ▸ hv'
    have hwB : w' < (F.arrays i).side := F.side_eq i ▸ hw'
    rw [hXe,hVe,hWe,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hSame
    have hEv := (padNat_edge G).mpr hv
    have hEw := (padNat_edge G).mpr hw
    rw [hXe,hVe,← F.side_eq i] at hEv
    rw [hXe,hWe,← F.side_eq i] at hEw
    have hColumn := Offset.departure_same_column (F.models i) (padNat_capped hX) hxB hvB hwB hEv hEw hSame
    rw [F.side_eq i,← hXe,← hVe,← hWe] at hColumn
    exact padNat_same_column hColumn

end ConvexLean.DyadicCuts
