import ConvexLean.QuadCycles
import ConvexLean.QuadPartners
import ConvexLean.EmptyPolygonSizes

/-! Counted final aggregation for quadrilaterals, from the two visibility
counts at each diagonal and the exact four-vertex histogram entry. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open Projection (GeneralPosition)
open EmptyDagSolve (AnchorDAG countPolygonSizes countPolygonSizes_correct actualPolygons_sheared)
open scoped BigOperators Classical

variable {n : Nat}

abbrev PartnerTable (n : Nat) := Vector (Vector (Nat × Nat) n) n

def PartnerTable.Models (P : Input n) (table : PartnerTable n) : Prop :=
  ∀ a b, (P.pt a).1 < (P.pt b).1 →
    (table.get a).get b = ((partners P true a b).card, (partners P false a b).card)

structure VisibilityTables (n : Nat) where
  full : PartnerTable n
  bounded : PartnerTable n

structure VisibilityTables.Models (P : Input n) (hGP : GeneralPosition P) (tables : VisibilityTables n) : Prop where
  full (a b : Fin n) (hab : (P.pt a).1 < (P.pt b).1) :
    (tables.full.get a).get b =
      ((fullNeighbors P ⟨b, hab⟩ true).card, (fullNeighbors P ⟨b, hab⟩ false).card)
  bounded (a b : Fin n) (hab : (P.pt a).1 < (P.pt b).1) :
    (tables.bounded.get b).get a =
      ((boundedNeighbors P hGP ⟨a, neg_lt_neg hab⟩ true).card,
        (boundedNeighbors P hGP ⟨a, neg_lt_neg hab⟩ false).card)

def preparePartnerTable (tables : VisibilityTables n) : Counted (PartnerTable n) :=
  let cells := Vector.ofFn fun a : Fin n => Vector.ofFn fun b : Fin n =>
    let direct := (tables.full.get a).get b
    let reflected := (tables.bounded.get b).get a
    (direct.1 + reflected.1, direct.2 + reflected.2)
  ⟨cells, 20 * n * n + 8 * n + 4⟩

theorem preparePartnerTable_models {P : Input n} {hGP : GeneralPosition P}
    (hx : Function.Injective (fun i => (P.pt i).1)) {tables : VisibilityTables n}
    (h : tables.Models P hGP) : (preparePartnerTable tables).out.Models P := by
  intro a b hab
  have hGet {A : Type} (f : Fin n → A) (i : Fin n) : (Vector.ofFn f).get i = f i := by
    change (Vector.ofFn f)[i.val]'i.isLt = _
    rw [Vector.getElem_ofFn]
  simp only [preparePartnerTable, hGet, h.full a b hab, h.bounded a b hab]
  exact Prod.ext (count_partners_two_anchors hGP hx hab true).symm
    (count_partners_two_anchors hGP hx hab false).symm

private def cellProduct (P : Input n) (table : PartnerTable n) (a b : Fin n) : Nat :=
  if (P.pt a).1 < (P.pt b).1 then
    let counts := (table.get a).get b
    counts.1 * counts.2
  else 0

private def sumRow (P : Input n) (table : PartnerTable n) (a : Fin n) :
    List (Fin n) → Counted Nat
  | [] => ⟨0, 4⟩
  | b :: bs =>
    let rest := sumRow P table a bs
    ⟨cellProduct P table a b + rest.out, rest.steps + 16⟩

private theorem sumRow_spec (P : Input n) (table : PartnerTable n) (a : Fin n) (bs : List (Fin n)) :
    (sumRow P table a bs).out = (bs.map (cellProduct P table a)).sum ∧
      (sumRow P table a bs).steps = 16 * bs.length + 4 := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih => simp [sumRow, ih, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm]

private def sumRows (P : Input n) (table : PartnerTable n) : List (Fin n) → Counted Nat
  | [] => ⟨0, 4⟩
  | a :: as =>
    let row := sumRow P table a (List.finRange n)
    let rest := sumRows P table as
    ⟨row.out + rest.out, row.steps + rest.steps + 8⟩

private theorem sumRows_spec (P : Input n) (table : PartnerTable n) (as : List (Fin n)) :
    (sumRows P table as).out = (as.map fun a => ((List.finRange n).map (cellProduct P table a)).sum).sum ∧
      (sumRows P table as).steps = (16 * n + 12) * as.length + 4 := by
  induction as with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    have h := sumRow_spec P table a (List.finRange n)
    simp only [sumRows, List.map_cons, List.sum_cons, h.1, h.2, ih.1, ih.2, List.length_finRange, List.length_cons]
    constructor
    · trivial
    · rw [Nat.mul_succ]
      omega

def runSplitSum (P : Input n) (table : PartnerTable n) : Counted Nat :=
  let result := sumRows P table (List.finRange n)
  ⟨result.out, result.steps + 4 * n + 4⟩

theorem runSplitSum_steps (P : Input n) (table : PartnerTable n) :
    (runSplitSum P table).steps = 16 * n * n + 16 * n + 8 := by
  simp only [runSplitSum, (sumRows_spec P table _).2, List.length_finRange, Nat.add_mul]
  omega

theorem runSplitSum_correct (P : Input n) (table : PartnerTable n) (hTable : table.Models P) :
    (runSplitSum P table).out =
      ∑ ab ∈ diagonals P, (partners P true ab.1 ab.2).card * (partners P false ab.1 ab.2).card := by
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
  rw [runSplitSum, (sumRows_spec P table _).1, ← List.sum_toFinset _ (List.nodup_finRange n), hAll]
  simp_rw [← List.sum_toFinset _ (List.nodup_finRange n), hAll]
  rw [← Finset.sum_product', Finset.univ_product_univ, diagonals, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ab _
  by_cases h : (P.pt ab.1).1 < (P.pt ab.2).1
  · simp [cellProduct, h, hTable ab.1 ab.2 h]
  · simp [cellProduct, h]

def runQuadCounts (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (table : PartnerTable n) : Counted (Nat × Nat) :=
  let histogram := countPolygonSizes P prepare 3
  let total := runSplitSum (sheared P) table
  let convex := histogram.out[3]
  ⟨(convex, total.out - 2 * convex), histogram.steps + total.steps + 10⟩

theorem runQuadCounts_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (hU : ∀ p, (prepare p).out.Unambiguous)
    (table : PartnerTable n) (hTable : table.Models (sheared P)) :
    (runQuadCounts P prepare table).out =
      ((convexCycles (sheared P)).card, (nonconvexCycles (sheared P)).card) := by
  have hGP' := (generalPosition_sheared_iff P).mpr hGP
  have hx := sheared_x_injective P
  have hHist := countPolygonSizes_correct P hGP prepare hU 3 ⟨3, by decide⟩
  have hConvex := convexCycles_card hGP' hx
  rw [actualPolygons_sheared] at hConvex
  have hCount : (countPolygonSizes P prepare 3).out[3] = (convexCycles (sheared P)).card :=
    hHist.trans hConvex.symm
  simp only [runQuadCounts, hCount, runSplitSum_correct _ _ hTable]
  rw [nonconvexCycles_card hGP' hx]

theorem runQuadCounts_steps (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (table : PartnerTable n) :
    (runQuadCounts P prepare table).steps = (countPolygonSizes P prepare 3).steps +
      16 * n * n + 16 * n + 18 := by
  simp only [runQuadCounts, runSplitSum_steps]
  omega

def runFromVisibility (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (visibility : Counted (VisibilityTables n)) : Counted (Nat × Nat) :=
  let partnerCounts := preparePartnerTable visibility.out
  let result := runQuadCounts P prepare partnerCounts.out
  ⟨result.out, visibility.steps + partnerCounts.steps + result.steps + 4⟩

theorem runFromVisibility_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (hU : ∀ p, (prepare p).out.Unambiguous) (visibility : Counted (VisibilityTables n))
    (hV : visibility.out.Models (sheared P) ((generalPosition_sheared_iff P).mpr hGP)) :
    (runFromVisibility P prepare visibility).out =
      ((convexCycles (sheared P)).card, (nonconvexCycles (sheared P)).card) :=
  runQuadCounts_correct P hGP prepare hU _ (preparePartnerTable_models (sheared_x_injective P) hV)

theorem runFromVisibility_steps (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (visibility : Counted (VisibilityTables n)) :
    (runFromVisibility P prepare visibility).steps = visibility.steps + (countPolygonSizes P prepare 3).steps +
      36 * n * n + 24 * n + 26 := by
  simp only [runFromVisibility, runQuadCounts_steps, preparePartnerTable]
  ring

end ConvexLean.EmptyQuadIncidence
