import ConvexLean.QuadRayProvider
import ConvexLean.QuadOriginalSpec
import ConvexLean.CoordinateFastShear

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open Projection (GeneralPosition)
open scoped BigOperators

noncomputable section

variable {n : Nat}

private def rayTables (Q : Input n) (hGP : GeneralPosition Q) : Counted (PartnerTable n) :=
  let reverse := reflectX Q
  let hReverse := reflectX_generalPosition Q hGP
  let visibility := assembleVisibilityTables Q hGP (fun p => prepareMeasuredCuts Q p hGP)
    (fun p => prepareMeasuredCuts reverse p hReverse) (fun p => computeRankStops reverse p hReverse)
  let counts := preparePartnerTable visibility.out
  ⟨counts.out,visibility.steps+counts.steps+4⟩

private theorem rayTables_models (Q : Input n) (hGP : GeneralPosition Q)
    (hx : Function.Injective fun p => (Q.pt p).1) : (rayTables Q hGP).out.Models Q :=
  preparePartnerTable_models hx (assembleVisibilityTables_models Q hGP _ _ _)

private theorem all_rows_steps (charge : Fin n → Nat) (K : Nat) (h : ∀ p, charge p ≤ K) :
    ((List.finRange n).map charge).sum ≤ n*K := by
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll]
  calc
    _ ≤ ∑ _ : Fin n, K := Finset.sum_le_sum (fun p _ => h p)
    _ = _ := by simp

private theorem rayTables_rate (Q : Input n) (hGP : GeneralPosition Q) :
    (rayTables Q hGP).steps ≤ 48100000*((n+1)*anchorBudget n) := by
  let Q' := reflectX Q
  let hQ' := reflectX_generalPosition Q hGP
  let full (p : Fin n) := prepareMeasuredCuts Q p hGP
  let bounded (p : Fin n) := prepareMeasuredCuts Q' p hQ'
  let stops (p : Fin n) := computeRankStops Q' p hQ'
  have hFull := all_rows_steps (fun p => (assembleFullRow Q p hGP (full p).forward (full p).reversed).steps)
    (24046000*anchorBudget n) (fun p => by
      have hWithin := prepareMeasuredCuts_within Q p hGP
      have hWork := fullRowWithin Q p hGP (full p) hWithin.forward hWithin.reversed
      have hForward := hWithin.forwardSteps
      have hReverse := hWithin.reversedSteps
      change (full p).forward.steps ≤ _ at hForward
      change (full p).reversed.steps ≤ _ at hReverse
      omega)
  have hBounded := all_rows_steps (fun p => (assembleBoundedRow Q p hGP (bounded p).forward (bounded p).reversed
    (stops p)).steps) (24047000*anchorBudget n) (fun p => by
      have hWithin := prepareMeasuredCuts_within Q' p hQ'
      have hWork := boundedRowWithin Q p hGP (bounded p) hWithin.forward hWithin.reversed
      have hForward := hWithin.forwardSteps
      have hReverse := hWithin.reversedSteps
      change (bounded p).forward.steps ≤ _ at hForward
      change (bounded p).reversed.steps ≤ _ at hReverse
      change (assembleBoundedRow Q p hGP (bounded p).forward (bounded p).reversed (stops p)).steps ≤ _ at hWork
      omega)
  have hA : n+1 ≤ anchorBudget n := Nat.le_mul_of_pos_right _ (by omega)
  have hSq : n*n ≤ (n+1)*anchorBudget n := Nat.mul_le_mul (by omega) (by omega)
  have hLin : n+1 ≤ (n+1)*anchorBudget n := Nat.le_mul_of_pos_right _ (by omega)
  change (assembleVisibilityTables Q hGP full bounded stops).steps+
    (preparePartnerTable (assembleVisibilityTables Q hGP full bounded stops).out).steps+4 ≤ _
  rw [assembleVisibilityTables_steps]
  have hCoeff : n*(24046000*anchorBudget n)+n*(24047000*anchorBudget n) ≤ 48093000*((n+1)*anchorBudget n) := by
    calc
      _ = 48093000*(n*anchorBudget n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  simp only [preparePartnerTable,Nat.mul_assoc 20 n n]
  omega

def lexForward (P : Input n) (a b : Fin n) : Prop :=
  (P.pt a).1 < (P.pt b).1 ∨ ((P.pt a).1 = (P.pt b).1 ∧ (P.pt a).2 < (P.pt b).2)

/-- Expose the diagonal table already used by the terrain quadrilateral
    counter, indexed by the original input labels. -/
def solveDiagonalTable (P : Input n) (hGP : GeneralPosition P) : Counted (PartnerTable n) :=
  let normalized := CoordinateFastShear.run P
  let h := (CoordinateFastShear.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let counts := rayTables normalized.out h
  ⟨counts.out,normalized.steps+counts.steps+4⟩

theorem solveDiagonalTable_correct (P : Input n) (hGP : GeneralPosition P) (a b : Fin n)
    (hab : lexForward P a b) :
    ((solveDiagonalTable P hGP).out.get a).get b = ((partners P true a b).card,(partners P false a b).card) := by
  let normalized := CoordinateFastShear.run P
  let h := (CoordinateFastShear.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  have hx := (CoordinateFastShear.run_out P).symm ▸ sheared_x_injective P
  have hForward : (normalized.out.pt a).1 < (normalized.out.pt b).1 := by
    change ((CoordinateFastShear.run P).out.pt a).1 < ((CoordinateFastShear.run P).out.pt b).1
    rw [CoordinateFastShear.run_out]
    rcases hab with hLT | ⟨hX,hY⟩
    · exact sheared_x_lt P a b hLT
    · exact sheared_x_lt_of_tie P a b hX hY
  have hSpec := rayTables_models normalized.out h hx a b hForward
  change ((rayTables normalized.out h).out.get a).get b = _
  rw [hSpec]
  have hPartners (pos : Bool) : partners normalized.out pos a b = partners P pos a b := by
    change partners (CoordinateFastShear.run P).out pos a b = _
    rw [CoordinateFastShear.run_out]
    ext c
    simp [partner_sheared_iff]
  rw [hPartners true,hPartners false]

theorem solveDiagonalTable_rate (P : Input n) (hGP : GeneralPosition P) :
    (solveDiagonalTable P hGP).steps ≤ 48200000*((n+1)^2*(n.log2+2)) := by
  let normalized := CoordinateFastShear.run P
  let h := (CoordinateFastShear.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  have hShear : normalized.steps ≤ 150*(n.log2+2)*(n+1) := CoordinateFastShear.run_steps P
  have hTable := rayTables_rate normalized.out h
  have hSize : (n+1)*anchorBudget n = (n+1)^2*(n.log2+2) := by unfold anchorBudget; ring
  have hProduct : 150*(n.log2+2)*(n+1) ≤ 150*((n+1)^2*(n.log2+2)) := by
    rw [show 150*(n.log2+2)*(n+1) = 150*((n+1)*(n.log2+2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by nlinarith))
  have hOne : 1 ≤ (n+1)^2*(n.log2+2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [hSize] at hTable
  change normalized.steps+(rayTables normalized.out h).steps+4 ≤ _
  omega

end
end ConvexLean.EmptyQuadIncidence
