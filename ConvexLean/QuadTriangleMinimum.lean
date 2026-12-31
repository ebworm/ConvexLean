import ConvexLean.QuadTriangleTable

namespace ConvexLean.EmptyQuadIncidence

open Cost (Counted)
open EmptyTriangleDualRanks (ComparisonData DualRows anchorInput countSizesFromDualRows
  countSizesFromDualRows_correct countSizesFromDualRows_rate)
open EmptyTriangleMinimum (plan plan_certified realComparisons realComparisons_steps threshold
  threshold_positive square_le_threshold square_le_triangles)
open EmptyTriangleSparseLayer (emptyTriangles all_anchor_triangles_cover_input quadratic_preprocessing_absorbed)
open Projection (GeneralPosition)

noncomputable section

variable {n : Nat} {P : Input n}

def countFromTriangleRows (d : ComparisonData P) (rows : Fin n → List (Fin n)) : Counted (Nat × Nat) :=
  let histogram := countSizesFromDualRows d rows 1
  let table := trianglePartnerTable d rows
  let glued := runSplitSum P table.out
  let convex := histogram.out[0]?.getD 0
  ⟨(convex,glued.out-2*convex),histogram.steps+table.steps+glued.steps+10⟩

theorem countFromTriangleRows_correct (d : ComparisonData P) (D : DualRows P) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (countFromTriangleRows d D.row).out = ((convexCycles P).card,(nonconvexCycles P).card) := by
  have hTable := trianglePartnerTable_correct d D hGP hx
  have hConvex := (countSizesFromDualRows_correct d D hGP hx 1 1 (by decide)).trans (convexCycles_card hGP hx).symm
  have hTotal := runSplitSum_correct P (trianglePartnerTable d D.row).out hTable
  change (countSizesFromDualRows d D.row 1).out[0]?.getD 0 = _ at hConvex
  simp only [countFromTriangleRows,hConvex,hTotal,nonconvexCycles_card hGP hx]

theorem countFromTriangleRows_rate (d : ComparisonData P) (D : DualRows P) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (countFromTriangleRows d D.row).steps ≤ 3000*((emptyTriangles P).card+1) := by
  have hHist := countSizesFromDualRows_rate d D hGP hx 1
  have hTable := trianglePartnerTable_rate d D hGP hx
  have hGlued := runSplitSum_steps P (trianglePartnerTable d D.row).out
  have hSq := quadratic_preprocessing_absorbed (anchorInput d D) hGP hx
  have hN := all_anchor_triangles_cover_input (anchorInput d D) hGP hx
  simp only [Nat.mul_assoc 100 n n] at hTable
  simp only [Nat.mul_assoc 16 n n] at hGlued
  change (countSizesFromDualRows d D.row 1).steps+(trianglePartnerTable d D.row).steps+
    (runSplitSum P (trianglePartnerTable d D.row).out).steps+10 ≤ _
  omega

private theorem sparseQuad_threshold (P : Input n) (hGP : GeneralPosition P) :
    (solveSparseQuadCounts P hGP).steps ≤ 19100000000*threshold n := by
  have h := solveSparseQuadCounts_steps P hGP
  change (solveSparseQuadCounts P hGP).steps ≤ 64*n*n+16*n+36+19048093160*threshold n at h
  have hSq := square_le_threshold n
  have hOver : 64*n*n+16*n+36 ≤ 116*(n+1)^2 := by nlinarith
  omega

/-- Use the bounded report prefix for branch selection, then compute both
    cycle counts from incidences or invoke the terrain solver. -/
def countMinimumQuad (P : Input n) (hGP : GeneralPosition P) : Counted (Nat × Nat) :=
  let shear := CoordinateCost.run P
  let hx := (CoordinateCost.run_out P).symm ▸ sheared_x_injective P
  let data := realComparisons shear.out hx
  let schedule := plan data.out
  let counted := if schedule.out.useBae then countFromTriangleRows data.out schedule.out.rows.get
    else solveSparseQuadCounts P hGP
  ⟨counted.out,shear.steps+data.steps+schedule.steps+counted.steps+12⟩

theorem countMinimumQuad_correct (P : Input n) (hGP : GeneralPosition P) :
    (countMinimumQuad P hGP).out = ((geometricConvexCycles P).card,(geometricNonconvexCycles P).card) := by
  let shear := CoordinateCost.run P
  let hx := (CoordinateCost.run_out P).symm ▸ sheared_x_injective P
  let data := realComparisons shear.out hx
  let h := (CoordinateCost.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  obtain ⟨D,hRows,_,_,_,_⟩ := plan_certified data.out h hx
  change (if (plan data.out).out.useBae then countFromTriangleRows data.out (plan data.out).out.rows.get
    else solveSparseQuadCounts P hGP).out = _
  by_cases hChosen : (plan data.out).out.useBae = true
  · rw [ite_eq_left hChosen,← hRows,countFromTriangleRows_correct _ _ h hx]
    rw [CoordinateCost.run_out,geometricConvexCycles_eq,geometricNonconvexCycles_eq]
  · rw [ite_eq_right hChosen,solveSparseQuadCounts_correct]

theorem countMinimumQuad_rate (P : Input n) (hGP : GeneralPosition P) :
    (countMinimumQuad P hGP).steps ≤ 38300000000*min ((emptyTriangles P).card+1) (threshold n) := by
  let shear := CoordinateCost.run P
  let hx := (CoordinateCost.run_out P).symm ▸ sheared_x_injective P
  let data := realComparisons shear.out hx
  let h := (CoordinateCost.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let T := (emptyTriangles P).card
  let B := threshold n
  have hT : emptyTriangles shear.out = emptyTriangles P := by
    unfold emptyTriangles
    rw [CoordinateCost.run_out,EmptyDagSolve.actualPolygons_sheared]
  obtain ⟨D,hRows,hPlanT,hPlanB,hSmall,hLarge⟩ := plan_certified data.out h hx
  rw [hT] at hPlanT hSmall hLarge
  have hDirect := countFromTriangleRows_rate data.out D h hx
  rw [hRows,hT] at hDirect
  have hSquare := square_le_triangles data.out D h hx
  rw [hT] at hSquare
  have hThreshold := square_le_threshold n
  have hPos := threshold_positive n
  have hShear : shear.steps ≤ 100*(n+1)^2 := CoordinateCost.run_steps P
  have hRanks := realComparisons_steps shear.out hx
  have hTerrain := sparseQuad_threshold P hGP
  let result := if (plan data.out).out.useBae then countFromTriangleRows data.out (plan data.out).out.rows.get
    else solveSparseQuadCounts P hGP
  have both : (countMinimumQuad P hGP).steps ≤ 38300000000*(T+1) ∧
      (countMinimumQuad P hGP).steps ≤ 38300000000*B := by
    change shear.steps+data.steps+(plan data.out).steps+result.steps+12 ≤ _ ∧
      shear.steps+data.steps+(plan data.out).steps+result.steps+12 ≤ _
    change data.steps ≤ _ at hRanks
    by_cases chosen : (plan data.out).out.useBae = true
    · have hTB := hSmall chosen
      simp only [result,ite_eq_left chosen]
      omega
    · have hBT := hLarge (Bool.eq_false_of_not_eq_true chosen)
      simp only [result,ite_eq_right chosen]
      omega
  rcases le_total (T+1) B with hTB | hBT
  · rw [Nat.min_eq_left hTB]
    exact both.1
  · rw [Nat.min_eq_right hBT]
    exact both.2

theorem countMinimumQuad_registers (P : Input n) (hGP : GeneralPosition P) {bits : Nat}
    (hBits : n ≤ 2^bits) :
    let counts := (countMinimumQuad P hGP).out
    2*counts.1+counts.2 < 2^(4*bits+1) := by
  dsimp only
  rw [countMinimumQuad_correct,geometricConvexCycles_eq,geometricNonconvexCycles_eq]
  rw [← two_convex_add_nonconvex ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P)]
  exact gluing_count_bits (sheared P) hBits

end
end ConvexLean.EmptyQuadIncidence
