import ConvexLean.EmptyTriangleMinimumPlan
import ConvexLean.EmptySparseApplications

namespace ConvexLean.EmptyTriangleMinimum

open Cost (Counted)
open EmptyTriangleDualRanks (ComparisonData DualRows arrangeClockwise arrangeClockwise_correct
  arrangeClockwise_quadratic_rate arrangeClockwise_triangle_rate countFromDualRows countFromDualRows_correct
  countFromDualRows_rate countSizesFromDualRows countSizesFromDualRows_correct countSizesFromDualRows_rate anchorInput)
open EmptyTriangleSparseLayer (emptyTriangles quadratic_preprocessing_absorbed)

variable {n : Nat} {P : Input n}

def threshold (n : Nat) : Nat := (n+1)*((n+1)*(n.log2+2))

theorem square_le_threshold (n : Nat) : (n+1)^2 ≤ threshold n := by
  rw [threshold,← Nat.mul_assoc,Nat.pow_two]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem threshold_positive (n : Nat) : 1 ≤ threshold n :=
  (Nat.one_le_pow _ _ (Nat.succ_pos n)).trans (square_le_threshold n)

theorem square_le_triangles (d : ComparisonData P) (D : DualRows P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) : (n+1)^2 ≤ 10*(emptyTriangles P).card+14 := by
  have hN := quadratic_preprocessing_absorbed (anchorInput d D) hGP hx
  have hSquare (n : Nat) : (n+1)^2 ≤ 2*(n*n)+2 := by
    cases n with
    | zero => decide
    | succ k => nlinarith [Nat.zero_le (k*k)]
  exact (hSquare n).trans (by omega)

structure Plan (n : Nat) where
  rows : Vector (List (Fin n)) n
  useBae : Bool

def plan (d : ComparisonData P) : Counted (Plan n) :=
  let rows := arrangeClockwise d
  let decision := scanPlan d rows.out.get (List.finRange n) (threshold n)
  ⟨⟨rows.out,decision.out⟩,rows.steps+decision.steps+12⟩

theorem plan_certified (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    ∃ D : DualRows P, D.row = (plan d).out.rows.get ∧
      (plan d).steps ≤ 22000*((emptyTriangles P).card+1) ∧
      (plan d).steps ≤ 2000*threshold n ∧
      ((plan d).out.useBae = true → (emptyTriangles P).card ≤ threshold n) ∧
      ((plan d).out.useBae = false → threshold n ≤ 2*(emptyTriangles P).card) := by
  obtain ⟨D,hRows⟩ := arrangeClockwise_correct d hGP hx
  have hEq := funext hRows
  let work := totalWork d D.row (List.finRange n)
  let B := threshold n
  let T := (emptyTriangles P).card
  have hWork := totalWork_triangles d D hGP hx
  change work ≤ 2*T ∧ 2*T ≤ work+n*n at hWork
  have hScan := scanPlan_rate d D.row (List.finRange n) B (dualRow_length_le D) (preparedSize_le d D)
  rw [List.length_finRange] at hScan
  have hSpec := scanPlan_spec d D.row (List.finRange n) B
  have hUse : (plan d).out.useBae = decide (work ≤ B) := by
    change (scanPlan d (arrangeClockwise d).out.get (List.finRange n) B).out = _
    rw [← hEq,hSpec]
  have hBound : (plan d).steps ≤ (arrangeClockwise d).steps+64*min B work+100*(n+1)^2+16 := by
    have hMetadata : (88*n+60)*n ≤ 100*(n+1)^2 := by nlinarith
    change (arrangeClockwise d).steps+(scanPlan d (arrangeClockwise d).out.get (List.finRange n) B).steps+12 ≤ _
    rw [← hEq]
    omega
  have hSquareT := square_le_triangles d D hGP hx
  have hSquareB : (n+1)^2 ≤ B := square_le_threshold n
  have hPositive : 1 ≤ B := threshold_positive n
  have hSizeB : n*n ≤ B := (by nlinarith : n*n ≤ (n+1)^2).trans hSquareB
  have hPrepareT := arrangeClockwise_triangle_rate d hGP hx
  have hPrepareB := arrangeClockwise_quadratic_rate d hGP hx
  refine ⟨D,hEq,?_,?_,?_,?_⟩
  · have hMin := (Nat.min_le_right B work).trans hWork.1
    change (plan d).steps ≤ 22000*(T+1)
    omega
  · have hMin := Nat.min_le_left B work
    change (plan d).steps ≤ 2000*B
    omega
  · intro chosen
    have hChosen : work ≤ B := of_decide_eq_true (hUse.symm.trans chosen)
    show T ≤ B
    omega
  · intro chosen
    have hChosen : ¬ work ≤ B := fun he => Bool.noConfusion ((decide_eq_true he).symm.trans (hUse.symm.trans chosen))
    show B ≤ 2*T
    omega

private theorem terrain_count_budget (P : Input n) (hGP : Projection.GeneralPosition P) :
    (EmptySparseMeasured.count P hGP).steps ≤ 16000000000*threshold n := by
  have hCost := EmptySparseMeasured.count_steps P hGP
  have hMain : n*(15300000000*((n+1)*(n.log2+2))) ≤ 15300000000*threshold n := by
    calc
      _ = 15300000000*(n*((n+1)*(n.log2+2))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hBase := square_le_threshold n
  have hFixed : 64*n*n+16*n+38 ≤ 118*(n+1)^2 := by nlinarith
  change (EmptySparseMeasured.count P hGP).steps ≤ 64*n*n+16*n+38+n*(15300000000*((n+1)*(n.log2+2))) at hCost
  omega

noncomputable def countMinimum (d : ComparisonData P) (hGP : Projection.GeneralPosition P) : Counted Nat :=
  let selection := plan d
  let counted := if selection.out.useBae then countFromDualRows d selection.out.rows.get
    else EmptySparseMeasured.count P hGP
  ⟨counted.out,selection.steps+counted.steps+8⟩

theorem countMinimum_correct (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) : (countMinimum d hGP).out = (EmptyDagSolve.actualPolygons P).card := by
  obtain ⟨D,hRows,_,_,_,_⟩ := plan_certified d hGP hx
  have hOutput := countFromDualRows_correct d D hGP hx
  rw [hRows] at hOutput
  by_cases chosen : (plan d).out.useBae = true
  · simpa [countMinimum,chosen] using hOutput
  · simpa [countMinimum,chosen] using EmptySparseMeasured.count_correct P hGP

theorem countMinimum_rate (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (countMinimum d hGP).steps ≤ 32100000000*min ((emptyTriangles P).card+1) (threshold n) := by
  obtain ⟨D,hRows,hPrepT,hPrepB,hSmall,hLarge⟩ := plan_certified d hGP hx
  have hResult := countFromDualRows_rate d D hGP hx
  rw [hRows] at hResult
  have hPositive := threshold_positive n
  have both : (countMinimum d hGP).steps ≤ 32100000000*((emptyTriangles P).card+1) ∧
      (countMinimum d hGP).steps ≤ 32100000000*threshold n := by
    by_cases chosen : (plan d).out.useBae = true
    · have hSmall := hSmall chosen
      simp only [countMinimum,ite_eq_left chosen]
      omega
    · have hLarge := hLarge (Bool.eq_false_of_not_eq_true chosen)
      have hTerrain := terrain_count_budget P hGP
      simp only [countMinimum,ite_eq_right chosen]
      omega
  rcases le_total ((emptyTriangles P).card+1) (threshold n) with h | h
  · rw [Nat.min_eq_left h]
    exact both.1
  · rw [Nat.min_eq_right h]
    exact both.2

end ConvexLean.EmptyTriangleMinimum
