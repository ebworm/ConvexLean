import ConvexLean.EmptyTriangleMinimumCounter

namespace ConvexLean.EmptyTriangleMinimum

open Cost (Counted)
open EmptyTriangleDualRanks (ComparisonData countSizesFromDualRows countSizesFromDualRows_correct countSizesFromDualRows_rate)
open EmptyTriangleSparseLayer (emptyTriangles)

variable {n : Nat} {P : Input n}

private noncomputable def terrainSizes (P : Input n) (hGP : Projection.GeneralPosition P) (cap : Nat) : Counted (List Nat) :=
  let hist := EmptySparseMeasured.histogram P hGP (cap+2)
  let counts := (List.finRange (cap+1)).reverse.map fun i => hist.out[i.val+2]'(by have := i.isLt; omega)
  ⟨counts,hist.steps+16*(cap+1)+8⟩

private theorem terrainSizes_correct (P : Input n) (hGP : Projection.GeneralPosition P) (cap k : Nat) (hk : k ≤ cap) :
    (terrainSizes P hGP cap).out[cap-k]?.getD 0 =
      ((EmptyDagSolve.actualPolygons P).filter fun s => s.card = k+3).card := by
  let hist := EmptySparseMeasured.histogram P hGP (cap+2)
  let sizes := (List.finRange (cap+1)).reverse
  have hSize (i : Fin (cap+1)) : i.val+2 < cap+2+1 := by have := i.isLt; omega
  let read (i : Fin (cap+1)) := hist.out[i.val+2]'(hSize i)
  have hi : cap-k < (sizes.map read).length := by simp [sizes]
  change (sizes.map read)[cap-k]?.getD 0 = _
  rw [List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_map]
  have hIndex : sizes[cap-k]'(by simpa using hi) = ⟨k,Nat.lt_succ_of_le hk⟩ := by
    apply Fin.ext
    simp only [sizes,List.getElem_reverse,List.length_finRange,List.getElem_finRange]
    change cap+1-1-(cap-k) = k
    omega
  rw [hIndex]
  let j : Fin (cap+2+1) := ⟨k+2,by omega⟩
  simpa [read,hist,j,Nat.add_assoc] using EmptySparseMeasured.histogram_correct P hGP (cap+2) j

private theorem terrainSizes_budget (P : Input n) (hGP : Projection.GeneralPosition P) (cap : Nat) :
    (terrainSizes P hGP cap).steps ≤ 47000000000*((cap+1)*threshold n) := by
  let K := cap+1
  let B := threshold n
  have hK : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le cap)
  have hB : 1 ≤ B := threshold_positive n
  have hCost := EmptySparseMeasured.histogram_steps P hGP (cap+2)
  have hCap : cap+2+1 ≤ 3*K := by dsimp [K]; omega
  have hN : n*((n+1)*(n.log2+2)) ≤ B := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hMain : n*((cap+2+1)*(15400000000*((n+1)*(n.log2+2)))) ≤ 46200000000*(K*B) := by
    calc
      _ = 15400000000*((cap+2+1)*(n*((n+1)*(n.log2+2)))) := by ring
      _ ≤ 15400000000*((3*K)*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hCap hN)
      _ = _ := by ring
  have hFixed : 64*n*n+16*n+38 ≤ 118*(n+1)^2 := by nlinarith
  have hB1 : B ≤ K*B := Nat.le_mul_of_pos_left _ (by omega)
  have hK1 : K ≤ K*B := Nat.le_mul_of_pos_right _ (by omega)
  have hSquare : (n+1)^2 ≤ K*B := (square_le_threshold n).trans hB1
  change (EmptySparseMeasured.histogram P hGP (cap+2)).steps ≤
    64*n*n+16*n+38+2*(cap+2+1)+n*((cap+2+1)*(15400000000*((n+1)*(n.log2+2)))) at hCost
  change (EmptySparseMeasured.histogram P hGP (cap+2)).steps+16*K+8 ≤ 47000000000*(K*B)
  omega

noncomputable def histogramMinimum (d : ComparisonData P) (hGP : Projection.GeneralPosition P) (cap : Nat) : Counted (List Nat) :=
  let selection := plan d
  let counted := if selection.out.useBae then countSizesFromDualRows d selection.out.rows.get cap
    else terrainSizes P hGP cap
  ⟨counted.out,selection.steps+counted.steps+8⟩

theorem histogramMinimum_correct (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap k : Nat) (hk : k ≤ cap) :
    (histogramMinimum d hGP cap).out[cap-k]?.getD 0 =
      ((EmptyDagSolve.actualPolygons P).filter fun s => s.card = k+3).card := by
  obtain ⟨D,hRows,_,_,_,_⟩ := plan_certified d hGP hx
  have hOutput := countSizesFromDualRows_correct d D hGP hx cap k hk
  rw [hRows] at hOutput
  by_cases chosen : (plan d).out.useBae = true
  · simpa [histogramMinimum,chosen] using hOutput
  · simpa [histogramMinimum,chosen] using terrainSizes_correct P hGP cap k hk

theorem histogramMinimum_rate (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap : Nat) :
    (histogramMinimum d hGP cap).steps ≤ 95000000000*((cap+1)*min ((emptyTriangles P).card+1) (threshold n)) := by
  obtain ⟨D,hRows,hPrepT,hPrepB,hSmall,hLarge⟩ := plan_certified d hGP hx
  have hResult := countSizesFromDualRows_rate d D hGP hx cap
  rw [hRows] at hResult
  let K := cap+1
  let T := (emptyTriangles P).card
  let B := threshold n
  have hK : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le cap)
  have hB : 1 ≤ B := threshold_positive n
  have hBT : B ≤ K*B := Nat.le_mul_of_pos_left _ (by omega)
  have hTT : T+1 ≤ K*(T+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hPos : 1 ≤ K*(T+1) := by omega
  have hPosB : 1 ≤ K*B := hB.trans hBT
  have hPrepB' : (plan d).steps ≤ 2000*(K*B) := hPrepB.trans (Nat.mul_le_mul_left _ hBT)
  have hPrepT' : (plan d).steps ≤ 22000*(K*(T+1)) := hPrepT.trans (Nat.mul_le_mul_left _ hTT)
  have both : (histogramMinimum d hGP cap).steps ≤ 95000000000*(K*(T+1)) ∧
      (histogramMinimum d hGP cap).steps ≤ 95000000000*(K*B) := by
    by_cases chosen : (plan d).out.useBae = true
    · have hSmall : T ≤ B := hSmall chosen
      have hOne : 636*T+568 ≤ 1204*(T+1) := by omega
      have hTwo : 636*T+568 ≤ 1204*B := by omega
      have hCostT : (countSizesFromDualRows d (plan d).out.rows.get cap).steps ≤ 1204*(K*(T+1)) := by
        have h := hResult.trans (Nat.mul_le_mul_left K hOne)
        simpa only [Nat.mul_assoc,Nat.mul_left_comm] using h
      have hCostB : (countSizesFromDualRows d (plan d).out.rows.get cap).steps ≤ 1204*(K*B) := by
        have h := hResult.trans (Nat.mul_le_mul_left K hTwo)
        simpa only [Nat.mul_assoc,Nat.mul_left_comm] using h
      simp only [histogramMinimum,ite_eq_left chosen]
      omega
    · have hLarge : B ≤ 2*T := hLarge (Bool.eq_false_of_not_eq_true chosen)
      have hTerrain := terrainSizes_budget P hGP cap
      have hBudget : K*B ≤ 2*(K*(T+1)) := by
        calc
          _ ≤ K*(2*T) := Nat.mul_le_mul_left _ hLarge
          _ = 2*(K*T) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have hTerrainT := hTerrain.trans (Nat.mul_le_mul_left 47000000000 hBudget)
      simp only [histogramMinimum,ite_eq_right chosen]
      change (terrainSizes P hGP cap).steps ≤ 47000000000*(K*B) at hTerrain
      rw [← Nat.mul_assoc] at hTerrainT
      omega
  change _ ≤ 95000000000*(K*min (T+1) B)
  rcases le_total (T+1) B with h | h
  · rw [Nat.min_eq_left h]
    exact both.1
  · rw [Nat.min_eq_right h]
    exact both.2

end ConvexLean.EmptyTriangleMinimum
