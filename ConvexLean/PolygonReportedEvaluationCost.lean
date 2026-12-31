import ConvexLean.PolygonReportedCosts
import ConvexLean.PolygonReportedEvaluate

/-! Bounds for counted evaluation of the retained visibility fan table. -/
namespace ConvexLean.PolygonVisibility.FanPrepare

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}
variable (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete)

private theorem evaluation_cost
    (fee : (p : Fin n) → (j : Bool) → PartGraphResult F p j → ℕ)
    (hFee : ∀ p j A, fee p j A ≤ 40 * A.size + 12 * A.index.arcCount + 23) :
    let D := (assembleReported F rep complete).out
    ((List.finRange (n * 2)).map fun i => fee (fanAddress n i).1 (fanAddress n i).2 (D.part i)).sum ≤
      1844880160 * ((rep.edges.length + 2 * n) * (n.log2 + 2)) + 46 * n := by
  intro D
  let A := (prepareFans F rep).out
  let k (i : Fin (n * 2)) := (rankedPart F rep A complete (fanAddress n i).1 (fanAddress n i).2).size
  let charge (i : Fin (n * 2)) := fee (fanAddress n i).1 (fanAddress n i).2 (D.part i)
  have hBound (i : Fin (n * 2)) : charge i ≤ 1844880160 * ((k i + 1) * (n.log2 + 2)) + 23 := by
    let p := (fanAddress n i).1
    let j := (fanAddress n i).2
    let U := rankedPart F rep A complete p j
    let graph := (partGraphResult F p j U).out
    have hGraph : D.part i = graph := by
      change (partAt F rep complete A (partTable F rep complete A) rfl p j).out = _
      rw [partAt_eq]
      rfl
    have hv := Nat.mul_le_mul_left 40 (partGraphResult_size F p j U)
    have he := Nat.mul_le_mul_left 12 (partGraphResult_index_arcs F p j U)
    have hLog := logarithms_bound U.size (rankedPart_size_le F rep A complete p j)
    have hProd := Nat.mul_le_mul_left (1844880160 * (U.size + 1)) (Nat.add_le_add_right hLog 2)
    change fee p j (D.part i) ≤ 1844880160 * ((U.size + 1) * (n.log2 + 2)) + 23
    rw [hGraph]
    calc
      _ ≤ 40 * graph.size + 12 * graph.index.arcCount + 23 := hFee _ _ _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add hv he) _
      _ = 1844880160 * (U.size + 1) * (U.size.log2 + 2) + 23 := by ring
      _ ≤ 1844880160 * (U.size + 1) * (n.log2 + 2) + 23 := Nat.add_le_add_right hProd _
      _ = _ := by rw [Nat.mul_assoc]
  have hSizes : (∑ i, k i) = rep.edges.length := sizes_over_address F rep complete A
  have hAll : (List.finRange (n * 2)).toFinset = Finset.univ := by ext i; simp
  change ((List.finRange (n * 2)).map charge).sum ≤ _
  rw [← List.sum_toFinset _ (List.nodup_finRange _), hAll]
  apply (Finset.sum_le_sum (fun i _ => hBound i)).trans_eq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_one, hSizes]
  push_cast
  ring

private theorem evaluation_le (rep : Reports P R) (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    1844880160 * ((rep.edges.length + 2 * n) * (n.log2 + 2)) + 46 * n + 2 ≤
      5600000000 * (rep.edges.length * (n.log2 + 2)) := by
  have hRest : (rep.edges.length + 2 * n) * (n.log2 + 2) ≤ 3 * (rep.edges.length * (n.log2 + 2)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hM := Nat.le_mul_of_pos_right rep.edges.length (by omega : 0 < n.log2 + 2)
  omega

theorem countReported_steps (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    (countReported F rep complete).steps ≤ 48600000000 * (rep.edges.length * (n.log2 + 2)) := by
  have hPrep := assembleReported_steps F rep complete hCycle hm
  have hCount := evaluation_cost F rep complete (fun _ _ A => A.count.steps + 4) (fun p j A => by
    rw [PartGraphResult.count_steps]
    omega)
  have hEval := evaluation_le rep hCycle hm
  dsimp only at hCount
  simp only [countReported, ReportedDAG.count, List.map_map, Function.comp_def]
  omega

theorem optimizeReported_steps (w : Fin n → ℝ) (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    (optimizeReported F rep complete w).steps ≤ 48600000000 * (rep.edges.length * (n.log2 + 2)) := by
  have hPrep := assembleReported_steps F rep complete hCycle hm
  have hBest := evaluation_cost F rep complete (fun _ _ A => (A.best w).steps + 5) (fun p j A => by
    exact Nat.add_le_add_right (A.best_steps w) 5)
  have hEval := evaluation_le rep hCycle hm
  dsimp only at hBest
  simp only [optimizeReported, ReportedDAG.best, List.map_map, Function.comp_def]
  omega

end
end ConvexLean.PolygonVisibility.FanPrepare
