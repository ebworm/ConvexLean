import ConvexLean.PolygonReportedDAG

/-! Sum the actual fan graph constructions over the supplied visible edges. -/
namespace ConvexLean.PolygonVisibility.FanPrepare

open PathRepresentation AnchorUnion
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}
variable (F : FanModel P R) (rep : Reports P R) (hComplete : rep.Complete)

theorem sizes_over_address (A : PreparedFans F rep) :
    (∑ i : Fin (n * 2), (rankedPart F rep A hComplete (fanAddress n i).1 (fanAddress n i).2).size) = rep.edges.length := by
  exact (Fintype.sum_equiv (fanAddress n) _ _ (fun _ => rfl)).trans (rank_sizes_sum F rep A hComplete)

theorem logarithms_bound (k : ℕ) (hk : k ≤ n) : k.log2 ≤ n.log2 := by
  by_cases h : k = 0
  · simp [h]
  · exact (Nat.le_log2 (by omega : n ≠ 0)).mpr ((Nat.log2_self_le h).trans hk)

theorem part_table_cost (A : PreparedFans F rep) :
    ((partTable F rep hComplete A).toList.map (fun e => e.2.steps)).sum ≤
      14000000000 * ((rep.edges.length + 2 * n) * (n.log2 + 2)) + 16 * rep.edges.length + 24 * n := by
  let q (i : Fin (n * 2)) := rankedPart F rep A hComplete (fanAddress n i).1 (fanAddress n i).2
  let fee (i : Fin (n * 2)) := (buildPart F rep A hComplete (fanAddress n i).1 (fanAddress n i).2).steps
  have hFee (i : Fin (n * 2)) : fee i ≤ 14000000000 * ((q i).size + 1) * (n.log2 + 2) + 16 * (q i).size + 12 := by
    have hBuild := partGraphResult_steps F _ _ (q i)
    have hLog := logarithms_bound (q i).size (q i).size_le
    have hTerm := Nat.mul_le_mul_left (14000000000 * ((q i).size + 1)) (Nat.add_le_add_right hLog 2)
    change 16 * (q i).size + 4 + (partGraphResult F _ _ (q i)).steps + 4 ≤ _
    rw [← Nat.mul_assoc] at hBuild
    omega
  have hSizes : (∑ i, (q i).size) = rep.edges.length := sizes_over_address F rep hComplete A
  have hTable : ((partTable F rep hComplete A).toList.map (fun e => e.2.steps)).sum = ∑ i, fee i := by
    simp [partTable, fee, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]
  rw [hTable]
  apply (Finset.sum_le_sum (fun i _ => hFee i)).trans_eq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_one, hSizes]
  push_cast
  ring

theorem assembleReported_steps (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    (assembleReported F rep hComplete).steps ≤ 43000000000 * (rep.edges.length * (n.log2 + 2)) := by
  let m := rep.edges.length
  let A := prepareFans F rep
  have hPrepare := prepare_steps_of_covers_cycle F rep hCycle hm
  have hTable := part_table_cost F rep hComplete A.out
  have hRest : (m + 2 * n) * (n.log2 + 2) ≤ 3 * (m * (n.log2 + 2)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hM : m ≤ m * (n.log2 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hPos : 0 < m * (n.log2 + 2) := Nat.mul_pos hm (by omega)
  change A.steps + ((partTable F rep hComplete A.out).toList.map (fun e => e.2.steps)).sum + 8 * n + 4 ≤ _
  change A.steps ≤ 840 * (m * (n.log2 + 2)) at hPrepare
  dsimp only [m] at hPrepare hRest hM hPos
  omega

theorem assembleReported_size (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    let D := (assembleReported F rep hComplete).out
    let V := Vertex (fun i => Fin (vertexCount F D.parts i))
    Fintype.card V + (Finset.univ.filter (fun e : V × V => D.graph.arc e.1 e.2)).card ≤
      454000000 * (rep.edges.length * (n.log2 + 2)) := by
  let A := (prepareFans F rep).out
  let D := (assembleReported F rep hComplete).out
  let k (i : Fin (n * 2)) := (rankedPart F rep A hComplete (fanAddress n i).1 (fanAddress n i).2).size
  let size (i : Fin (n * 2)) := vertexCount F D.parts i
  let arcs (i : Fin (n * 2)) := (Finset.univ.filter (fun e : Fin (size i) × Fin (size i) =>
    (fanBranch F D.parts i).arc e.1 e.2)).card
  have hSize := allCliques_size F D.parts _ D.rankBound
  have hEach (i : Fin (n * 2)) : size i + arcs i ≤ 151122004 * (k i + 1) * (n.log2 + 2) := by
    let p := (fanAddress n i).1
    let j := (fanAddress n i).2
    let U := rankedPart F rep A hComplete p j
    have hEq : D.parts p j = (partGraphResult F p j U).out := by
      change (partAt F rep hComplete A (partTable F rep hComplete A) rfl p j).out = _
      rw [partAt_eq]
      rfl
    have hv := partGraphResult_size F p j U
    have he := partGraphResult_arcs F p j U
    have hLog := logarithms_bound U.size (rankedPart_size_le F rep A hComplete p j)
    have hTerm := Nat.mul_le_mul_left (151122004 * (U.size + 1)) (Nat.add_le_add_right hLog 2)
    change (D.parts p j).size + (Finset.univ.filter (fun e : Fin (D.parts p j).size × Fin (D.parts p j).size =>
      (D.parts p j).graph.arc e.1 e.2)).card ≤ _
    rw [hEq]
    change (partGraphResult F p j U).out.size + _ ≤ 151122004 * (U.size + 1) * (n.log2 + 2)
    exact ((Nat.add_le_add hv he).trans_eq (by ring)).trans hTerm
  let m := rep.edges.length
  have hK : (∑ i, k i) = m := sizes_over_address F rep hComplete A
  have hPartSum : (∑ i, (size i + arcs i)) ≤ 151122004 * ((m + 2 * n) * (n.log2 + 2)) := by
    apply (Finset.sum_le_sum (fun i _ => hEach i)).trans_eq
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.mul_one, hK]
    push_cast
    ring
  have hRest : (m + 2 * n) * (n.log2 + 2) ≤ 3 * (m * (n.log2 + 2)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hTotal : (∑ i, (size i + arcs i)) ≤ 453366012 * (m * (n.log2 + 2)) :=
    hPartSum.trans ((Nat.mul_le_mul_left 151122004 hRest).trans_eq (by ring))
  have hM : m ≤ m * (n.log2 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hPos : 0 < m * (n.log2 + 2) := Nat.mul_pos hm (by omega)
  dsimp only
  refine hSize.trans ?_
  change 3 + 2 * (n * 2) + (∑ i, (size i + arcs i)) ≤ _
  dsimp only [m] at hTotal hM hPos
  omega

end
end ConvexLean.PolygonVisibility.FanPrepare
