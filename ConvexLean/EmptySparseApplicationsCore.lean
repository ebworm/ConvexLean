import ConvexLean.EmptyDenseMeasured
import ConvexLean.EmptyPolygonSizes
import ConvexLean.EmptyWeightedSolve
import ConvexLean.EmptyVertexIncidence

/-! Aggregate bounds for exact counting, size histograms, signed-weight
optimization and vertex incidences using a measured anchor provider. -/

noncomputable section

namespace ConvexLean.EmptySparseApplicationsCore

open Cost (Counted)
open Projection (GeneralPosition)
open EmptyDagSolve (AnchorDAG WeightedCandidate totalWeight actualPolygons countPolygons countPolygonSizes
  countAnchors countAnchors_spec countSizesFrom countSizesFrom_spec weightedSolve weightedScan weightedScan_steps
  incidencePolygons incidenceAnchors incidenceAnchors_steps)
open scoped BigOperators Classical

variable {n : Nat}

abbrev budget (n : Nat) := (n + 1) * (n.log2 + 2)

structure Provider (P : Input n) where
  prepare : {Q : Input n // Q = sheared P} → (p : Fin n) → Counted (AnchorDAG (sheared P) p)
  unambiguous : ∀ memo p, (prepare memo p).out.Unambiguous
  bounds : ∀ memo p, (prepare memo p).steps ≤ 14000000210 * budget n ∧
    (prepare memo p).out.size ≤ 1122010 * budget n ∧ (prepare memo p).out.dag.arcCount ≤ 150000000 * budget n

private theorem budget_ge (n : Nat) : n + 1 ≤ budget n := Nat.le_mul_of_pos_right _ (by omega)

private theorem sumRowCharges (f : Fin n → Nat) (B : Nat) (h : ∀ p, f p ≤ B) (xs : List (Fin n)) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h p) ih).trans_eq (Nat.add_comm ..)

def count (P : Input n) (F : Provider P) : Counted Nat :=
  let memo := EmptyDenseSolve.memoSheared P
  let r := countPolygons P (F.prepare memo.out)
  ⟨r.out, memo.steps + r.steps + 4⟩

theorem count_correct (P : Input n) (hGP : GeneralPosition P) (F : Provider P) : (count P F).out = (actualPolygons P).card :=
  EmptyDagSolve.countPolygons_correct P hGP _ (F.unambiguous _)

theorem count_steps (P : Input n) (F : Provider P) :
    (count P F).steps ≤ 64 * n * n + 16 * n + 38 + n * (15300000000 * budget n) := by
  let memo := EmptyDenseSolve.memoSheared P
  let prep := F.prepare memo.out
  let fee := fun p => (prep p).steps + 16 * (prep p).out.size + 8 * (prep p).out.dag.arcCount + 6
  have hEach (p : Fin n) : fee p ≤ 15300000000 * budget n := by
    obtain ⟨hP, hN, hA⟩ := F.bounds memo.out p
    change (prep p).steps ≤ 14000000210 * budget n at hP
    change (prep p).out.size ≤ 1122010 * budget n at hN
    change (prep p).out.dag.arcCount ≤ 150000000 * budget n at hA
    have hB := budget_ge n
    change (prep p).steps + 16 * (prep p).out.size + 8 * (prep p).out.dag.arcCount + 6 ≤ _
    omega
  have h := sumRowCharges fee _ hEach (List.finRange n)
  rw [List.length_finRange] at h
  change 64 * n * n + 16 * n + 32 + (countAnchors prep (List.finRange n)).steps + 4 ≤ _
  have hCharged := (countAnchors_spec prep (List.finRange n)).2
  change (countAnchors prep (List.finRange n)).steps = ((List.finRange n).map fee).sum + 2 at hCharged
  rw [hCharged]
  omega

def histogram (P : Input n) (F : Provider P) (cap : Nat) : Counted (Vector Nat (cap + 1)) :=
  let memo := EmptyDenseSolve.memoSheared P
  let r := countPolygonSizes P (F.prepare memo.out) cap
  ⟨r.out, memo.steps + r.steps + 4⟩

theorem histogram_correct (P : Input n) (hGP : GeneralPosition P) (F : Provider P) (cap : Nat) (k : Fin (cap + 1)) :
    (histogram P F cap).out[k.val]'k.isLt = ((actualPolygons P).filter fun s => s.card = k.val + 1).card :=
  EmptyDagSolve.countPolygonSizes_correct P hGP _ (F.unambiguous _) cap k

theorem histogram_steps (P : Input n) (F : Provider P) (cap : Nat) :
    (histogram P F cap).steps ≤ 64 * n * n + 16 * n + 38 + 2 * (cap + 1) +
      n * ((cap + 1) * (15400000000 * budget n)) := by
  let memo := EmptyDenseSolve.memoSheared P
  let prep := F.prepare memo.out
  let fee := fun p => (prep p).steps + (cap + 1) * (16 * (prep p).out.size + 8 * (prep p).out.dag.arcCount + 9) + 6
  have hEach (p : Fin n) : fee p ≤ (cap + 1) * (15400000000 * budget n) := by
    obtain ⟨hP, hN, hA⟩ := F.bounds memo.out p
    change (prep p).steps ≤ 14000000210 * budget n at hP
    change (prep p).out.size ≤ 1122010 * budget n at hN
    change (prep p).out.dag.arcCount ≤ 150000000 * budget n at hA
    have hB := budget_ge n
    have hCell : 16 * (prep p).out.size + 8 * (prep p).out.dag.arcCount + 9 ≤ 1300000000 * budget n := by omega
    have hPrepare : (prep p).steps + 6 ≤ 14100000000 * budget n := by omega
    calc
      _ ≤ (cap + 1) * (1300000000 * budget n) + 14100000000 * budget n := by
        have h := Nat.mul_le_mul_left (cap + 1) hCell
        unfold fee
        omega
      _ ≤ (cap + 1) * (1300000000 * budget n) + (cap + 1) * (14100000000 * budget n) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
      _ = _ := by ring
  have h := sumRowCharges fee _ hEach (List.finRange n)
  rw [List.length_finRange] at h
  change 64 * n * n + 16 * n + 32 + (countSizesFrom prep cap (List.finRange n)).steps + 4 ≤ _
  have hCharged := (countSizesFrom_spec prep cap (List.finRange n)).2
  change (countSizesFrom prep cap (List.finRange n)).steps =
    ((List.finRange n).map fee).sum + 2 * (cap + 1) + 2 at hCharged
  rw [hCharged]
  omega

def optimizeWeight (P : Input n) (F : Provider P) (weight : Fin n → ℝ) :
    Counted (Option (WeightedCandidate n)) :=
  let memo := EmptyDenseSolve.memoSheared P
  let r := weightedSolve P (F.prepare memo.out) weight
  ⟨r.out, memo.steps + r.steps + 4⟩

theorem optimizeWeight_correct (P : Input n) (hGP : GeneralPosition P) (F : Provider P) (weight : Fin n → ℝ) :
    match (optimizeWeight P F weight).out with
    | none => ¬ ∃ s : Finset (Fin n), 3 ≤ s.card ∧ InEmptyConvexPosition P s
    | some (vs, score) =>
      vs.Nodup ∧ CCW P vs ∧ 3 ≤ vs.length ∧ InEmptyConvexPosition P vs.toFinset ∧
      score = totalWeight weight vs ∧
      ∀ s : Finset (Fin n), 3 ≤ s.card → InEmptyConvexPosition P s → (∑ v ∈ s, weight v) ≤ score :=
  EmptyDagSolve.weightedSolve_correct P hGP _ weight

theorem optimizeWeight_steps (P : Input n) (F : Provider P) (weight : Fin n → ℝ) :
    (optimizeWeight P F weight).steps ≤ 64 * n * n + 16 * n + 38 + n * (16000000000 * budget n) := by
  let memo := EmptyDenseSolve.memoSheared P
  let prep := F.prepare memo.out
  let fee := fun p => (prep p).steps + 42 * (prep p).out.size + 12 * (prep p).out.dag.arcCount + 32
  have hEach (p : Fin n) : fee p ≤ 16000000000 * budget n := by
    obtain ⟨hP, hN, hA⟩ := F.bounds memo.out p
    change (prep p).steps ≤ 14000000210 * budget n at hP
    change (prep p).out.size ≤ 1122010 * budget n at hN
    change (prep p).out.dag.arcCount ≤ 150000000 * budget n at hA
    have hB := budget_ge n
    change (prep p).steps + 42 * (prep p).out.size + 12 * (prep p).out.dag.arcCount + 32 ≤ _
    omega
  have h := sumRowCharges fee _ hEach (List.finRange n)
  rw [List.length_finRange] at h
  have hCost := weightedScan_steps prep weight (List.finRange n)
  change (weightedScan prep weight (List.finRange n)).steps ≤ ((List.finRange n).map fee).sum + 2 at hCost
  change 64 * n * n + 16 * n + 32 + (weightedScan prep weight (List.finRange n)).steps + 4 ≤ _
  omega

def incidences (P : Input n) (F : Provider P) : Counted (Vector Nat n) :=
  let memo := EmptyDenseSolve.memoSheared P
  let r := incidencePolygons P (F.prepare memo.out)
  ⟨r.out, memo.steps + r.steps + 4⟩

theorem incidences_correct (P : Input n) (hGP : GeneralPosition P) (F : Provider P) (q : Fin n) :
    (incidences P F).out.get q = ((actualPolygons P).filter fun s => q ∈ s).card :=
  EmptyDagSolve.incidencePolygons_correct P hGP _ (F.unambiguous _) q

theorem incidences_steps (P : Input n) (F : Provider P) :
    (incidences P F).steps ≤ 64 * n * n + 20 * n + 40 + n * (19000000000 * budget n) := by
  let memo := EmptyDenseSolve.memoSheared P
  let prep := F.prepare memo.out
  let fee := fun p => (prep p).steps + 32 * (prep p).out.dag.arcCount + 68 * (prep p).out.size + 12 * n + 44
  have hEach (p : Fin n) : fee p ≤ 19000000000 * budget n := by
    obtain ⟨hP, hN, hA⟩ := F.bounds memo.out p
    change (prep p).steps ≤ 14000000210 * budget n at hP
    change (prep p).out.size ≤ 1122010 * budget n at hN
    change (prep p).out.dag.arcCount ≤ 150000000 * budget n at hA
    have hB := budget_ge n
    change (prep p).steps + 32 * (prep p).out.dag.arcCount + 68 * (prep p).out.size + 12 * n + 44 ≤ _
    omega
  have h := sumRowCharges fee _ hEach (List.finRange n)
  rw [List.length_finRange] at h
  have hCost := incidenceAnchors_steps prep (List.finRange n)
  change (incidenceAnchors prep (List.finRange n)).steps ≤ ((List.finRange n).map fee).sum + 4 * n + 4 at hCost
  change 64 * n * n + 16 * n + 32 + (incidenceAnchors prep (List.finRange n)).steps + 4 ≤ _
  omega

private theorem polygonCount_le_pow (P : Input n) : (actualPolygons P).card ≤ 2 ^ n := by
  classical
  unfold actualPolygons
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin])

theorem count_le_pow (P : Input n) (hGP : GeneralPosition P) (F : Provider P) : (count P F).out ≤ 2 ^ n :=
  (count_correct P hGP F).le.trans (polygonCount_le_pow P)

theorem histogram_le_pow (P : Input n) (hGP : GeneralPosition P) (F : Provider P) (cap : Nat) (k : Fin (cap + 1)) :
    (histogram P F cap).out[k.val]'k.isLt ≤ 2 ^ n := by
  rw [histogram_correct P hGP F cap k]
  exact (Finset.card_filter_le _ _).trans (polygonCount_le_pow P)

theorem incidences_le_pow (P : Input n) (hGP : GeneralPosition P) (F : Provider P) (q : Fin n) :
    (incidences P F).out.get q ≤ 2 ^ n := by
  rw [incidences_correct P hGP F q]
  exact (Finset.card_filter_le _ _).trans (polygonCount_le_pow P)

end ConvexLean.EmptySparseApplicationsCore
