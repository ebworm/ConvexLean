import ConvexLean.EmptySparseApplications
import ConvexLean.EmptyPolygonPrunedSizes

/-! The short-count histogram of §9.1 using the measured sparse anchor DAGs. -/

noncomputable section

namespace ConvexLean.EmptySparseMeasured

open Cost (Counted)
open EmptyDagSolve
open EmptySparseApplicationsCore (budget)
open Projection (GeneralPosition)

variable {n : ℕ}

def prunedHistogram (P : Input n) (hGP : GeneralPosition P) (cap : ℕ) :
    Counted (Vector ℕ (cap+1)) :=
  let memo := EmptyDenseSolve.memoSheared P
  let r := countPolygonSizesPruned P (forOriginal P hGP memo.out) cap
  ⟨r.out,memo.steps+r.steps+4⟩

theorem prunedHistogram_correct (P : Input n) (hGP : GeneralPosition P) (cap : ℕ) (l : Fin (cap+1)) :
    (prunedHistogram P hGP cap).out[l.val]'l.isLt =
      ((actualPolygons P).filter fun s => s.card = l.val+1).card :=
  countPolygonSizesPruned_correct P hGP _ (forOriginal_unambiguous P hGP _) cap l

theorem prunedHistogram_words (P : Input n) (hGP : GeneralPosition P) (cap bits : ℕ) (hBits : n ≤ 2^bits)
    (l : Fin (cap+1)) :
    (prunedHistogram P hGP cap).out[l.val]'l.isLt < 2^((cap+2)+bits*(cap+1)+1) := by
  exact countPolygonSizesPruned_subtotal_words P hGP _ (forOriginal_unambiguous P hGP _)
    cap bits hBits [] (List.finRange n) rfl l

theorem prunedHistogram_log_words (P : Input n) (hGP : GeneralPosition P) (cap : ℕ) (l : Fin (cap+1)) :
    (prunedHistogram P hGP cap).out[l.val]'l.isLt < 2^((cap+1)*(n.log2+2)+2) := by
  have h := prunedHistogram_words P hGP cap (n.log2+1) (Nat.le_of_lt Nat.lt_log2_self) l
  have he : (cap+2)+(n.log2+1)*(cap+1)+1 = (cap+1)*(n.log2+2)+2 := by ring
  simpa only [he] using h

theorem prunedHistogram_steps (P : Input n) (hGP : GeneralPosition P) (cap : ℕ) :
    (prunedHistogram P hGP cap).steps ≤ 64*n*n+16*n+38+2*(cap+1)+
      n*((cap+1)*(21000000000*budget n)) := by
  let memo := EmptyDenseSolve.memoSheared P
  let prepare := forOriginal P hGP memo.out
  let fee := fun p => (prepare p).steps +
    2*((cap+1)*(20*(prepare p).out.size+12*(prepare p).out.dag.arcCount))+
    16*(prepare p).out.dag.arcCount+20*(prepare p).out.size+9*(cap+1)+26
  have hEach (p : Fin n) : fee p ≤ (cap+1)*(21000000000*budget n) := by
    obtain ⟨hP,hN,hA⟩ := forOriginal_bounds P hGP memo.out p
    change (prepare p).steps ≤ 14000000210*budget n at hP
    change (prepare p).out.size ≤ 1122010*budget n at hN
    change (prepare p).out.dag.arcCount ≤ 150000000*budget n at hA
    have hB : n+1 ≤ budget n := Nat.le_mul_of_pos_right _ (by omega)
    have hCell : 2*(20*(prepare p).out.size+12*(prepare p).out.dag.arcCount)+9 ≤
        3700000000*budget n := by omega
    have hPrepare : (prepare p).steps+16*(prepare p).out.dag.arcCount+20*(prepare p).out.size+26 ≤
        17300000000*budget n := by omega
    calc
      _ ≤ (cap+1)*(3700000000*budget n)+17300000000*budget n := by
        have hc := Nat.mul_le_mul_left (cap+1) hCell
        unfold fee
        rw [Nat.mul_add] at hc
        rw [← Nat.mul_assoc, Nat.mul_comm (cap+1) 2, Nat.mul_assoc] at hc
        omega
      _ ≤ (cap+1)*(3700000000*budget n)+(cap+1)*(17300000000*budget n) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
      _ = _ := by ring
  have hSum (ps : List (Fin n)) : (ps.map fee).sum ≤ ps.length*((cap+1)*(21000000000*budget n)) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (hEach p) ih).trans_eq (Nat.add_comm ..)
  have hh := hSum (List.finRange n)
  rw [List.length_finRange] at hh
  have hCost := countSizesFromPruned_steps prepare cap (List.finRange n)
  change (countSizesFromPruned prepare cap (List.finRange n)).steps =
    ((List.finRange n).map fee).sum+2*(cap+1)+2 at hCost
  change 64*n*n+16*n+32+(countSizesFromPruned prepare cap (List.finRange n)).steps+4 ≤ _
  rw [hCost]
  omega

end ConvexLean.EmptySparseMeasured
