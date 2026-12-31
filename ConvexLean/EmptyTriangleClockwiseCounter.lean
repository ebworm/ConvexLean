import ConvexLean.EmptyTriangleClockwiseRunRate

namespace ConvexLean.EmptyTriangleDualRanks

open Cost (Counted)
open EmptyTriangleDualSweep (Lines)
open EmptyTriangleClockwiseIndex (clockRows clockRows_refines clockRows_quadratic_rate)
open EmptyTriangleSparseLayer (emptyTriangles quadratic_preprocessing_absorbed)

variable {n : Nat} {P : Input n}

private def slopeOrder (d : ComparisonData P) : Counted (List (Fin n)) :=
  Cost.sort (fun a b => decide (d.x a ≤ d.x b)) 8 (List.finRange n)

private theorem slopeOrder_certified (d : ComparisonData P) (hx : Function.Injective fun i => (P.pt i).1) :
    (slopeOrder d).out.length = n ∧
    (∀ a, a ∈ (slopeOrder d).out) ∧
    (slopeOrder d).out.Pairwise (fun a b => (P.pt a).1 < (P.pt b).1) := by
  let less (a b : Fin n) := decide (d.x a ≤ d.x b)
  have hPerm := Cost.sort_perm less 8 (List.finRange n)
  have hLE := Cost.sort_pairwise less 8 (List.finRange n)
    (by intro a b c hab hbc; exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (by intro a b; simp only [less,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
  have hNd : (slopeOrder d).out.Nodup := hPerm.nodup_iff.mpr (List.nodup_finRange n)
  refine ⟨hPerm.length_eq.trans List.length_finRange,fun a => hPerm.mem_iff.mpr (List.mem_finRange a),?_⟩
  apply (List.pairwise_and_iff.mpr ⟨hLE,hNd⟩).imp
  intro a b h
  have hLe : (P.pt a).1 ≤ (P.pt b).1 := by
    exact le_of_not_gt (fun hLt => (not_lt_of_ge (of_decide_eq_true h.1)) ((d.right_correct b a).mpr hLt))
  exact lt_of_le_of_ne hLe (fun he => h.2 (hx he))

def arrangeClockwise (d : ComparisonData P) : Counted (Vector (List (Fin n)) n) :=
  let ordered := slopeOrder d
  let result := clockRows (⟨d.x,d.turn⟩ : Lines n) ordered.out
  ⟨result.out,ordered.steps+result.steps+8*n+4⟩

theorem arrangeClockwise_correct (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    ∃ D : DualRows P, ∀ a, D.row a = (arrangeClockwise d).out.get a := by
  obtain ⟨_,hAll,hSorted⟩ := slopeOrder_certified d hx
  change ∃ D : DualRows P, ∀ a, D.row a = (clockRows ⟨d.x,d.turn⟩ (slopeOrder d).out).out.get a
  rw [clockRows_refines ⟨d.x,d.turn⟩ (slopeOrder d).out hSorted hAll hx hGP d.right_correct d.turn_correct]
  exact EmptyTriangleDualBayGeometry.sweepRows_correct ⟨d.x,d.turn⟩ (slopeOrder d).out hSorted hAll hx hGP d.right_correct d.turn_correct

theorem arrangeClockwise_quadratic_rate (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (arrangeClockwise d).steps ≤ 1420*(n+1)^2 := by
  obtain ⟨_,hAll,hSorted⟩ := slopeOrder_certified d hx
  let less (a b : Fin n) := decide (d.x a ≤ d.x b)
  let L : Lines n := ⟨d.x,d.turn⟩
  have hClock := clockRows_quadratic_rate L (slopeOrder d).out hSorted hAll hx hGP d.right_correct d.turn_correct
  have hPower : (List.finRange n).length ≤ 2^n := by
    rw [List.length_finRange]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  have hSort := Cost.sort_steps_pow less 8 n (List.finRange n) hPower
  have hSortBound : (slopeOrder d).steps ≤ 104*(n+1)^2 := by
    exact hSort.trans (by
      simp only [List.length_finRange,show 8+96 = 104 by decide,Nat.pow_two]
      rw [← Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      exact Nat.max_le.mpr ⟨by omega,by omega⟩)
  change (slopeOrder d).steps+(clockRows L (slopeOrder d).out).steps+8*n+4 ≤ _
  calc
    _ ≤ 104*(n+1)^2+1300*(n+1)^2+8*n+4 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hSortBound hClock) _) _
    _ ≤ _ := by nlinarith [Nat.zero_le n,Nat.zero_le (n*n)]

def countTotalClockwise (d : ComparisonData P) : Counted Nat :=
  let rows := arrangeClockwise d
  let result := countFromDualRows d rows.out.get
  ⟨result.out,rows.steps+result.steps+4⟩

def countSizesClockwise (d : ComparisonData P) (cap : Nat) : Counted (List Nat) :=
  let rows := arrangeClockwise d
  let result := countSizesFromDualRows d rows.out.get cap
  ⟨result.out,rows.steps+result.steps+4⟩

theorem countTotalClockwise_correct (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (countTotalClockwise d).out = (EmptyDagSolve.actualPolygons P).card := by
  obtain ⟨D,h⟩ := arrangeClockwise_correct d hGP hx
  change (countFromDualRows d (arrangeClockwise d).out.get).out = _
  rw [← funext h]
  exact countFromDualRows_correct d D hGP hx

theorem countSizesClockwise_correct (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap k : Nat) (hk : k ≤ cap) :
    (countSizesClockwise d cap).out[cap-k]?.getD 0 =
      ((EmptyDagSolve.actualPolygons P).filter fun s => s.card = k+3).card := by
  obtain ⟨D,h⟩ := arrangeClockwise_correct d hGP hx
  change (countSizesFromDualRows d (arrangeClockwise d).out.get cap).out[cap-k]?.getD 0 = _
  rw [← funext h]
  exact countSizesFromDualRows_correct d D hGP hx cap k hk

theorem arrangeClockwise_triangle_rate (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (arrangeClockwise d).steps ≤ 14200*(emptyTriangles P).card+19880 := by
  obtain ⟨D,_⟩ := arrangeClockwise_correct d hGP hx
  have hN := quadratic_preprocessing_absorbed (anchorInput d D) hGP hx
  have hSquare (n : Nat) : (n+1)^2 ≤ 2*(n*n)+2 := by
    cases n with
    | zero => decide
    | succ k => nlinarith [Nat.zero_le (k*k)]
  calc
    _ ≤ 1420*(n+1)^2 := arrangeClockwise_quadratic_rate d hGP hx
    _ ≤ 1420*(10*(emptyTriangles P).card+14) := Nat.mul_le_mul_left _ ((hSquare n).trans (by omega))
    _ = _ := by ring

theorem countTotalClockwise_rate (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (countTotalClockwise d).steps ≤ 14836*(emptyTriangles P).card+20428 := by
  obtain ⟨D,h⟩ := arrangeClockwise_correct d hGP hx
  have hCost := countFromDualRows_rate d D hGP hx
  rw [funext h] at hCost
  have hArrange := arrangeClockwise_triangle_rate d hGP hx
  change (arrangeClockwise d).steps+(countFromDualRows d (arrangeClockwise d).out.get).steps+4 ≤ _
  omega

theorem countSizesClockwise_rate (d : ComparisonData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap : Nat) :
    (countSizesClockwise d cap).steps ≤ (cap+1)*(14836*(emptyTriangles P).card+20452) := by
  obtain ⟨D,h⟩ := arrangeClockwise_correct d hGP hx
  have hCost := countSizesFromDualRows_rate d D hGP hx cap
  rw [funext h] at hCost
  have hArrange := arrangeClockwise_triangle_rate d hGP hx
  change (arrangeClockwise d).steps+(countSizesFromDualRows d (arrangeClockwise d).out.get cap).steps+4 ≤ _
  calc
    _ ≤ (14200*(emptyTriangles P).card+19880)+(cap+1)*(636*(emptyTriangles P).card+568)+4 :=
      Nat.add_le_add_right (Nat.add_le_add hArrange hCost) 4
    _ = (cap+1)*(636*(emptyTriangles P).card+568)+(14200*(emptyTriangles P).card+19884) := by ring
    _ ≤ (cap+1)*(636*(emptyTriangles P).card+568)+(cap+1)*(14200*(emptyTriangles P).card+19884) :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
    _ = _ := by ring

end ConvexLean.EmptyTriangleDualRanks
