import ConvexLean.EmptyTriangleDualInitial

/-! The executable integer Bae path, from initial slope sorting through the
    topological arrangement sweep to total and size-specific counts. -/
namespace ConvexLean.EmptyTriangleDualRanks

open Cost (Counted)
open EmptyTriangleDualSweep (Lines sweepRows)

variable {n : Nat} {P : Input n}

def arrangeLines (d : IntegerData P) : Counted (Vector (List (Fin n)) n) :=
  let sorted := Cost.sort (fun a b => decide (d.x a ≤ d.x b)) 8 (List.finRange n)
  let result := sweepRows (⟨d.x,d.turn⟩ : Lines n) sorted.out
  ⟨result.out,sorted.steps+result.steps+8*n+4⟩

theorem arrangeLines_correct (d : IntegerData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    ∃ D : DualRows P, ∀ a, D.row a = (arrangeLines d).out.get a := by
  let less (a b : Fin n) := decide (d.x a ≤ d.x b)
  let sorted := Cost.sort less 8 (List.finRange n)
  have hPerm := Cost.sort_perm less 8 (List.finRange n)
  have hLE := Cost.sort_pairwise less 8 (List.finRange n)
    (by intro a b c hab hbc; exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (by intro a b; simp only [less,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
  have hNd : sorted.out.Nodup := hPerm.nodup_iff.mpr (List.nodup_finRange n)
  have hX (i : Fin n) : (d.x i : ℝ) = (P.pt i).1 := congrArg Prod.fst (d.represents i)
  have hSorted : sorted.out.Pairwise (fun a b => (P.pt a).1 < (P.pt b).1) := by
    apply (List.pairwise_and_iff.mpr ⟨hLE,hNd⟩).imp
    intro a b h
    have hLe : (P.pt a).1 ≤ (P.pt b).1 := by
      rw [← hX,← hX]
      exact_mod_cast (of_decide_eq_true h.1)
    exact lt_of_le_of_ne hLe (fun he => h.2 (hx he))
  have hAll (a : Fin n) : a ∈ sorted.out := hPerm.mem_iff.mpr (List.mem_finRange a)
  exact EmptyTriangleDualBayGeometry.sweepRows_correct ⟨d.x,d.turn⟩ sorted.out hSorted hAll hx hGP d.right_correct d.turn_correct

def countTotal (d : IntegerData P) : Counted Nat :=
  let data := arrangeLines d
  let result := countFromDualRows d.comparisons data.out.get
  ⟨result.out,data.steps+result.steps+4⟩

def countSizes (d : IntegerData P) (cap : Nat) : Counted (List Nat) :=
  let data := arrangeLines d
  let result := countSizesFromDualRows d.comparisons data.out.get cap
  ⟨result.out,data.steps+result.steps+4⟩

theorem countTotal_correct (d : IntegerData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (countTotal d).out = (EmptyDagSolve.actualPolygons P).card := by
  obtain ⟨D,h⟩ := arrangeLines_correct d hGP hx
  change (countFromDualRows d.comparisons (arrangeLines d).out.get).out = _
  rw [← funext h]
  exact countFromDualRows_correct d.comparisons D hGP hx

theorem countSizes_correct (d : IntegerData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap k : Nat) (hk : k ≤ cap) :
    (countSizes d cap).out[cap-k]?.getD 0 = ((EmptyDagSolve.actualPolygons P).filter fun s => s.card = k+3).card := by
  obtain ⟨D,h⟩ := arrangeLines_correct d hGP hx
  change (countSizesFromDualRows d.comparisons (arrangeLines d).out.get cap).out[cap-k]?.getD 0 = _
  rw [← funext h]
  exact countSizesFromDualRows_correct d.comparisons D hGP hx cap k hk

theorem countTotal_rate_after_sweep (d : IntegerData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (countTotal d).steps ≤ (arrangeLines d).steps+636*(EmptyTriangleSparseLayer.emptyTriangles P).card+548 := by
  obtain ⟨D,h⟩ := arrangeLines_correct d hGP hx
  have hCost := countFromDualRows_rate d.comparisons D hGP hx
  rw [funext h] at hCost
  change (arrangeLines d).steps+(countFromDualRows d.comparisons (arrangeLines d).out.get).steps+4 ≤ _
  omega

theorem countSizes_rate_after_sweep (d : IntegerData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap : Nat) :
    (countSizes d cap).steps ≤ (arrangeLines d).steps+(cap+1)*(636*(EmptyTriangleSparseLayer.emptyTriangles P).card+568)+4 := by
  obtain ⟨D,h⟩ := arrangeLines_correct d hGP hx
  have hCost := countSizesFromDualRows_rate d.comparisons D hGP hx cap
  rw [funext h] at hCost
  exact Nat.add_le_add_right (Nat.add_le_add_left hCost _) 4

end ConvexLean.EmptyTriangleDualRanks
