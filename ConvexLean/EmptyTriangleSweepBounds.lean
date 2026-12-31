import ConvexLean.EmptyTriangleSweepCounter

namespace ConvexLean.EmptyTriangleDualSweep

open RaySearch (Terrain)
open EmptyTriangleDualHorizon (initialUpper initialLower)

variable {n : Nat} {P : Input n}

theorem emit_rate (L : Lines n) (s : State n) (i : Nat) (a b : Fin n) (rest : List Nat) :
    (emit L s i a b rest).steps ≤ 48*n+120 := by
  have hUpper := bayStop_fuel_rate L true s.upper a (n+1) s.order[i+2]?
  have hLower := bayStop_fuel_rate L false s.lower b (n+1) (if i = 0 then none else s.order[i-1]?)
  change (bayStop L true s.upper a (n+1) s.order[i+2]?).steps+
    (bayStop L false s.lower b (n+1) (if i = 0 then none else s.order[i-1]?)).steps+64 ≤ _
  omega

theorem tick_rate (L : Lines n) (s : State n) : (tick L s).steps ≤ 48*n+120 := by
  cases hs : s.pending with
  | nil => simp [tick,hs]
  | cons i rest =>
    cases ha : s.order[i]? <;> cases hb : s.order[i+1]? <;> simp only [tick,hs,ha,hb]
    · omega
    · omega
    · omega
    · split
      · exact emit_rate L s i _ _ rest
      · change 24 ≤ 48*n+120
        omega

theorem run_fuel_rate (L : Lines n) (fuel : Nat) (s : State n) :
    (run L fuel s).steps ≤ (48*n+128)*fuel+4 := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ fuel ih =>
    by_cases hp : s.pending = []
    · simp [run,hp]
    · have hNow := tick_rate L s
      have hLater := ih (tick L s).out
      rw [Nat.mul_succ]
      simp only [run,List.isEmpty_iff,hp,ite_false]
      change (tick L s).steps+(run L fuel (tick L s).out).steps+8 ≤ _
      omega

theorem initialCut_rate (L : Lines n) (ordered : List (Fin n))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    (initialCut L ordered).steps ≤ 176*ordered.length+32*n+24 := by
  let order : LinearOrder (Fin n) := LinearOrder.lift' (fun i => (P.pt i).1) hx
  let terrain : @Terrain (Fin n) order := ⟨P.pt,fun {_ _} h => h⟩
  have hRank : ordered.Pairwise (fun a b => @LT.lt (Fin n) order.toLT a b) := hSorted
  have hUpper := (@EmptyTriangleDualHorizon.initialUpper_verified (Fin n) order terrain L.leftTurn hTurn ordered hRank).2
  have hLower := (@EmptyTriangleDualHorizon.initialLower_verified (Fin n) order terrain L.leftTurn hTurn ordered hRank).2
  change (initialUpper L.leftTurn ordered).steps+(initialLower L.leftTurn ordered).steps+72*ordered.length+32*n+16 ≤ _
  omega

open EmptyTriangleDualBayGeometry

theorem sweepRows_rate (L : Lines n) (ordered : List (Fin n))
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ ordered) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    (sweepRows L ordered).steps ≤
      (48*n+128)*(4*(n*n)+n+1)+16*(n*n)+176*ordered.length+48*n+36 := by
  let start := (initialCut L ordered).out
  let fuel := 4*(n*n)+n+1
  have hStart := initialCut_rate L ordered hx hSorted hTurn
  have hRun := run_fuel_rate L fuel start
  obtain ⟨F,hValid,_⟩ := run_valid _ L start (leftmost_valid L ordered hSorted hComplete hx hTurn)
    hGP hSlope hTurn fuel
  have hCount := hValid.crossingCount_le
  change (initialCut L ordered).steps+(run L fuel start).steps+16*(run L fuel start).out.crossed+16*n+8 ≤ _
  change _ ≤ (48*n+128)*fuel+16*(n*n)+176*ordered.length+48*n+36
  omega

end ConvexLean.EmptyTriangleDualSweep

namespace ConvexLean.EmptyTriangleDualRanks

open EmptyTriangleDualSweep (Lines sweepRows sweepRows_rate)

variable {n : Nat} {P : Input n}

theorem arrangeLines_cubic_rate (d : IntegerData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (arrangeLines d).steps ≤ 300*(n+1)^3 := by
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
  let L : Lines n := ⟨d.x,d.turn⟩
  have hSweep := sweepRows_rate L sorted.out hSorted hAll hx hGP d.right_correct d.turn_correct
  have hLength : sorted.out.length = n := hPerm.length_eq.trans List.length_finRange
  rw [hLength] at hSweep
  have hPower : (List.finRange n).length ≤ 2^n := by
    rw [List.length_finRange]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  have hSort := Cost.sort_steps_pow less 8 n (List.finRange n) hPower
  have hSortBound : sorted.steps ≤ 104*(n+1)^2 := by
    exact hSort.trans (by
      simp only [List.length_finRange,show 8+96 = 104 by decide,Nat.pow_two]
      rw [← Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      exact Nat.max_le.mpr ⟨by omega,by omega⟩)
  change sorted.steps+(sweepRows L sorted.out).steps+8*n+4 ≤ _
  calc
    _ ≤ 104*(n+1)^2+((48*n+128)*(4*(n*n)+n+1)+16*(n*n)+176*n+48*n+36)+8*n+4 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hSortBound hSweep) _) _
    _ ≤ 300*(n+1)^3 := by nlinarith [Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

theorem countTotal_cubic_preprocessing_rate (d : IntegerData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (countTotal d).steps ≤ 300*(n+1)^3+636*(EmptyTriangleSparseLayer.emptyTriangles P).card+548 := by
  exact (countTotal_rate_after_sweep d hGP hx).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (arrangeLines_cubic_rate d hGP hx) _) _)

theorem countSizes_cubic_preprocessing_rate (d : IntegerData P) (hGP : Projection.GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap : Nat) :
    (countSizes d cap).steps ≤
      300*(n+1)^3+(cap+1)*(636*(EmptyTriangleSparseLayer.emptyTriangles P).card+568)+4 := by
  exact (countSizes_rate_after_sweep d hGP hx cap).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (arrangeLines_cubic_rate d hGP hx) _) _)

end ConvexLean.EmptyTriangleDualRanks
