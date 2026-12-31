import ConvexLean.EmptyTriangleMinimumHistogram
import ConvexLean.EmptyCoordinates
import ConvexLean.RankInput

namespace ConvexLean.EmptyTriangleMinimum

open Cost (Counted)
open EmptyTriangleDualRanks (ComparisonData arrangeClockwise_correct)
open EmptyTriangleSparseLayer (emptyTriangles)

noncomputable section

variable {n : Nat}

private def placeRanks (k : Nat) : List (Fin n) → Vector Nat n → Counted (Vector Nat n)
  | [], ranks => ⟨ranks,4⟩
  | a :: rest, ranks =>
    let tail := placeRanks (k+1) rest (ranks.set a k)
    ⟨tail.out,tail.steps+12⟩

private theorem placeRanks_steps (k : Nat) (vs : List (Fin n)) (ranks : Vector Nat n) :
    (placeRanks k vs ranks).steps = 12*vs.length+4 := by
  induction vs generalizing k ranks with
  | nil => rfl
  | cons a rest ih => simp [placeRanks,ih,Nat.mul_succ]

private theorem placeRanks_other (k : Nat) (vs : List (Fin n)) (ranks : Vector Nat n)
    (a : Fin n) (h : a ∉ vs) : (placeRanks k vs ranks).out.get a = ranks.get a := by
  induction vs generalizing k ranks with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.mem_cons,not_or] at h
    rw [placeRanks,ih _ _ h.2]
    have hIdx : b.val ≠ a.val := fun he => h.1 (Fin.ext he.symm)
    change (ranks.set b k)[a.val] = ranks[a.val]
    exact Vector.getElem_set_ne b.isLt a.isLt hIdx

private theorem placeRanks_read (k : Nat) (vs : List (Fin n)) (ranks : Vector Nat n)
    (hDup : vs.Nodup) (i : Fin vs.length) : (placeRanks k vs ranks).out.get vs[i.val] = k+i.val := by
  induction vs generalizing k ranks with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    obtain ⟨hAbsent,hTail⟩ := List.nodup_cons.mp hDup
    cases i with
    | mk i hLt =>
      cases i with
      | zero =>
        change (placeRanks (k+1) rest (ranks.set a k)).out.get a = k+0
        rw [placeRanks_other _ _ _ _ hAbsent]
        change (ranks.set a k)[a.val] = k+0
        simp
      | succ j =>
        have hj : j < rest.length := Nat.lt_of_succ_lt_succ hLt
        exact (ih (k+1) (ranks.set a k) hTail ⟨j,hj⟩).trans (by
          change k+1+j = k+(j+1)
          omega)

def realComparisons (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) : Counted (ComparisonData P) := by
  let sorted := RankInput.run P hx
  let vs := sorted.out.order.toList
  let ranks := placeRanks 0 vs (Vector.replicate n 0)
  have hRead (i : Fin n) : ranks.out.get (sorted.out.origin i) = i.val := by
    have hLen : vs.length = n := by simp [vs]
    have hi : i.val < vs.length := by rw [hLen]; exact i.isLt
    have hDrop : vs[i.val] = sorted.out.origin i := by simp [vs,RankInput.Ranked.origin]
    have hNo : vs.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b he
      have ha : a.val < n := a.isLt.trans_le hLen.le
      have hb : b.val < n := b.isLt.trans_le hLen.le
      have hab : sorted.out.origin ⟨a.val,ha⟩ = sorted.out.origin ⟨b.val,hb⟩ := by
        simpa [vs,RankInput.Ranked.origin] using he
      apply Fin.ext
      exact congrArg (fun t : Fin n => t.val) (sorted.out.origin_injective hab)
    simpa [ranks,hDrop] using placeRanks_read 0 vs (Vector.replicate n 0) hNo ⟨i.val,hi⟩
  refine ⟨⟨fun a => ranks.out.get a,fun a b c => decide (0 < orient (P.pt a) (P.pt b) (P.pt c)),?_,?_⟩,
    sorted.steps+ranks.steps+8*n+12⟩
  · intro a b
    obtain ⟨i,rfl⟩ := sorted.out.equiv.surjective a
    obtain ⟨j,rfl⟩ := sorted.out.equiv.surjective b
    change (ranks.out.get (sorted.out.origin i) : Int) < (ranks.out.get (sorted.out.origin j) : Int) ↔ _
    rw [hRead i,hRead j,Int.ofNat_lt]
    exact sorted.out.strict.lt_iff_lt.symm
  · intro a b c
    simp

theorem realComparisons_steps (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    (realComparisons P hx).steps ≤ 260*(n+1)^2 := by
  have hSort := RankInput.run_steps P hx
  have hLog : n.log2 ≤ n := Nat.log2_le_self n
  have hStronger : (n.log2+2)*max 1 n ≤ 2*(n+1)^2 := by
    cases n with
    | zero => decide
    | succ k =>
      rw [max_eq_right (by omega : 1 ≤ k+1)]
      have h := Nat.mul_le_mul_right (k+1) (show (k+1).log2+2 ≤ k+3 by omega)
      nlinarith [Nat.zero_le (k*k)]
  have hProduct := Nat.mul_le_mul_left 112 hStronger
  change (RankInput.run P hx).steps + (placeRanks 0 (RankInput.run P hx).out.order.toList (Vector.replicate n 0)).steps+8*n+12 ≤ _
  rw [placeRanks_steps]
  simp only [Vector.length_toList]
  nlinarith [Nat.zero_le (n*n)]

def countReal (P : Input n) (hGP : Projection.GeneralPosition P) : Counted Nat :=
  let shear := CoordinateCost.run P
  let hx := (CoordinateCost.run_out P).symm ▸ sheared_x_injective P
  let h := (CoordinateCost.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let data := realComparisons shear.out hx
  let counted := countMinimum data.out h
  ⟨counted.out,shear.steps+data.steps+counted.steps+4⟩

def histogramReal (P : Input n) (hGP : Projection.GeneralPosition P) (cap : Nat) : Counted (List Nat) :=
  let shear := CoordinateCost.run P
  let hx := (CoordinateCost.run_out P).symm ▸ sheared_x_injective P
  let h := (CoordinateCost.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let data := realComparisons shear.out hx
  let counted := histogramMinimum data.out h cap
  ⟨counted.out,shear.steps+data.steps+counted.steps+4⟩

theorem countReal_correct (P : Input n) (hGP : Projection.GeneralPosition P) :
    (countReal P hGP).out = (EmptyDagSolve.actualPolygons P).card := by
  rw [countReal]
  rw [countMinimum_correct _ _ ((CoordinateCost.run_out P).symm ▸ sheared_x_injective P)]
  rw [CoordinateCost.run_out,EmptyDagSolve.actualPolygons_sheared]

theorem histogramReal_correct (P : Input n) (hGP : Projection.GeneralPosition P) (cap k : Nat) (hk : k ≤ cap) :
    (histogramReal P hGP cap).out[cap-k]?.getD 0 =
      ((EmptyDagSolve.actualPolygons P).filter fun s => s.card = k+3).card := by
  rw [histogramReal]
  rw [histogramMinimum_correct _ _ ((CoordinateCost.run_out P).symm ▸ sheared_x_injective P) cap k hk]
  rw [CoordinateCost.run_out,EmptyDagSolve.actualPolygons_sheared]

private theorem preparedTriangles (P : Input n) : emptyTriangles (CoordinateCost.run P).out = emptyTriangles P := by
  unfold emptyTriangles
  rw [CoordinateCost.run_out,EmptyDagSolve.actualPolygons_sheared]

private theorem realSetup_absorbed (P : Input n) (hGP : Projection.GeneralPosition P) :
    let hx := (CoordinateCost.run_out P).symm ▸ sheared_x_injective P
    (CoordinateCost.run P).steps+(realComparisons (CoordinateCost.run P).out hx).steps+4 ≤
      5600*min ((emptyTriangles P).card+1) (threshold n) := by
  intro hx
  let data := (realComparisons (CoordinateCost.run P).out hx).out
  have h := (CoordinateCost.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  obtain ⟨D,_⟩ := arrangeClockwise_correct data h hx
  have hSquareT := square_le_triangles data D h hx
  rw [preparedTriangles] at hSquareT
  have hSquareMin : (n+1)^2 ≤ 14*min ((emptyTriangles P).card+1) (threshold n) := by
    rcases le_total ((emptyTriangles P).card+1) (threshold n) with hOrder | hOrder
    · rw [Nat.min_eq_left hOrder]
      omega
    · rw [Nat.min_eq_right hOrder]
      have hh := square_le_threshold n
      omega
  have hPrep := CoordinateCost.run_steps P
  have hRank := realComparisons_steps (CoordinateCost.run P).out hx
  have hTop := Nat.mul_le_mul_left 400 hSquareMin
  have hOne := Nat.one_le_pow 2 (n+1) (Nat.succ_pos n)
  omega

theorem countReal_rate (P : Input n) (hGP : Projection.GeneralPosition P) :
    (countReal P hGP).steps ≤ 32100005600*min ((emptyTriangles P).card+1) (threshold n) := by
  let shear := CoordinateCost.run P
  let hx := (CoordinateCost.run_out P).symm ▸ sheared_x_injective P
  let h := (CoordinateCost.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let data := realComparisons shear.out hx
  have hCount := countMinimum_rate data.out h hx
  change (countMinimum data.out h).steps ≤ 32100000000*min ((emptyTriangles shear.out).card+1) (threshold n) at hCount
  rw [preparedTriangles] at hCount
  have hSetup := realSetup_absorbed P hGP
  change shear.steps+data.steps+4 ≤ _ at hSetup
  change shear.steps+data.steps+(countMinimum data.out h).steps+4 ≤ _
  omega

theorem histogramReal_rate (P : Input n) (hGP : Projection.GeneralPosition P) (cap : Nat) :
    (histogramReal P hGP cap).steps ≤ 95000005600*((cap+1)*min ((emptyTriangles P).card+1) (threshold n)) := by
  let shear := CoordinateCost.run P
  let hx := (CoordinateCost.run_out P).symm ▸ sheared_x_injective P
  let h := (CoordinateCost.run_out P).symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let data := realComparisons shear.out hx
  have hCount := histogramMinimum_rate data.out h hx cap
  change (histogramMinimum data.out h cap).steps ≤ 95000000000*((cap+1)*min ((emptyTriangles shear.out).card+1) (threshold n)) at hCount
  rw [preparedTriangles] at hCount
  have hSetup := realSetup_absorbed P hGP
  change shear.steps+data.steps+4 ≤ _ at hSetup
  let smaller := min ((emptyTriangles P).card+1) (threshold n)
  have hScale : smaller ≤ (cap+1)*smaller := Nat.le_mul_of_pos_left smaller (Nat.succ_pos cap)
  have hBound := Nat.mul_le_mul_left 5600 hScale
  change 5600*min ((emptyTriangles P).card+1) (threshold n) ≤ 5600*((cap+1)*min ((emptyTriangles P).card+1) (threshold n)) at hBound
  change shear.steps+data.steps+(histogramMinimum data.out h cap).steps+4 ≤ _
  omega

end
end ConvexLean.EmptyTriangleMinimum
