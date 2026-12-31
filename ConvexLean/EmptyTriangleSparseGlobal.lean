import ConvexLean.EmptyTriangleSparseAnchor
import ConvexLean.EmptyPolygonCount

/-! Partition the empty convex subsets by their unique leftmost anchor and
    combine the measured sparse counts across the original input indices. -/
namespace ConvexLean.EmptyTriangleSparseLayer

open Cost (Counted)
open Projection (GeneralPosition)
open EmptyDagSolve (actualPolygons)
open EmptyTriangleQueueGeometry (anchoredEmptyPairs report_anchor_exact report_anchor_rate report_terrain_exact)
open scoped BigOperators

variable {n : Nat}

private theorem anchoredAll_spec (P : Input n) (p : Fin n) (s : Finset (Fin n)) :
    s ∈ anchoredAllPolygons P p ↔ s ∈ actualPolygons P ∧ p ∈ s ∧
      ∀ q ∈ s, (P.pt p).1 ≤ (P.pt q).1 := by
  classical
  simp [anchoredAllPolygons,and_assoc]

private theorem anchoredSizes_spec (P : Input n) (p : Fin n) (k : Nat) (s : Finset (Fin n)) :
    s ∈ anchoredPolygons P p (k+3) ↔ s ∈ anchoredAllPolygons P p ∧ s.card = k+3 := by
  classical
  simp only [anchoredPolygons,anchoredAllPolygons,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨hlen,hEmpty,hp,hMin⟩
    exact ⟨⟨by omega,hEmpty,hp,hMin⟩,hlen⟩
  · rintro ⟨⟨_,hEmpty,hp,hMin⟩,hlen⟩
    exact ⟨hlen,hEmpty,hp,hMin⟩

private theorem anchoredAll_disjoint (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    {p q : Fin n} (hne : p ≠ q) : Disjoint (anchoredAllPolygons P p) (anchoredAllPolygons P q) := by
  apply Finset.disjoint_left.mpr
  intro s hp hq
  obtain ⟨_,hpS,hpMin⟩ := (anchoredAll_spec P p s).mp hp
  obtain ⟨_,hqS,hqMin⟩ := (anchoredAll_spec P q s).mp hq
  exact hne (hx ((hpMin q hqS).antisymm (hqMin p hpS)))

private theorem exists_anchor (P : Input n) {s : Finset (Fin n)} (h : s ∈ actualPolygons P) :
    ∃ p, s ∈ anchoredAllPolygons P p := by
  have hLen := (EmptyDagSolve.mem_actualPolygons P s).mp h |>.1
  have hNe : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,hMin⟩ := s.exists_min_image (fun i => (P.pt i).1) hNe
  exact ⟨p,(anchoredAll_spec P p s).mpr ⟨h,hp,hMin⟩⟩

theorem anchoredAll_sum (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    (∑ p : Fin n, (anchoredAllPolygons P p).card) = (actualPolygons P).card := by
  classical
  have hSets : (Finset.univ : Finset (Fin n)).biUnion (anchoredAllPolygons P) = actualPolygons P := by
    ext s
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨p,h⟩ => ((anchoredAll_spec P p s).mp h).1, exists_anchor P⟩
  rw [← hSets,Finset.card_biUnion]
  exact fun p _ q _ hne => anchoredAll_disjoint P hx hne

theorem anchoredSizes_sum (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) (k : Nat) :
    (∑ p : Fin n, (anchoredPolygons P p (k+3)).card) =
      ((actualPolygons P).filter fun s => s.card = k+3).card := by
  classical
  have hSets : (Finset.univ : Finset (Fin n)).biUnion (fun p => anchoredPolygons P p (k+3)) =
      (actualPolygons P).filter fun s => s.card = k+3 := by
    ext s
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨hp,hLen⟩ := (anchoredSizes_spec P p k s).mp hp
      exact ⟨((anchoredAll_spec P p s).mp hp).1,hLen⟩
    · rintro ⟨h,hLen⟩
      obtain ⟨p,hp⟩ := exists_anchor P h
      exact ⟨p,(anchoredSizes_spec P p k s).mpr ⟨hp,hLen⟩⟩
  rw [← hSets,Finset.card_biUnion]
  intro p _ q _ hne
  apply Finset.disjoint_left.mpr
  intro s hp hq
  exact Finset.disjoint_left.mp (anchoredAll_disjoint P hx hne)
    ((anchoredSizes_spec P p k s).mp hp).1 ((anchoredSizes_spec P q k s).mp hq).1

private def sumTotals {P : Input n} (anchors : (p : Fin n) → AnchorInput P p) : List (Fin n) → Counted Nat
  | [] => ⟨0,4⟩
  | p::ps =>
    let here := (anchors p).runTotal
    let rest := sumTotals anchors ps
    ⟨here.out+rest.out,here.steps+rest.steps+8⟩

private theorem sumTotals_ref {P : Input n} (anchors : (p : Fin n) → AnchorInput P p) (ps : List (Fin n)) :
    (sumTotals anchors ps).out = (ps.map fun p => (anchors p).runTotal.out).sum ∧
      (sumTotals anchors ps).steps = (ps.map fun p => (anchors p).runTotal.steps+8).sum+4 := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    refine ⟨by simp [sumTotals,ih.1],?_⟩
    simp only [sumTotals,List.map_cons,List.sum_cons,ih.2]
    omega

/-- The already prepared angular rows are each visited once. -/
def runAllTotals {P : Input n} (anchors : (p : Fin n) → AnchorInput P p) : Counted Nat :=
  let result := sumTotals anchors (List.finRange n)
  ⟨result.out,result.steps+8*n+4⟩

theorem runAllTotals_correct {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hGP : GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    (runAllTotals anchors).out = (actualPolygons P).card := by
  change (sumTotals anchors (List.finRange n)).out = _
  rw [(sumTotals_ref anchors (List.finRange n)).1]
  simp_rw [fun p => (anchors p).runTotal_correct hGP hx]
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll,anchoredAll_sum P hx]

theorem runAllTotals_rate {P : Input n} (anchors : (p : Fin n) → AnchorInput P p) (hGP : GeneralPosition P) :
    (runAllTotals anchors).steps ≤
      200*(∑ p : Fin n, (anchoredEmptyPairs P p (anchors p).vertex).card)+
        120*(∑ p : Fin n, (anchors p).size)+60*n+8 := by
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  have hRun := (sumTotals_ref anchors (List.finRange n)).2
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll] at hRun
  change (sumTotals anchors (List.finRange n)).steps+8*n+4 ≤ _
  rw [hRun]
  have hSum : (∑ p : Fin n, ((anchors p).runTotal.steps+8)) ≤
      ∑ p : Fin n, (200*(anchoredEmptyPairs P p (anchors p).vertex).card+120*(anchors p).size+52) := by
    apply Finset.sum_le_sum
    intro p _
    exact Nat.add_le_add_right ((anchors p).runTotal_rate hGP) 8
  have hR : (∑ p : Fin n, (200*(anchoredEmptyPairs P p (anchors p).vertex).card+120*(anchors p).size+52)) =
      200*(∑ p : Fin n, (anchoredEmptyPairs P p (anchors p).vertex).card)+
        120*(∑ p : Fin n, (anchors p).size)+52*n := by
    simp [Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_comm]
  rw [hR] at hSum
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hSum 4) (8*n)) 4) (by omega)

private def addCounts : List Nat → List Nat → Counted (List Nat)
  | [], ys => ⟨ys,4⟩
  | xs, [] => ⟨xs,4⟩
  | x::xs,y::ys =>
    let rest := addCounts xs ys
    ⟨(x+y)::rest.out,rest.steps+8⟩

private theorem addCounts_get (xs ys : List Nat) (k : Nat) :
    (addCounts xs ys).out[k]?.getD 0 = xs[k]?.getD 0+ys[k]?.getD 0 := by
  induction xs generalizing ys k with
  | nil => simp [addCounts]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCounts]
    | cons y ys => cases k <;> simp [addCounts,ih]

private theorem addCounts_rate (xs ys : List Nat) : (addCounts xs ys).steps ≤ 8*xs.length+4 := by
  induction xs generalizing ys with
  | nil => simp [addCounts]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCounts]
    | cons y ys => simpa [addCounts,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        Nat.add_le_add_right (ih ys) 8

private theorem sized_length {P : Input n} {p : Fin n} (A : AnchorInput P p) (cap : Nat) :
    (A.runSizes cap).out.totals.length = cap+1 := by
  change (sized (EmptyTriangleQueues.report A.turn).out A.turn cap).out.totals.length = cap+1
  induction cap with
  | zero => rfl
  | succ cap ih => simp only [sized,List.length_cons,ih]

private def sumSizes (values : Fin n → Counted (List Nat)) (cap : Nat) : List (Fin n) → Counted (List Nat)
  | [] => ⟨List.replicate (cap+1) 0,8*(cap+1)+4⟩
  | p::ps =>
    let here := values p
    let rest := sumSizes values cap ps
    let combined := addCounts here.out rest.out
    ⟨combined.out,here.steps+rest.steps+combined.steps+8⟩

private theorem sumSizes_get (values : Fin n → Counted (List Nat)) (cap k : Nat)
    (ps : List (Fin n)) :
    (sumSizes values cap ps).out[k]?.getD 0 = (ps.map fun p => (values p).out[k]?.getD 0).sum := by
  induction ps with
  | nil => by_cases h : k < cap+1 <;> simp [sumSizes,h]
  | cons p ps ih => simp [sumSizes,addCounts_get,ih]

private theorem sumSizes_rate (values : Fin n → Counted (List Nat)) (cap : Nat)
    (hLength : ∀ p, (values p).out.length ≤ cap+1)
    (ps : List (Fin n)) :
    (sumSizes values cap ps).steps ≤ (ps.map fun p => (values p).steps).sum+
      (8*(cap+1)+12)*ps.length+8*(cap+1)+4 := by
  induction ps with
  | nil => simp [sumSizes]
  | cons p ps ih =>
    let here := values p
    let later := sumSizes values cap ps
    have hMerge : (addCounts here.out later.out).steps ≤ 8*(cap+1)+4 :=
      (addCounts_rate here.out later.out).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hLength p)) _)
    change here.steps+later.steps+(addCounts here.out later.out).steps+8 ≤ _
    change later.steps ≤ _ at ih
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    change here.steps+later.steps+(addCounts here.out later.out).steps+8 ≤
      here.steps+(ps.map fun p => (values p).steps).sum+
        ((8*(cap+1)+12)*ps.length+(8*(cap+1)+12))+8*(cap+1)+4
    omega

def collectSizes (values : Fin n → Counted (List Nat)) (cap : Nat) : Counted (List Nat) :=
  let result := sumSizes values cap (List.finRange n)
  ⟨result.out,result.steps+8*n+4⟩

theorem collectSizes_get (values : Fin n → Counted (List Nat)) (cap k : Nat) :
    (collectSizes values cap).out[k]?.getD 0 = ∑ p : Fin n, (values p).out[k]?.getD 0 := by
  change (sumSizes values cap (List.finRange n)).out[k]?.getD 0 = _
  rw [sumSizes_get]
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll]

theorem collectSizes_rate (values : Fin n → Counted (List Nat)) (cap : Nat)
    (hLength : ∀ p, (values p).out.length ≤ cap+1) :
    (collectSizes values cap).steps ≤ (∑ p : Fin n, (values p).steps)+(8*(cap+1)+20)*n+8*(cap+1)+8 := by
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  have h := sumSizes_rate values cap hLength (List.finRange n)
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll,List.length_finRange] at h
  change (sumSizes values cap (List.finRange n)).steps+8*n+4 ≤ _
  simp only [Nat.add_mul] at h ⊢
  omega

theorem collectSizes_withSetup (before after : Fin n → Counted (List Nat)) (setup : Fin n → Nat) (cap : Nat)
    (hOut : ∀ p, (before p).out = (after p).out) (hSteps : ∀ p, (after p).steps = (before p).steps+setup p) :
    (collectSizes after cap).out = (collectSizes before cap).out ∧
      (collectSizes after cap).steps = (collectSizes before cap).steps+∑ p : Fin n, setup p := by
  have hRows (ps : List (Fin n)) :
      (sumSizes after cap ps).out = (sumSizes before cap ps).out ∧
        (sumSizes after cap ps).steps = (sumSizes before cap ps).steps+(ps.map setup).sum := by
    induction ps with
    | nil => simp [sumSizes]
    | cons p ps ih =>
      refine ⟨by simp [sumSizes,hOut,ih.1],?_⟩
      simp only [sumSizes,hOut,ih.1,ih.2,hSteps,List.map_cons,List.sum_cons]
      omega
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  obtain ⟨hO,hC⟩ := hRows (List.finRange n)
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll] at hC
  refine ⟨hO,?_⟩
  simp only [collectSizes,hC]
  let old := (sumSizes before cap (List.finRange n)).steps
  let extra := ∑ p : Fin n, setup p
  change old+extra+8*n+4 = old+8*n+4+extra
  omega

private def anchorSizes {P : Input n} (anchors : (p : Fin n) → AnchorInput P p) (cap : Nat) (p : Fin n) :
    Counted (List Nat) :=
  let here := (anchors p).runSizes cap
  ⟨here.out.totals,here.steps⟩

def runAllSizes {P : Input n} (anchors : (p : Fin n) → AnchorInput P p) (cap : Nat) : Counted (List Nat) :=
  collectSizes (anchorSizes anchors cap) cap

theorem runAllSizes_correct {P : Input n} (anchors : (p : Fin n) → AnchorInput P p) (hGP : GeneralPosition P)
    (hx : Function.Injective fun i => (P.pt i).1) (cap k : Nat) (hk : k ≤ cap) :
    (runAllSizes anchors cap).out[cap-k]?.getD 0 = ((actualPolygons P).filter fun s => s.card = k+3).card := by
  classical
  rw [runAllSizes,collectSizes_get]
  simp_rw [show ∀ p, (anchorSizes anchors cap p).out[cap-k]?.getD 0 = (anchoredPolygons P p (k+3)).card from
    fun p => (anchors p).runSizes_correct hGP hx cap k hk]
  exact anchoredSizes_sum P hx k

theorem runAllSizes_rate {P : Input n} (anchors : (p : Fin n) → AnchorInput P p) (cap : Nat) :
    (runAllSizes anchors cap).steps ≤ (∑ p : Fin n, ((anchors p).runSizes cap).steps)+
      (8*(cap+1)+20)*n+8*(cap+1)+8 := by
  exact collectSizes_rate (anchorSizes anchors cap) cap (fun p => (sized_length (anchors p) cap).le)

private theorem terrain_turn {P : Input n} {p : Fin n} (A : AnchorInput P p) (a b c : Fin A.size) :
    A.turn a b c = true ↔ 0 < orient (A.terrain.pt a) (A.terrain.pt b) (A.terrain.pt c) :=
  (A.turn_correct a b c).trans
    (Projection.orient_project_pos_iff (A.vertex a).property (A.vertex b).property (A.vertex c).property).symm

theorem anchor_triangles_eq {P : Input n} {p : Fin n} (A : AnchorInput P p)
    (hGP : GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    (anchoredPolygons P p 3).card = (anchoredEmptyPairs P p A.vertex).card := by
  let s := (EmptyTriangleQueues.report A.turn).out
  have hSizes := A.runSizes_correct hGP hx 0 0 (by decide)
  have hCount := reported_sized_total A.turn (terrain_ordered_tests A.terrain A.turn (terrain_turn A)) 0 0 (by decide)
  change (sized s A.turn 0).out.totals[0]?.getD 0 = _ at hCount
  have hRow (b : Fin A.size) : ((s.incoming.get b).map fun e => (tails s A.turn 0 e.1 b).length).sum =
      (s.incoming.get b).length := by
    simp [tails,List.sum_replicate]
  change _ = ((List.finRange A.size).map fun b => ((s.incoming.get b).map fun e => (tails s A.turn 0 e.1 b).length).sum).sum at hCount
  simp_rw [hRow] at hCount
  have hAll : (List.finRange A.size).toFinset = (Finset.univ : Finset (Fin A.size)) := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange _),hAll,
    (show (∑ b : Fin A.size, (s.incoming.get b).length) = s.edges.length from (EmptyTriangleQueues.report_incidence_volume A.turn).1)] at hCount
  exact hSizes.symm.trans (hCount.trans (report_anchor_rate P p hGP A.vertex A.ranked A.turn A.turn_correct).1)

noncomputable def emptyTriangles (P : Input n) : Finset (Finset (Fin n)) :=
  (actualPolygons P).filter fun s => s.card = 3

theorem all_anchor_triangles_eq {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hGP : GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    (∑ p : Fin n, (anchoredEmptyPairs P p (anchors p).vertex).card) = (emptyTriangles P).card := by
  simp_rw [fun p => (anchor_triangles_eq (anchors p) hGP hx).symm]
  exact anchoredSizes_sum P hx 0

/-- Every consecutive pair of angular rays at the anchor gives one distinct
    empty triangle. This charges both initialization and row visits. -/
theorem anchor_size_le_triangles {P : Input n} {p : Fin n} (A : AnchorInput P p)
    (hGP : GeneralPosition P) : A.size ≤ (anchoredEmptyPairs P p A.vertex).card+1 := by
  classical
  let pairs := anchoredEmptyPairs P p A.vertex
  let nextPair (i : Fin (A.size-1)) : Fin A.size × Fin A.size :=
    (⟨i.val,by have h := i.isLt; omega⟩, ⟨i.val+1,by have h := i.isLt; omega⟩)
  have hMem (i : Fin (A.size-1)) : nextPair i ∈ pairs := by
    let a := (nextPair i).1
    let b := (nextPair i).2
    have hAdj : a.val+1 = b.val := rfl
    have hAB : a < b := by change a.val < b.val; omega
    have hVisible : A.terrain.Visible a b := by
      refine ⟨hAB, ?_⟩
      intro w haw hwb
      change a.val < w.val at haw
      change w.val < b.val at hwb
      omega
    have hReport := (report_terrain_exact A.terrain A.turn (terrain_turn A) a b).mpr hVisible
    have hEmpty := (report_anchor_exact P p hGP A.vertex A.ranked A.turn A.turn_correct a b).mp hReport
    simpa only [pairs,anchoredEmptyPairs,Finset.mem_filter,Finset.mem_univ,true_and] using hEmpty
  let mapped (i : Fin (A.size-1)) : ↥pairs := ⟨nextPair i,hMem i⟩
  have hInject : Function.Injective mapped := by
    intro a b he
    exact Fin.ext (congrArg (fun e : ↥pairs => e.val.1.val) he)
  have hBound : A.size-1 ≤ pairs.card := by simpa [pairs] using Fintype.card_le_of_injective mapped hInject
  change A.size ≤ pairs.card+1
  omega

theorem all_anchor_size_le_triangles {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hGP : GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    (∑ p : Fin n, (anchors p).size) ≤ (emptyTriangles P).card+n := by
  have hSum : (∑ p : Fin n, (anchors p).size) ≤
      ∑ p : Fin n, ((anchoredEmptyPairs P p (anchors p).vertex).card+1) :=
    Finset.sum_le_sum fun p _ => anchor_size_le_triangles (anchors p) hGP
  simp [Finset.sum_add_distrib,all_anchor_triangles_eq anchors hGP hx] at hSum
  exact hSum

theorem runAllTotals_outputSensitive {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hGP : GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    (runAllTotals anchors).steps ≤ 320*(emptyTriangles P).card+180*n+8 := by
  have hWork := runAllTotals_rate anchors hGP
  rw [all_anchor_triangles_eq anchors hGP hx] at hWork
  have hSum := all_anchor_size_le_triangles anchors hGP hx
  omega

@[instance_reducible] private noncomputable def horizontalOrder (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    LinearOrder (Fin n) := LinearOrder.lift' (fun i => (P.pt i).1) hx

private noncomputable def horizontalIso (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    @OrderIso (Fin n) (Fin n) inferInstance (horizontalOrder P hx).toLE := by
  letI : LinearOrder (Fin n) := horizontalOrder P hx
  exact Fintype.orderIsoFinOfCardEq (Fin n) (Fintype.card_fin n)

private theorem horizontalIso_lt {P : Input n} {hx : Function.Injective fun i => (P.pt i).1}
    {a b : Fin n} : ((P.pt (horizontalIso P hx a)).1 < (P.pt (horizontalIso P hx b)).1) ↔ a < b :=
  @OrderIso.lt_iff_lt _ _ inferInstance (horizontalOrder P hx).toPreorder (horizontalIso P hx) a b

private def largerIndices (i : Fin n) : Fin (n-(i.val+1)) ≃ {j : Fin n // i < j} where
  toFun j := ⟨⟨i.val+1+j.val,by have hi := j.isLt; omega⟩,by change i.val < i.val+1+j.val; omega⟩
  invFun j := ⟨j.val.val-(i.val+1),by have h1 := j.val.isLt; have h2 : i.val < j.val.val := j.property; omega⟩
  left_inv j := Fin.ext (by simp)
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    change i.val+1+(j.val.val-(i.val+1)) = j.val.val
    have h2 : i.val < j.val.val := j.property
    omega

private noncomputable def rightOfRank (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) (i : Fin n) :
    {j : Fin n // i < j} ≃ Projection.RightVertex P (horizontalIso P hx i) where
  toFun j := ⟨horizontalIso P hx j.val, horizontalIso_lt.mpr j.property⟩
  invFun j := ⟨(horizontalIso P hx).toEquiv.symm j.val,
    (horizontalIso_lt (P := P) (hx := hx)).mp (by
      change (P.pt (horizontalIso P hx i)).1 < (P.pt ((horizontalIso P hx).toEquiv ((horizontalIso P hx).toEquiv.symm j.val))).1
      rw [Equiv.apply_symm_apply]
      exact j.property)⟩
  left_inv j := Subtype.ext ((horizontalIso P hx).toEquiv.symm_apply_apply j.val)
  right_inv j := Subtype.ext ((horizontalIso P hx).toEquiv.apply_symm_apply j.val)

private theorem size_at_horizontalRank {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hx : Function.Injective fun i => (P.pt i).1) (i : Fin n) :
    (anchors (horizontalIso P hx i)).size = n-(i.val+1) := by
  let A := anchors (horizontalIso P hx i)
  let e := A.vertex.trans ((largerIndices i).trans (rightOfRank P hx i)).symm
  simpa only [Fintype.card_fin] using Fintype.card_congr e

theorem all_anchor_size_exact {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hx : Function.Injective fun i => (P.pt i).1) :
    2*(∑ p : Fin n, (anchors p).size) = n*(n-1) := by
  have hSum : (∑ i : Fin n, (n-(i.val+1))) = ∑ p : Fin n, (anchors p).size :=
    Fintype.sum_equiv (horizontalIso P hx).toEquiv _ _ (fun i => (size_at_horizontalRank anchors hx i).symm)
  have hRev : (∑ i : Fin n, (n-(i.val+1))) = ∑ i : Fin n, i.val := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    change n-(i.val+1) = n-(i.val+1)
    rfl
  have hPoint (i : Fin n) : (n-(i.val+1))+i.val = n-1 := by have h := i.isLt; omega
  have hSym : (∑ i : Fin n, (n-(i.val+1)))+(∑ i : Fin n, i.val) = n*(n-1) := by
    rw [← Finset.sum_add_distrib]
    simp [hPoint]
  rw [← hRev,hSum] at hSym
  omega

theorem all_anchor_triangles_cover_input {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hGP : GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) : n ≤ (emptyTriangles P).card+2 := by
  by_cases hn : 0 < n
  · let first : Fin n := ⟨0,hn⟩
    have hSize := size_at_horizontalRank anchors hx first
    let a := horizontalIso P hx first
    have hCap := anchor_size_le_triangles (anchors a) hGP
    have hOne := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun p => (anchoredEmptyPairs P p (anchors p).vertex).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [all_anchor_triangles_eq anchors hGP hx] at hOne
    change (anchors a).size = n-1 at hSize
    omega
  · omega

theorem quadratic_preprocessing_absorbed {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hGP : GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    n*n ≤ 5*(emptyTriangles P).card+6 := by
  have hSum := all_anchor_size_le_triangles anchors hGP hx
  have hExact := all_anchor_size_exact anchors hx
  have hLinear := all_anchor_triangles_cover_input anchors hGP hx
  have hSquare : n*(n-1)+n = n*n := by cases n <;> simp [Nat.mul_succ]
  omega

theorem runAllSizes_outputSensitive {P : Input n} (anchors : (p : Fin n) → AnchorInput P p)
    (hGP : GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) (cap : Nat) :
    (runAllSizes anchors cap).steps ≤ (cap+1)*(312*(emptyTriangles P).card+188*n+16) := by
  let fixed (p : Fin n) := 128*(anchoredEmptyPairs P p (anchors p).vertex).card+64*(anchors p).size+24
  let layer (p : Fin n) := 72*(anchoredEmptyPairs P p (anchors p).vertex).card+48*(anchors p).size+24
  have hPoint (p : Fin n) : ((anchors p).runSizes cap).steps ≤ (cap+1)*(fixed p+layer p) := by
    calc
      _ ≤ fixed p+(cap+1)*layer p := (anchors p).runSizes_rate hGP cap
      _ ≤ (cap+1)*fixed p+(cap+1)*layer p :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos cap)) _
      _ = _ := (Nat.mul_add (cap+1) (fixed p) (layer p)).symm
  have hSum : (∑ p : Fin n, ((anchors p).runSizes cap).steps) ≤
      (cap+1)*(∑ p : Fin n, (fixed p+layer p)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => hPoint p
  have hFormula : (∑ p : Fin n, (fixed p+layer p)) =
      200*(∑ p : Fin n, (anchoredEmptyPairs P p (anchors p).vertex).card)+
        112*(∑ p : Fin n, (anchors p).size)+48*n := by
    have hOne (p : Fin n) : fixed p+layer p =
        200*(anchoredEmptyPairs P p (anchors p).vertex).card+112*(anchors p).size+48 := by
      simp only [fixed,layer]
      omega
    simp_rw [hOne]
    simp [Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_comm]
  rw [hFormula,all_anchor_triangles_eq anchors hGP hx] at hSum
  have hSize := all_anchor_size_le_triangles anchors hGP hx
  have hBudget : (∑ p : Fin n, ((anchors p).runSizes cap).steps) ≤
      (cap+1)*(312*(emptyTriangles P).card+160*n) := by
    exact hSum.trans (Nat.mul_le_mul_left _ (by omega))
  have hExtra : (8*(cap+1)+20)*n+8*(cap+1)+8 ≤ (cap+1)*(28*n+16) := by
    have hc := Nat.le_mul_of_pos_left 20 (Nat.succ_pos cap)
    have hd := Nat.le_mul_of_pos_left 8 (Nat.succ_pos cap)
    calc
      _ ≤ (8*(cap+1)+(cap+1)*20)*n+8*(cap+1)+(cap+1)*8 :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left hc _)) _) hd
      _ = _ := by ring
  calc
    _ ≤ (∑ p : Fin n, ((anchors p).runSizes cap).steps)+(8*(cap+1)+20)*n+8*(cap+1)+8 := runAllSizes_rate anchors cap
    _ ≤ (cap+1)*(312*(emptyTriangles P).card+160*n)+(cap+1)*(28*n+16) := by
      rw [Nat.add_assoc,Nat.add_assoc]
      exact Nat.add_le_add hBudget (by simpa [Nat.add_assoc] using hExtra)
    _ = _ := by ring

end ConvexLean.EmptyTriangleSparseLayer
