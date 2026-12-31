import ConvexLean.EmptyTriangleSparseGlobal

/-! Linear extraction of the angular rows from an ordered dual arrangement.
    Rows contain original point indices and use integer comparisons. -/
namespace ConvexLean.EmptyTriangleDualRanks

open Cost (Counted)
open EmptyTriangleSparseLayer (AnchorInput Turn)
open Projection (RightVertex terrainPoint)
open scoped BigOperators

variable {n : Nat}

structure IntegerData (P : Input n) where
  x : Fin n → Int
  y : Fin n → Int
  represents : ∀ p, ((x p : ℝ),(y p : ℝ)) = P.pt p

def IntegerData.turn {P : Input n} (d : IntegerData P) : Turn n :=
  fun a b c => decide (0 < (d.x b-d.x a)*(d.y c-d.y a)-(d.y b-d.y a)*(d.x c-d.x a))

theorem IntegerData.turn_correct {P : Input n} (d : IntegerData P) (a b c : Fin n) :
    d.turn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c) := by
  rw [← d.represents a, ← d.represents b, ← d.represents c]
  simp only [IntegerData.turn,decide_eq_true_eq,orient]
  norm_cast

theorem IntegerData.right_correct {P : Input n} (d : IntegerData P) (p q : Fin n) :
    d.x p < d.x q ↔ (P.pt p).1 < (P.pt q).1 := by
  rw [← d.represents p,← d.represents q]
  change d.x p < d.x q ↔ (d.x p : ℝ) < (d.x q : ℝ)
  norm_cast

/-- Integer keys preserve the horizontal order. The turn operation may
    read either integer coordinates or exact real coordinates. -/
structure ComparisonData (P : Input n) where
  x : Fin n → Int
  turn : Turn n
  right_correct : ∀ p q, x p < x q ↔ (P.pt p).1 < (P.pt q).1
  turn_correct : ∀ a b c, turn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)

def IntegerData.comparisons {P : Input n} (d : IntegerData P) : ComparisonData P :=
  ⟨d.x,d.turn,d.right_correct,d.turn_correct⟩

private noncomputable def dualValue (P : Input n) (p : Fin n) (t : ℝ) : ℝ :=
  (P.pt p).1*t-(P.pt p).2

theorem dual_crossing_abscissa {P : Input n} {p q : Fin n} (h : (P.pt q).1 ≠ (P.pt p).1) (t : ℝ) :
    dualValue P p t = dualValue P q t ↔ t = slope (P.pt p) (P.pt q) := by
  unfold dualValue slope
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  constructor <;> intro hEq <;> linarith only [hEq]

/-- The per-line crossings of a dual arrangement in increasing abscissa.
    Each row gives the labels of the other lines in the order they cross. -/
structure DualRows (P : Input n) where
  row : Fin n → List (Fin n)
  peers : ∀ p q, q ∈ row p ↔ q ≠ p
  ordered : ∀ p, (row p).Pairwise fun a b => slope (P.pt p) (P.pt a) < slope (P.pt p) (P.pt b)

private def rightFilter {P : Input n} (d : ComparisonData P) (p : Fin n) : List (Fin n) → Counted (List (Fin n))
  | [] => ⟨[],4⟩
  | q::rest =>
    let tail := rightFilter d p rest
    ⟨if d.x p < d.x q then q::tail.out else tail.out,tail.steps+16⟩

private theorem rightFilter_ref {P : Input n} (d : ComparisonData P) (p : Fin n) (xs : List (Fin n)) :
    (rightFilter d p xs).out = xs.filter (fun q => decide (d.x p < d.x q)) ∧
      (rightFilter d p xs).steps = 16*xs.length+4 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q rest ih =>
    refine ⟨by by_cases h : d.x p < d.x q <;> simp [rightFilter,ih.1,h],?_⟩
    simp only [rightFilter,ih.2,List.length_cons]
    omega

def prepareRow {P : Input n} (d : ComparisonData P) (p : Fin n) (xs : List (Fin n)) : Counted (Array (Fin n)) :=
  let keeping := rightFilter d p xs
  ⟨keeping.out.toArray,keeping.steps+8*keeping.out.length+8⟩

theorem prepareRow_rate {P : Input n} (d : ComparisonData P) (p : Fin n) (xs : List (Fin n)) :
    (prepareRow d p xs).steps ≤ 24*xs.length+12 := by
  have ⟨hList,hRun⟩ := rightFilter_ref d p xs
  have hLen := List.length_filter_le (p := fun q => decide (d.x p < d.x q)) xs
  simp only [prepareRow,hRun,hList]
  omega

private theorem prepared_rows {P : Input n} (d : ComparisonData P) (D : DualRows P) (p : Fin n) :
    let xs := ((prepareRow d p (D.row p)).out).toList
    (∀ a, a ∈ xs ↔ (P.pt p).1 < (P.pt a).1) ∧
      xs.Pairwise (fun a b => slope (P.pt p) (P.pt a) < slope (P.pt p) (P.pt b)) := by
  simp only [prepareRow,(rightFilter_ref d p (D.row p)).1,List.toList_toArray]
  constructor
  · intro a
    rw [List.mem_filter,D.peers,decide_eq_true_eq,d.right_correct]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun hEq => h.ne (congrArg (fun i => (P.pt i).1) hEq.symm),h⟩
  · exact (D.ordered p).sublist List.filter_sublist

def rankTurn {P : Input n} (d : ComparisonData P) (ids : Array (Fin n)) : Turn ids.size :=
  fun a b c => d.turn ids[a.val] ids[b.val] ids[c.val]

/-- The computed row is used directly by the sparse counter, while the
    inverse equivalence is merely a correctness witness. -/
noncomputable def anchorInput {P : Input n} (d : ComparisonData P) (D : DualRows P) (p : Fin n) : AnchorInput P p := by
  let ids := (prepareRow d p (D.row p)).out
  have hMembers : ∀ a, a ∈ ids.toList ↔ (P.pt p).1 < (P.pt a).1 := (prepared_rows d D p).1
  have hOrdered : ids.toList.Pairwise (fun a b => slope (P.pt p) (P.pt a) < slope (P.pt p) (P.pt b)) :=
    (prepared_rows d D p).2
  let read (i : Fin ids.size) : RightVertex P p := ⟨ids[i.val], (hMembers _).mp (by
    exact List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩)⟩
  have hRank : StrictMono fun i => (terrainPoint P p (read i)).1 := by
    intro i j hij
    have hi : i.val < ids.toList.length := by simp
    have hj : j.val < ids.toList.length := by simp
    exact List.pairwise_iff_getElem.mp hOrdered i.val j.val hi hj hij
  have hInj : Function.Injective read := fun _ _ he => hRank.injective (congrArg (fun q : RightVertex P p => (terrainPoint P p q).1) he)
  have hSurj : Function.Surjective read := by
    intro q
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((hMembers q.val).mpr q.property)
    exact ⟨⟨i,by simpa using hi⟩, Subtype.ext (by simpa [read] using he)⟩
  refine ⟨ids.size, Equiv.ofBijective read ⟨hInj,hSurj⟩, hRank, rankTurn d ids, ?_⟩
  intro a b c
  exact d.turn_correct _ _ _

def countRowTotal {P : Input n} (d : ComparisonData P) (p : Fin n) (xs : List (Fin n)) : Counted Nat :=
  let prepared := prepareRow d p xs
  let turn := rankTurn d prepared.out
  let graph := EmptyTriangleQueues.report turn
  let result := EmptyTriangleSparseLayer.total graph.out turn
  ⟨result.out,prepared.steps+graph.steps+result.steps+8⟩

theorem countRowTotal_correct {P : Input n} (d : ComparisonData P) (D : DualRows P) (p : Fin n)
    (hGP : Projection.GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    (countRowTotal d p (D.row p)).out = (EmptyTriangleSparseLayer.anchoredAllPolygons P p).card :=
  (anchorInput d D p).runTotal_correct hGP hx

private theorem row_length_le {P : Input n} (D : DualRows P) (p : Fin n) : (D.row p).length ≤ n := by
  classical
  have hNd : (D.row p).Nodup := (D.ordered p).imp fun h he => h.ne (congrArg (slope (P.pt p) ∘ P.pt) he)
  rw [← List.toFinset_card_of_nodup hNd]
  simpa using Finset.card_le_univ (D.row p).toFinset

theorem countRowTotal_rate {P : Input n} (d : ComparisonData P) (D : DualRows P) (p : Fin n)
    (hGP : Projection.GeneralPosition P) :
    (countRowTotal d p (D.row p)).steps ≤
      24*n+200*(EmptyTriangleQueueGeometry.anchoredEmptyPairs P p (anchorInput d D p).vertex).card+
        120*(anchorInput d D p).size+60 := by
  let A := anchorInput d D p
  have hRun := A.runTotal_rate hGP
  have hPrep := prepareRow_rate d p (D.row p)
  have hLen := row_length_le D p
  have hCost : (countRowTotal d p (D.row p)).steps = (prepareRow d p (D.row p)).steps+A.runTotal.steps+4 := by
    let reported := EmptyTriangleQueues.report A.turn
    let result := EmptyTriangleSparseLayer.total reported.out A.turn
    change (prepareRow d p (D.row p)).steps+reported.steps+result.steps+8 =
      (prepareRow d p (D.row p)).steps+(reported.steps+result.steps+4)+4
    omega
  rw [hCost]
  change _ ≤ 24*n+200*(EmptyTriangleQueueGeometry.anchoredEmptyPairs P p A.vertex).card+120*A.size+60
  omega

private def sumRowsTotal {P : Input n} (d : ComparisonData P) (rows : Fin n → List (Fin n)) :
    List (Fin n) → Counted Nat
  | [] => ⟨0,4⟩
  | p::ps =>
    let here := countRowTotal d p (rows p)
    let rest := sumRowsTotal d rows ps
    ⟨here.out+rest.out,here.steps+rest.steps+8⟩

private theorem sumRowsTotal_ref {P : Input n} (d : ComparisonData P) (rows : Fin n → List (Fin n))
    (ps : List (Fin n)) :
    (sumRowsTotal d rows ps).out = (ps.map fun p => (countRowTotal d p (rows p)).out).sum ∧
      (sumRowsTotal d rows ps).steps = (ps.map fun p => ((countRowTotal d p (rows p)).steps+8)).sum+4 := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    refine ⟨by simp [sumRowsTotal,ih.1],?_⟩
    simp only [sumRowsTotal,ih.2,List.map_cons,List.sum_cons]
    omega

def countFromDualRows {P : Input n} (d : ComparisonData P) (rows : Fin n → List (Fin n)) : Counted Nat :=
  let values := sumRowsTotal d rows (List.finRange n)
  ⟨values.out,values.steps+8*n+4⟩

theorem countFromDualRows_correct {P : Input n} (d : ComparisonData P) (D : DualRows P)
    (hGP : Projection.GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    (countFromDualRows d D.row).out = (EmptyDagSolve.actualPolygons P).card := by
  change (sumRowsTotal d D.row (List.finRange n)).out = _
  rw [(sumRowsTotal_ref d D.row (List.finRange n)).1]
  simp_rw [fun p => countRowTotal_correct d D p hGP hx]
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll,EmptyTriangleSparseLayer.anchoredAll_sum P hx]

theorem countFromDualRows_rate {P : Input n} (d : ComparisonData P) (D : DualRows P)
    (hGP : Projection.GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    (countFromDualRows d D.row).steps ≤ 636*(EmptyTriangleSparseLayer.emptyTriangles P).card+544 := by
  classical
  let anchors := fun p => anchorInput d D p
  let T := (EmptyTriangleSparseLayer.emptyTriangles P).card
  let t (p : Fin n) := (EmptyTriangleQueueGeometry.anchoredEmptyPairs P p (anchors p).vertex).card
  have hSum : (∑ p : Fin n, ((countRowTotal d p (D.row p)).steps+8)) ≤
      (∑ p : Fin n, (24*n+200*t p+120*(anchors p).size+68)) := by
    apply Finset.sum_le_sum
    intro p _
    exact Nat.add_le_add_right (countRowTotal_rate d D p hGP) 8
  have hT : (∑ p : Fin n, t p) = T := EmptyTriangleSparseLayer.all_anchor_triangles_eq anchors hGP hx
  have hFormula : (∑ p : Fin n, (24*n+200*t p+120*(anchors p).size+68)) =
      24*(n*n)+200*T+120*(∑ p : Fin n, (anchors p).size)+68*n := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hT]
    simp only [nsmul_eq_mul,Nat.cast_id]
    ring
  rw [hFormula] at hSum
  have hLen := EmptyTriangleSparseLayer.all_anchor_size_le_triangles anchors hGP hx
  have hLinear := EmptyTriangleSparseLayer.all_anchor_triangles_cover_input anchors hGP hx
  have hQuadratic := EmptyTriangleSparseLayer.quadratic_preprocessing_absorbed anchors hGP hx
  change (∑ p : Fin n, (anchors p).size) ≤ T+n at hLen
  change n ≤ T+2 at hLinear
  change n*n ≤ 5*T+6 at hQuadratic
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  have hCost := (sumRowsTotal_ref d D.row (List.finRange n)).2
  rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll] at hCost
  change (sumRowsTotal d D.row (List.finRange n)).steps+8*n+4 ≤ 636*T+544
  rw [hCost]
  omega

def countRowSizes {P : Input n} (d : ComparisonData P) (p : Fin n) (xs : List (Fin n)) (cap : Nat) : Counted (List Nat) :=
  let prepared := prepareRow d p xs
  let turn := rankTurn d prepared.out
  let graph := EmptyTriangleQueues.report turn
  let result := EmptyTriangleSparseLayer.sized graph.out turn cap
  ⟨result.out.totals,prepared.steps+graph.steps+result.steps+8⟩

def countSizesFromDualRows {P : Input n} (d : ComparisonData P) (rows : Fin n → List (Fin n)) (cap : Nat) :
    Counted (List Nat) :=
  EmptyTriangleSparseLayer.collectSizes (fun p => countRowSizes d p (rows p) cap) cap

private theorem countSizes_setup {P : Input n} (d : ComparisonData P) (D : DualRows P) (cap : Nat) :
    let anchors := fun p => anchorInput d D p
    (countSizesFromDualRows d D.row cap).out = (EmptyTriangleSparseLayer.runAllSizes anchors cap).out ∧
      (countSizesFromDualRows d D.row cap).steps = (EmptyTriangleSparseLayer.runAllSizes anchors cap).steps+
        ∑ p : Fin n, ((prepareRow d p (D.row p)).steps+4) := by
  let anchors := fun p => anchorInput d D p
  let before (p : Fin n) : Counted (List Nat) :=
    let res := (anchors p).runSizes cap
    ⟨res.out.totals,res.steps⟩
  let after (p : Fin n) := countRowSizes d p (D.row p) cap
  let setup (p : Fin n) := (prepareRow d p (D.row p)).steps+4
  have hOut (p : Fin n) : (before p).out = (after p).out := rfl
  have hSteps (p : Fin n) : (after p).steps = (before p).steps+setup p := by
    let graph := EmptyTriangleQueues.report (anchors p).turn
    let result := EmptyTriangleSparseLayer.sized graph.out (anchors p).turn cap
    let prep := (prepareRow d p (D.row p)).steps
    change prep+graph.steps+result.steps+8 = graph.steps+result.steps+4+(prep+4)
    omega
  exact EmptyTriangleSparseLayer.collectSizes_withSetup before after setup cap hOut hSteps

theorem countSizesFromDualRows_correct {P : Input n} (d : ComparisonData P) (D : DualRows P)
    (hGP : Projection.GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) (cap k : Nat) (hk : k ≤ cap) :
    (countSizesFromDualRows d D.row cap).out[cap-k]?.getD 0 =
      ((EmptyDagSolve.actualPolygons P).filter fun s => s.card = k+3).card := by
  rw [(countSizes_setup d D cap).1]
  exact EmptyTriangleSparseLayer.runAllSizes_correct (fun p => anchorInput d D p) hGP hx cap k hk

theorem countSizesFromDualRows_rate {P : Input n} (d : ComparisonData P) (D : DualRows P)
    (hGP : Projection.GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) (cap : Nat) :
    (countSizesFromDualRows d D.row cap).steps ≤ (cap+1)*(636*(EmptyTriangleSparseLayer.emptyTriangles P).card+568) := by
  let anchors := fun p => anchorInput d D p
  let T := (EmptyTriangleSparseLayer.emptyTriangles P).card
  have hSteps := EmptyTriangleSparseLayer.runAllSizes_outputSensitive anchors hGP hx cap
  have hLinear := EmptyTriangleSparseLayer.all_anchor_triangles_cover_input anchors hGP hx
  have hQuadratic := EmptyTriangleSparseLayer.quadratic_preprocessing_absorbed anchors hGP hx
  have hSetup : (∑ p : Fin n, ((prepareRow d p (D.row p)).steps+4)) ≤ 24*(n*n)+16*n := by
    have hPoint (p : Fin n) : (prepareRow d p (D.row p)).steps+4 ≤ 24*n+16 := by
      have hRate := prepareRow_rate d p (D.row p)
      have hLen := row_length_le D p
      omega
    calc
      _ ≤ ∑ _ : Fin n, (24*n+16) := Finset.sum_le_sum fun p _ => hPoint p
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]; ring
  have hSetupT : (∑ p : Fin n, ((prepareRow d p (D.row p)).steps+4)) ≤ 136*T+176 := by omega
  rw [(countSizes_setup d D cap).2]
  change (EmptyTriangleSparseLayer.runAllSizes anchors cap).steps+(∑ p : Fin n, ((prepareRow d p (D.row p)).steps+4)) ≤
    (cap+1)*(636*T+568)
  calc
    _ ≤ (cap+1)*(312*T+188*n+16)+(136*T+176) := Nat.add_le_add hSteps hSetupT
    _ ≤ (cap+1)*(500*T+392)+(cap+1)*(136*T+176) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    _ = _ := by ring

end ConvexLean.EmptyTriangleDualRanks
