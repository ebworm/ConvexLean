import ConvexLean.OrdinaryWordCoverage

/-! The slope table for the word implementation stores pairs of vertices.
    Both the order and the duplicate test use signed integer products. -/
namespace ConvexLean.OrdinaryPairTable

open Cost (Counted)
open GeometricWordSize ShortWordBridge
open ChainReplacement (Edge)
open StartWindows (inRun wordBits wordBits_pos wordBits_bound)

variable {n : ℕ}

private def compareHorizontal (d : Coordinates n) (a b : Fin n) : Bool :=
  !(compareRun d (.markedX false none b) (.markedX false none a)).out

def rankOrder (d : Coordinates n) : Counted (Array (Fin n)) :=
  let ordered := Cost.sort (compareHorizontal d) 1179648 (List.finRange n)
  ⟨ordered.out.toArray, ordered.steps+12*n+8⟩

theorem rankOrder_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    (rankOrder d).out = (OrdinaryWordCoverage.actualRank P).order.toArray := by
  have hCmp : compareHorizontal d = RankInput.byHorizontal (CoordinateCost.run P).out := by
    funext a b
    exact (rank_sort_word P d hd a b).symm
  simp only [rankOrder, hCmp, Cost.sort_out]
  change _ = (Cost.sort (RankInput.byHorizontal (CoordinateCost.run P).out) 16 (List.finRange n)).out.toArray
  rw [Cost.sort_out]

theorem rankOrder_steps (d : Coordinates n) :
    (rankOrder d).steps ≤ 2400000*((n+1)*wordBits n) := by
  let b := wordBits n
  let cap := (n+1)*b
  let ordered := Cost.sort (compareHorizontal d) 1179648 (List.finRange n)
  have hb : 0 < b := wordBits_pos n
  have hN : (List.finRange n).length ≤ 2^b := by
    rw [List.length_finRange]
    exact (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hSort : ordered.steps ≤ 2359488*cap := by
    apply (Cost.sort_steps_pow _ _ _ _ hN).trans
    rw [List.length_finRange]
    calc
      _ ≤ (1179744*(2*b))*(n+1) := Nat.mul_le_mul (Nat.mul_le_mul_left 1179744 (by omega))
        (max_le (by omega) (by omega))
      _ = _ := by dsimp [cap]; ring
  have hSmall : n+1 ≤ cap := Nat.le_mul_of_pos_right _ hb
  change ordered.steps+12*n+8 ≤ 2400000*cap
  omega

def rankWord (P : Input n) (d : Coordinates n) (hd : d.Realizes P) : Counted (PreparedRank P) :=
  let ranked := rankOrder d
  let order : Vector (Fin n) n := ⟨ranked.out, by rw [rankOrder_out P d hd]; exact Vector.size_toArray _⟩
  ⟨⟨order, by
    have hOrder : order = (OrdinaryWordCoverage.actualRank P).order :=
      Vector.toArray_inj.mp (rankOrder_out P d hd)
    rw [hOrder]
    exact (OrdinaryWordCoverage.actualRank P).strict⟩, ranked.steps⟩

theorem rankWord_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    (rankWord P d hd).out = OrdinaryWordCoverage.actualRank P := by
  generalize hR : OrdinaryWordCoverage.actualRank P = R
  let order := (rankWord P d hd).out.order
  have he : order = R.order := by
    apply Vector.toArray_inj.mp
    change (rankOrder d).out = R.order.toArray
    rw [rankOrder_out P d hd, hR]
  cases hp : (rankWord P d hd).out with
  | mk a ha =>
    cases R with
    | mk b hb =>
      have hab : a = b := by simpa only [order, hp] using he
      cases hab
      rfl

theorem rankWord_steps (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    (rankWord P d hd).steps ≤ 2400000*((n+1)*wordBits n) :=
  rankOrder_steps d

private def enumerate (n : ℕ) : List (Fin n) → Counted (List (Edge n))
  | [] => ⟨[], 4⟩
  | u :: us =>
    let tail := enumerate n us
    let row := Directions.edgesFrom u
    ⟨row ++ tail.out, tail.steps + 32*n + 24⟩

private theorem enumerate_out (us : List (Fin n)) :
    (enumerate n us).out = us.flatMap Directions.edgesFrom := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [enumerate, ih]

private theorem enumerate_steps (us : List (Fin n)) :
    (enumerate n us).steps ≤ (32*n + 24)*us.length + 4 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [enumerate, List.length_cons, Nat.mul_succ]
    omega

private def sourcePair (order : Vector (Fin n) n) (e : Edge n) : Endpoints n :=
  (order[e.1.val]'e.1.isLt, order[e.2.val]'e.2.isLt)

def comparePair {P : Input n} (d : Coordinates n) (R : PreparedRank P) (tag : Bool)
    (a b : Edge n) : Counted Bool :=
  compareRun d (.markedSlope tag none (sourcePair R.order a)) (.markedSlope tag none (sourcePair R.order b))

theorem comparePair_steps {P : Input n} (d : Coordinates n) (R : PreparedRank P) (tag : Bool)
    (a b : Edge n) :
    (comparePair d R tag a b).steps ≤ 1179640 := compareRun_steps d _ _

theorem comparePair_spec {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (R : PreparedRank P) (tag : Bool) (a b : Edge n) :
    (comparePair d R tag a b).out = true ↔
      Directions.edgeSlope (inRun R.input tag) a < Directions.edgeSlope (inRun R.input tag) b := by
  rw [comparePair, compareRun_spec]
  change
    (slopeExpr (basePoint tag (R.origin a.1)) (basePoint tag (R.origin a.2))).value d <
      (slopeExpr (basePoint tag (R.origin b.1)) (basePoint tag (R.origin b.2))).value d ↔ _
  rw [baseSlope_ranked P R d hd tag a, baseSlope_ranked P R d hd tag b]

private def before {P : Input n} (d : Coordinates n) (R : PreparedRank P) (tag : Bool)
    (a b : Edge n) : Bool :=
  !(comparePair d R tag b a).out

private theorem before_spec {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (R : PreparedRank P) (tag : Bool) (a b : Edge n) :
    before d R tag a b = true ↔
      Directions.edgeSlope (inRun R.input tag) a ≤ Directions.edgeSlope (inRun R.input tag) b := by
  rw [← not_lt, ← comparePair_spec d hd R tag b a]
  unfold before
  cases (comparePair d R tag b a).out <;> decide

private def unique {A : Type} (strict : A → A → Counted Bool) : List A → Counted (List A)
  | [] => ⟨[], 4⟩
  | [a] => ⟨[a], 4⟩
  | a :: b :: rest =>
    let tail := unique strict (b :: rest)
    let cmp := strict a b
    ⟨if cmp.out then a :: tail.out else tail.out, tail.steps + cmp.steps + 16⟩

private theorem unique_spec {A : Type} (strict : A → A → Counted Bool) (key : A → ℝ)
    (hCmp : ∀ a b, (strict a b).out = true ↔ key a < key b) :
    ∀ xs : List A, xs.Pairwise (fun a b => key a ≤ key b) →
      (∀ x, x ∈ (unique strict xs).out.map key ↔ x ∈ xs.map key) ∧
      ((unique strict xs).out.map key).Pairwise (· < ·) := by
  intro xs
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    cases xs with
    | nil => simp [unique]
    | cons b rest =>
      intro hOrder
      obtain ⟨hA, hTail⟩ := List.pairwise_cons.mp hOrder
      obtain ⟨hMem, hStrict⟩ := ih hTail
      have hAB : key a ≤ key b := hA b List.mem_cons_self
      by_cases h : key a < key b
      · simp only [unique, ite_eq_left ((hCmp a b).mpr h), List.map_cons]
        refine ⟨fun x => by simp only [List.mem_cons, hMem, List.map_cons],
          List.pairwise_cons.mpr ⟨?_,hStrict⟩⟩
        intro z hz
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ((hMem z).mp hz)
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h
        · exact h.trans_le ((List.pairwise_cons.mp hTail).1 c hc)
      · have hEq : key a = key b := le_antisymm hAB (le_of_not_gt h)
        simp only [unique, ite_eq_right (fun t => h ((hCmp a b).mp t))]
        refine ⟨?_,hStrict⟩
        intro z
        rw [hMem z]
        simp [hEq]

private theorem unique_steps {A : Type} (strict : A → A → Counted Bool) (cmp : ℕ)
    (hCmp : ∀ a b, (strict a b).steps ≤ cmp) (xs : List A) :
    (unique strict xs).steps ≤ (cmp+16)*xs.length+4 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => simp [unique]
    | cons b rest =>
      have h := hCmp a b
      simp only [unique, List.length_cons, Nat.mul_succ] at *
      omega

def run {P : Input n} (d : Coordinates n) (R : PreparedRank P) (tag : Bool) :
    Counted (Array (Edge n)) :=
  let edges := enumerate n (List.finRange n)
  let ordered := Cost.sort (before d R tag) 1179648 edges.out
  let distinct := unique (comparePair d R tag) ordered.out
  ⟨distinct.out.toArray, edges.steps + ordered.steps + distinct.steps + 20⟩

theorem run_decodes {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (R : PreparedRank P) (tag : Bool) :
    (run d R tag).out.map (Directions.edgeSlope (inRun R.input tag)) =
      (SlopeTable.run (inRun R.input tag)).out := by
  classical
  let Q := inRun R.input tag
  let key := Directions.edgeSlope Q
  let xs := (enumerate n (List.finRange n)).out
  let ys := (Cost.sort (before d R tag) 1179648 xs).out
  have hPerm : ys.Perm (Directions.allEdges n) := by
    rw [show Directions.allEdges n = xs by simp [xs, Directions.allEdges, enumerate_out]]
    exact Cost.sort_perm _ _ _
  have hOrder : ys.Pairwise (fun a b => key a ≤ key b) := by
    apply (Cost.sort_pairwise (before d R tag) 1179648 xs ?_ ?_).imp
    · intro a b h
      exact (before_spec d hd R tag a b).mp h
    · intro a b c hab hbc
      apply (before_spec d hd R tag a c).mpr
      exact ((before_spec d hd R tag a b).mp hab).trans ((before_spec d hd R tag b c).mp hbc)
    · intro a b
      rcases le_total (key a) (key b) with h | h
      · simp [(before_spec d hd R tag a b).mpr h]
      · simp [(before_spec d hd R tag b a).mpr h]
  let zs := (unique (comparePair d R tag) ys).out.map key
  obtain ⟨hMem,hStrict⟩ := unique_spec (comparePair d R tag) key (comparePair_spec d hd R tag) ys hOrder
  have hSet : zs.toFinset = CrossingBound.pairSlopes Q := by
    ext x
    rw [List.mem_toFinset, show x ∈ zs ↔ x ∈ ys.map key from hMem x, (hPerm.map key).mem_iff]
    simp [CrossingBound.pairSlopes, key, List.mem_map, Directions.mem_allEdges]
  have hSorted := (List.toFinset_sort (α := ℝ) (· ≤ ·) (hStrict.imp fun h => h.ne)).mpr
    (hStrict.imp fun h => h.le)
  rw [show zs.toFinset = CrossingBound.pairSlopes Q from hSet] at hSorted
  simpa only [run, zs, ys, xs, key, Q, List.map_toArray, SlopeTable.run_out, RayRank.sortedMarks]
    using congrArg List.toArray hSorted.symm

theorem run_steps {P : Input n} (d : Coordinates n) (R : PreparedRank P) (tag : Bool) :
    (run d R tag).steps ≤ 6000000 * ((n+1)^2 * wordBits n) := by
  let b := wordBits n
  let xs := enumerate n (List.finRange n)
  let ys := Cost.sort (before d R tag) 1179648 xs.out
  let zs := unique (comparePair d R tag) ys.out
  let m := xs.out.length
  let cap := (n+1)^2
  have hb : 0 < b := wordBits_pos n
  have hN : n ≤ 2^b := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hM : m ≤ n*n := by
    rw [show m = (Directions.allEdges n).length by simp [m, xs, enumerate_out, Directions.allEdges],
      Directions.length_allEdges]
    exact Nat.mul_le_mul_left _ (by omega)
  have hExp : m ≤ 2^(2*b) := by
    rw [Nat.mul_comm 2 b, Nat.pow_mul, pow_two]
    exact hM.trans (Nat.mul_le_mul hN hN)
  have hMax : max 1 m ≤ cap := by
    apply max_le
    · exact Nat.pow_pos (by omega)
    · exact hM.trans (by dsimp [cap]; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
  have hCap : cap ≤ cap*b := Nat.le_mul_of_pos_right _ hb
  have hSize : m ≤ cap*b := (le_max_right 1 m).trans (hMax.trans hCap)
  have hOne : 1 ≤ cap*b := (le_max_left 1 m).trans (hMax.trans hCap)
  have hEdges := enumerate_steps (List.finRange n)
  rw [List.length_finRange] at hEdges
  have hEdges' : xs.steps ≤ 64*cap := by
    dsimp [cap]
    rw [pow_two]
    nlinarith [show xs.steps ≤ (32*n+24)*n+4 from hEdges]
  have hSort : ys.steps ≤ 3539232*(cap*b) := by
    apply (Cost.sort_steps_pow _ _ _ _ hExp).trans
    calc
      _ ≤ (1179744*(3*b))*cap := Nat.mul_le_mul (Nat.mul_le_mul_left 1179744 (by omega)) hMax
      _ = _ := by ring
  have hUnique := unique_steps (comparePair d R tag) 1179640 (comparePair_steps d R tag) ys.out
  rw [show ys.out.length = m from (Cost.sort_perm _ _ _).length_eq] at hUnique
  have hUnique' : zs.steps ≤ 1179656*(cap*b)+4 :=
    hUnique.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hSize) _)
  have hEdges'' := hEdges'.trans (Nat.mul_le_mul_left 64 hCap)
  change xs.steps + ys.steps + zs.steps + 20 ≤ 6000000*(cap*b)
  omega

/-- Keep source point indices in the resulting slope table. -/
def originals {P : Input n} (d : Coordinates n) (R : PreparedRank P) (tag : Bool) :
    Counted (Array (Endpoints n)) :=
  let table := run d R tag
  ⟨table.out.map (sourcePair R.order), table.steps+12*table.out.size+8⟩

noncomputable def decode (d : Coordinates n) (tag : Bool) (pair : Endpoints n) : ℝ :=
  (slopeExpr (basePoint tag pair.1) (basePoint tag pair.2)).value d

theorem originals_decodes {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (R : PreparedRank P) (tag : Bool) :
    (originals d R tag).out.map (decode d tag) = (SlopeTable.run (inRun R.input tag)).out := by
  have hKey : (decode d tag ∘ sourcePair R.order) = Directions.edgeSlope (inRun R.input tag) :=
    funext (baseSlope_ranked P R d hd tag)
  simp only [originals, Array.map_map, hKey, run_decodes d hd R tag]

theorem originals_size {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (R : PreparedRank P) (tag : Bool) :
    (originals d R tag).out.size = (CrossingBound.pairSlopes (inRun R.input tag)).card := by
  simpa only [Array.size_map, SlopeTable.run_out, RayRank.sortedMarks_size] using
    congrArg Array.size (originals_decodes d hd R tag)

theorem originals_steps {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (R : PreparedRank P) (tag : Bool) :
    (originals d R tag).steps ≤ 6000020 * ((n+1)^2 * wordBits n) := by
  let cap := (n+1)^2 * wordBits n
  have hCap : (n+1)^2 ≤ cap := Nat.le_mul_of_pos_right _ (wordBits_pos n)
  have hSize : (run d R tag).out.size ≤ cap := by
    have he := originals_size d hd R tag
    simp only [originals, Array.size_map] at he
    rw [he]
    exact (CrossingBound.pairSlopes_card_le _).trans
      ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans hCap)
  have hOne : 1 ≤ cap := (Nat.pow_pos (by omega : 0 < n+1)).trans_le hCap
  have hRun : (run d R tag).steps ≤ 6000000*cap := run_steps d R tag
  change (run d R tag).steps + 12*(run d R tag).out.size + 8 ≤ 6000020*cap
  omega

structure Prepared (P : Input n) where
  rank : PreparedRank P
  up : Array (Endpoints n)
  down : Array (Endpoints n)

def prepare (P : Input n) (d : Coordinates n) (hd : d.Realizes P) : Counted (Prepared P) :=
  let rank := rankWord P d hd
  let up := originals d rank.out false
  let down := originals d rank.out true
  ⟨⟨rank.out, up.out, down.out⟩, rank.steps+up.steps+down.steps+16⟩

theorem prepare_decodes (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    let ref := OrdinaryWordCoverage.actualRank P
    let tab := (prepare P d hd).out
    tab.rank = ref ∧
      tab.up.map (decode d false) = OrdinaryWordCoverage.actualTables ref.input false ∧
      tab.down.map (decode d true) = OrdinaryWordCoverage.actualTables ref.input true := by
  refine ⟨rankWord_out P d hd,?_,?_⟩ <;>
    simp only [prepare, rankWord_out P d hd, originals_decodes d hd, OrdinaryWordCoverage.actualTables]

theorem prepare_steps (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    (prepare P d hd).steps ≤ 14400056*((n+1)^2 * wordBits n) := by
  let rank := rankWord P d hd
  let cap := (n+1)^2 * wordBits n
  have hb : 0 < wordBits n := wordBits_pos n
  have hCap : (n+1) * wordBits n ≤ cap := by
    apply Nat.mul_le_mul_right
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hOne : 1 ≤ cap :=
    Nat.succ_le_iff.mpr (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hb)
  have hRank : rank.steps ≤ 2400000*cap :=
    (rankWord_steps P d hd).trans (Nat.mul_le_mul_left 2400000 hCap)
  have hUp := originals_steps d hd rank.out false
  have hDown := originals_steps d hd rank.out true
  change rank.steps + (originals d rank.out false).steps + (originals d rank.out true).steps + 16 ≤ 14400056*cap
  omega

end ConvexLean.OrdinaryPairTable
