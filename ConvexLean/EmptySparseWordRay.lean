import ConvexLean.EmptySparseWords
import ConvexLean.RayCutBatch

/-! Word-level root-rank search and ray descent. The table traversed by
queries stores only ranks and vertex labels, and its real-valued marks
are replaced by the endpoints of their secants. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize RaySearch RayOracle

variable {n : ℕ} {V : Type*}

def binaryWord (test : ℕ → Counted Bool) : ℕ → ℕ → ℕ → Counted ℕ
  | 0, lo, _ => ⟨lo, 0⟩
  | _ + 1, lo, 0 => ⟨lo, 0⟩
  | fuel + 1, lo, count + 1 =>
    let split := (count + 1) / 2
    let cmp := test (lo + split)
    let next := if cmp.out then binaryWord test fuel (lo + split + 1) (count - split)
      else binaryWord test fuel lo split
    ⟨next.out, next.steps + cmp.steps + 12⟩

theorem binaryWord_out (read : ℕ → ℝ) (lam : ℝ) (test : ℕ → Counted Bool)
    (h : ∀ i, (test i).out = true ↔ read i ≤ lam) (fuel lo count : ℕ) :
    (binaryWord test fuel lo count).out = (RayRank.binary read lam fuel lo count).out := by
  induction fuel generalizing lo count with
  | zero => rfl
  | succ fuel ih =>
    cases count with
    | zero => rfl
    | succ count =>
      let i := lo + (count + 1) / 2
      by_cases hc : read i ≤ lam
      · simp only [binaryWord, RayRank.binary, ← show i = lo + (count + 1) / 2 from rfl,
          (h i).mpr hc, hc, ite_true, ih]
      · have hf : (test i).out = false := Bool.eq_false_iff.mpr fun ht => hc ((h i).mp ht)
        simp only [binaryWord, RayRank.binary, ← show i = lo + (count + 1) / 2 from rfl,
          hf, Bool.false_eq_true, ite_false, hc, ih]

theorem binaryWord_steps (test : ℕ → Counted Bool) (fee : ℕ)
    (h : ∀ i, (test i).steps ≤ fee) (fuel lo count : ℕ) :
    (binaryWord test fuel lo count).steps ≤ (fee + 12) * fuel := by
  induction fuel generalizing lo count with
  | zero => simp [binaryWord]
  | succ fuel ih =>
    cases count with
    | zero => simp [binaryWord]
    | succ count =>
      have hc := h (lo + (count + 1) / 2)
      cases he : (test (lo + (count + 1) / 2)).out <;>
        simp only [binaryWord, he, Bool.false_eq_true, ite_false, ite_true, Nat.mul_succ] <;>
        have hNext := ih (if (test (lo + (count + 1) / 2)).out then lo + (count + 1) / 2 + 1 else lo)
          (if (test (lo + (count + 1) / 2)).out then count - (count + 1) / 2 else (count + 1) / 2) <;>
        simp only [he, Bool.false_eq_true, ite_false, ite_true] at hNext <;> omega

theorem binaryWord_steps_ref (read : ℕ → ℝ) (lam : ℝ) (test : ℕ → Counted Bool)
    (fee : ℕ) (hTest : ∀ i, (test i).out = true ↔ read i ≤ lam)
    (hFee : ∀ i, (test i).steps ≤ fee) (fuel lo count : ℕ) :
    (binaryWord test fuel lo count).steps ≤ (fee + 12) *
      (RayRank.binary read lam fuel lo count).steps := by
  induction fuel generalizing lo count with
  | zero => simp [binaryWord, RayRank.binary]
  | succ fuel ih =>
    cases count with
    | zero => simp [binaryWord, RayRank.binary]
    | succ count =>
      let i := lo + (count + 1) / 2
      have hc := hFee i
      by_cases h : read i ≤ lam
      · have hn := ih (i + 1) (count - (count + 1) / 2)
        simp only [binaryWord, RayRank.binary, ← show i = lo + (count + 1) / 2 from rfl,
          (hTest i).mpr h, h, ite_true, Nat.mul_add, Nat.mul_one]
        omega
      · have he : (test i).out = false := Bool.eq_false_iff.mpr fun ht => h ((hTest i).mp ht)
        have hn := ih lo ((count + 1) / 2)
        simp only [binaryWord, RayRank.binary, ← show i = lo + (count + 1) / 2 from rfl,
          he, Bool.false_eq_true, ite_false, h, Nat.mul_add, Nat.mul_one]
        omega

inductive WordRayTable (V : Type*)
  | empty
  | leaf (v : V)
  | branch (rows : Array (Row V)) (left right : WordRayTable V)

def WordRayTable.lookup : WordRayTable V → ℕ → Option V
  | .empty, _ => none
  | .leaf v, _ => some v
  | .branch rows _ _, i => (rowAt rows i).winner

def WordRayTable.depth : WordRayTable V → ℕ
  | .empty | .leaf _ => 0
  | .branch _ l r => max l.depth r.depth + 1

inductive WordRayTable.Matches : WordRayTable V → Table V → Prop
  | empty : Matches .empty .empty
  | leaf (v : V) : Matches (.leaf v) (.leaf v)
  | branch (keys : Finset ℝ) {rows : Array (Row V)} {l r : WordRayTable V} {L R : Table V} :
      Matches l L → Matches r R → Matches (.branch rows l r) (.branch keys rows L R)

theorem WordRayTable.Matches.lookup {word : WordRayTable V} {real : Table V}
    (h : word.Matches real) (i : ℕ) : word.lookup i = real.lookup i := by
  cases h <;> rfl

theorem WordRayTable.Matches.depth {word : WordRayTable V} {real : Table V}
    (h : word.Matches real) : word.depth = real.depth := by
  induction h <;> simp [WordRayTable.depth, Table.depth, *]

def hitMaybe (test : V → Counted Bool) : Option V → Counted Bool
  | none => ⟨false, 2⟩
  | some v => test v

def descendWord (test : V → Counted Bool) : WordRayTable V → ℕ → Counted (Option V)
  | .empty, _ => ⟨none, 4⟩
  | .leaf v, _ =>
    let hit := test v
    ⟨if hit.out then some v else none, hit.steps + 4⟩
  | .branch rows l r, rank =>
    let row := rowAt rows rank
    let hit := hitMaybe test (l.lookup row.leftRank)
    let answer := if hit.out then descendWord test l row.leftRank else descendWord test r row.rightRank
    ⟨answer.out, answer.steps + hit.steps + 16⟩

section Realization

variable [LinearOrder V]

theorem descendWord_out (T : Terrain V) (ray : Ray) (test : V → Counted Bool)
    (hTest : ∀ v, (test v).out = true ↔ ray.Hits (T.pt v))
    {word : WordRayTable V} {real : Table V} (hTable : word.Matches real) (rank : ℕ) :
    (descendWord test word rank).out = (descend T ray real rank).answer := by
  have testEq (v : V) :
      (test v).out = decide (ray.slope * (T.pt v).1 + ray.offset < (T.pt v).2) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact hTest v
  induction hTable generalizing rank with
  | empty => rfl
  | leaf v => simp [descendWord, descend, testEq]
  | @branch keys rows l r L R hL hR ihL ihR =>
    have hMaybe (x : Option V) :
        (hitMaybe test x).out =
          x.any (fun v => decide (ray.slope * (T.pt v).1 + ray.offset < (T.pt v).2)) := by
      cases x <;> simp [hitMaybe, testEq]
    let row := rowAt rows rank
    let goLeft := (L.lookup row.leftRank).any
      (fun v => decide (ray.slope * (T.pt v).1 + ray.offset < (T.pt v).2))
    simp only [descendWord, hMaybe, hL.lookup]
    change (if goLeft then descendWord test l row.leftRank else descendWord test r row.rightRank).out =
      (if goLeft then descend T ray L row.leftRank else descend T ray R row.rightRank).answer
    cases goLeft <;> simp [ihL, ihR]

theorem descendWord_steps_ref (T : Terrain V) (ray : Ray) (test : V → Counted Bool)
    (fee : ℕ) (hTest : ∀ v, (test v).out = true ↔ ray.Hits (T.pt v))
    (hFee : ∀ v, (test v).steps ≤ fee)
    {word : WordRayTable V} {real : Table V} (hTable : word.Matches real) (rank : ℕ) :
    (descendWord test word rank).steps ≤ (fee + 18) * (descend T ray real rank).visits := by
  have testEq (v : V) :
      (test v).out = decide (ray.slope * (T.pt v).1 + ray.offset < (T.pt v).2) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact hTest v
  induction hTable generalizing rank with
  | empty => simp [descendWord, descend]
  | leaf v =>
    have h := hFee v
    simp only [descendWord, descend, Nat.mul_one]
    omega
  | @branch keys rows l r L R hL hR ihL ihR =>
    let row := rowAt rows rank
    let hit := hitMaybe test (l.lookup row.leftRank)
    let goLeft := (L.lookup row.leftRank).any
      (fun v => decide (ray.slope * (T.pt v).1 + ray.offset < (T.pt v).2))
    have he : hit.out = goLeft := by
      unfold hit goLeft
      rw [hL.lookup]
      cases L.lookup row.leftRank <;> simp [hitMaybe, testEq]
    have hb : hit.steps ≤ fee + 2 := by
      unfold hit
      cases l.lookup row.leftRank with
      | none => simp [hitMaybe]
      | some v => exact (hFee v).trans (Nat.le_add_right _ _)
    change (if hit.out then descendWord test l row.leftRank else descendWord test r row.rightRank).steps +
        hit.steps + 16 ≤ (fee + 18) * ((if goLeft then descend T ray L row.leftRank
      else descend T ray R row.rightRank).visits + 1)
    rw [he, Nat.mul_add, Nat.mul_one]
    have hl := ihL row.leftRank
    have hr := ihR row.rightRank
    cases goLeft <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

end Realization

theorem descendWord_steps (test : V → Counted Bool) (fee : ℕ) (hFee : ∀ v, (test v).steps ≤ fee)
    (word : WordRayTable V) (rank : ℕ) :
    (descendWord test word rank).steps ≤ (fee + 18) * (word.depth + 1) := by
  induction word generalizing rank with
  | empty => simp [descendWord, WordRayTable.depth]
  | leaf v =>
    have h := hFee v
    simp only [descendWord, WordRayTable.depth, Nat.zero_add, Nat.mul_one]
    omega
  | branch rows l r ihL ihR =>
    let row := rowAt rows rank
    let hit := hitMaybe test (l.lookup row.leftRank)
    have hHit : hit.steps ≤ fee + 2 := by
      unfold hit
      cases l.lookup row.leftRank with
      | none => simp [hitMaybe]
      | some v => exact (hFee v).trans (Nat.le_add_right _ _)
    have hL := (ihL row.leftRank).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_left l.depth r.depth)))
    have hR := (ihR row.rightRank).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right l.depth r.depth)))
    change (descendWord test l row.leftRank).steps ≤ (fee + 18) * (max l.depth r.depth + 1) at hL
    change (descendWord test r row.rightRank).steps ≤ (fee + 18) * (max l.depth r.depth + 1) at hR
    change (if hit.out then descendWord test l row.leftRank else descendWord test r row.rightRank).steps +
        hit.steps + 16 ≤ (fee + 18) * (max l.depth r.depth + 1 + 1)
    rw [show max l.depth r.depth + 1 + 1 = (max l.depth r.depth + 1).succ by rfl, Nat.mul_succ]
    cases hit.out <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

structure WordRayReady (V : Type*) where
  keys : Array (V × V)
  table : WordRayTable V

private def wordRankTest (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (keys : Array (V × V)) (job : Job V) (i : ℕ) : Counted Bool :=
  let key := keys.getD i (job.origin, job.origin)
  compareLERun d (.secant rev p (id key.1, id key.2))
    (.secant rev p (id job.origin, id job.contact))

private def wordHitTest (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (job : Job V) (v : V) : Counted Bool :=
  compareRun d (.intercept rev p (id job.origin, id job.contact) (id job.origin))
    (.intercept rev p (id job.origin, id job.contact) (id v))

def queryWord (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (ready : WordRayReady V) (job : Job V) : Counted (Option V) :=
  let rank := binaryWord (wordRankTest d rev p id ready.keys job) (ready.keys.size.log2 + 1) 0 ready.keys.size
  let answer := descendWord (wordHitTest d rev p id job) ready.table rank.out
  ⟨answer.out, rank.steps + answer.steps + 12⟩

theorem queryWord_steps (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (ready : WordRayReady V) (job : Job V) (height : ℕ)
    (hSize : ready.keys.size.log2 ≤ height) (hDepth : ready.table.depth ≤ height) :
    (queryWord d rev p id ready job).steps ≤ 2359400 * (height + 1) := by
  have hr := binaryWord_steps (wordRankTest d rev p id ready.keys job) 1179641
    (by intro i; exact compareLERun_steps _ _ _) (ready.keys.size.log2 + 1) 0 ready.keys.size
  have ht := descendWord_steps (wordHitTest d rev p id job) 1179640
    (by intro v; exact compareRun_steps _ _ _) ready.table
    (binaryWord (wordRankTest d rev p id ready.keys job) (ready.keys.size.log2 + 1) 0 ready.keys.size).out
  dsimp only [queryWord]
  omega

section QueryRealization

variable [LinearOrder V]
variable {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

theorem queryWord_refines (h : TerrainRealizes T d rev p id)
    {J : Finset V} (word : WordRayReady V) (real : RayRank.Prepared T J)
    (hTable : word.table.Matches real.table)
    (hKeys : word.keys.map (fun key => slope (T.pt key.1) (T.pt key.2)) = real.rootMarks)
    (job : Job V) :
    (queryWord d rev p id word job).out = (RayRank.query real (job.ray T)).out ∧
      (queryWord d rev p id word job).steps ≤ 1179664 * ((RayRank.query real (job.ray T)).steps + 1) := by
  have hSize : word.keys.size = real.rootMarks.size := by
    rw [← hKeys, Array.size_map]
  have hRead (i : ℕ) :
      slope (T.pt (word.keys.getD i (job.origin, job.origin)).1)
        (T.pt (word.keys.getD i (job.origin, job.origin)).2) = real.rootMarks.getD i 0 := by
    by_cases hi : i < word.keys.size
    · rw [← hKeys, ← Array.getElem_eq_getD (h := hi),
        ← Array.getElem_eq_getD (h := by rwa [Array.size_map]), Array.getElem_map]
    · have hj : real.rootMarks.size ≤ i := by omega
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hi),
        Array.getElem?_eq_none hj, slope]
  have hRank (i : ℕ) : (wordRankTest d rev p id word.keys job i).out = true ↔
      real.rootMarks.getD i 0 ≤ (job.ray T).slope := by
    simp only [wordRankTest, compareLERun_spec, secant_value h, hRead i]
    rfl
  have hHit : ∀ v, (wordHitTest d rev p id job v).out = true ↔ (job.ray T).Hits (T.pt v) :=
    compare_job h job
  let realRank := RayRank.probe real.rootMarks (job.ray T).slope
  let wordRank := binaryWord (wordRankTest d rev p id word.keys job) (word.keys.size.log2 + 1) 0 word.keys.size
  have hRankOut : wordRank.out = realRank.out := by
    simp only [wordRank, realRank, RayRank.probe, binaryWord_out _ _ _ hRank, hSize]
  have hRankSteps : wordRank.steps ≤ 1179653 * realRank.steps := by
    have hr := binaryWord_steps_ref _ _ _ 1179641 hRank
      (by intro i; exact compareLERun_steps _ _ _) (word.keys.size.log2 + 1) 0 word.keys.size
    simpa only [wordRank, realRank, RayRank.probe, ← hSize] using hr
  let realHit := descend T (job.ray T) real.table realRank.out
  let wordHit := descendWord (wordHitTest d rev p id job) word.table wordRank.out
  have hHitSteps : wordHit.steps ≤ 1179658 * realHit.visits := by
    simp only [wordHit, realHit, hRankOut]
    exact descendWord_steps_ref T _ _ 1179640 hHit
      (by intro v; exact compareRun_steps _ _ _) hTable _
  change wordHit.out = realHit.answer ∧ wordRank.steps + wordHit.steps + 12 ≤
    1179664 * (8 * realRank.steps + 24 * realHit.visits + 1)
  refine ⟨?_, by omega⟩
  simp only [wordHit, realHit, hRankOut, descendWord_out T _ _ hHit hTable]

theorem queryWord_out (h : TerrainRealizes T d rev p id)
    {J : Finset V} (word : WordRayReady V) (real : RayRank.Prepared T J)
    (hTable : word.table.Matches real.table)
    (hKeys : word.keys.map (fun key => slope (T.pt key.1) (T.pt key.2)) = real.rootMarks)
    (job : Job V) :
    (queryWord d rev p id word job).out = (RayRank.query real (job.ray T)).out :=
  (queryWord_refines h word real hTable hKeys job).1

end QueryRealization

end ConvexLean.EmptySparseWords
