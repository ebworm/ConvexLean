import ConvexLean.RaySearch
import ConvexLean.Cost
import Mathlib.Data.List.Forall2

/-! Ordered batching from Lemma 4.1. The per-block query interface separates
    the batch schedule from the subtree tables used to implement one query. -/
noncomputable section
namespace ConvexLean.RayBatch

open RaySearch (FirstIn)

variable {Q V : Type*} [LinearOrder V]

structure BlockOracle (hits : Q → V → Prop) where
  query : Q → Finset V → Option V
  found : ∀ {q b v}, query q b = some v → FirstIn b (hits q) v
  missed : ∀ {q b}, query q b = none → ∀ v ∈ b, ¬ hits q v

def vertices : List (Finset V) → Finset V
  | [] => ∅
  | b :: bs => b ∪ vertices bs

@[simp] theorem vertices_cons (b : Finset V) (bs : List (Finset V)) :
    vertices (b :: bs) = b ∪ vertices bs := rfl

theorem mem_vertices {bs : List (Finset V)} {v : V} :
    v ∈ vertices bs ↔ ∃ b ∈ bs, v ∈ b := by
  induction bs with
  | nil => simp [vertices]
  | cons b bs ih =>
    rw [vertices_cons, Finset.mem_union, ih]
    constructor
    · rintro (h | ⟨c, hc, hv⟩)
      · exact ⟨b, List.mem_cons_self .., h⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc, hv⟩
    · rintro ⟨c, hc, hv⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl hv
      · exact Or.inr ⟨c, hc, hv⟩

def Ordered (blocks : List (Finset V)) : Prop :=
  blocks.Pairwise (fun b c => ∀ x ∈ b, ∀ y ∈ c, x < y)

private theorem left_lt_later {b : Finset V} {bs : List (Finset V)}
    (h : Ordered (b :: bs)) {u v : V} (hu : u ∈ b) (hv : v ∈ vertices bs) : u < v := by
  obtain ⟨c, hc, hcv⟩ := mem_vertices.mp hv
  exact (List.pairwise_cons.mp h).1 c hc u hu v hcv

/-- Use a direct finite scan as a correctness reference for a block query. -/
def exactOracle (hits : Q → V → Prop) : BlockOracle hits := by
  classical
  let query (q : Q) (b : Finset V) : Option V :=
    if h : (b.filter (hits q)).Nonempty then some ((b.filter (hits q)).min' h) else none
  refine ⟨query, ?_, ?_⟩
  · intro q b v hq
    by_cases h : (b.filter (hits q)).Nonempty
    · have hv : (b.filter (hits q)).min' h = v := by simpa [query, h] using hq
      have hm := Finset.mem_filter.mp ((b.filter (hits q)).min'_mem h)
      rw [← hv]
      exact ⟨hm.1, hm.2, fun w hw hhit => (b.filter (hits q)).min'_le w
        (Finset.mem_filter.mpr ⟨hw, hhit⟩)⟩
    · simp [query, h] at hq
  · intro q b hq v hv hhit
    have h : (b.filter (hits q)).Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, hhit⟩⟩
    simp [query, h] at hq

structure Result (V : Type*) where
  answers : Option (List V)
  queries : ℕ

/-- A miss consumes only a block. A hit consumes only a ray and keeps the
    current block, allowing equal first-hit positions for successive rays. -/
def run {B : Type*} (query : Q → B → Option V) : List Q → List B → Result V
  | [], _ => ⟨some [], 0⟩
  | _ :: _, [] => ⟨none, 0⟩
  | q :: qs, b :: bs =>
    match query q b with
    | none =>
      let rest := run query (q :: qs) bs
      ⟨rest.answers, rest.queries + 1⟩
    | some v =>
      let rest := run query qs (b :: bs)
      ⟨rest.answers.map (v :: ·), rest.queries + 1⟩
termination_by qs bs => qs.length + bs.length
decreasing_by all_goals simp_wf <;> omega

def Matches (hits : Q → V → Prop) (bs : List (Finset V)) (qs : List Q) (vs : List V) : Prop :=
  List.Forall₂ (fun q v => FirstIn (vertices bs) (hits q) v) qs vs

private theorem matches_member {hits : Q → V → Prop} {bs : List (Finset V)}
    {qs : List Q} {vs : List V} (h : Matches hits bs qs vs) :
    ∀ v ∈ vs, v ∈ vertices bs := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro v hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hv.1
    · exact ih _ hm

private theorem matches_restrict {hits : Q → V → Prop} {b : Finset V} {bs : List (Finset V)}
    {qs : List Q} {vs : List V}
    (h : Matches hits (b :: bs) qs vs) (hMem : ∀ v ∈ vs, v ∈ vertices bs) :
    Matches hits bs qs vs := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hv hRest ih =>
    apply List.Forall₂.cons
    · exact ⟨hMem _ (List.mem_cons_self ..), hv.2.1,
        fun w hw hHit => hv.2.2 w (Finset.mem_union.mpr (Or.inr hw)) hHit⟩
    · exact ih (fun w hw => hMem w (List.mem_cons_of_mem _ hw))

/-- Under monotone global first hits, skipping a missed block loses no
    later answer; retaining the hit block permits repeated answers. -/
theorem run_correct {hits : Q → V → Prop} (oracle : BlockOracle hits)
    {qs : List Q} {bs : List (Finset V)} {vs : List V}
    (hOrdered : Ordered bs) (hMatches : Matches hits bs qs vs) (hMono : vs.Pairwise (· ≤ ·)) :
    (run oracle.query qs bs).answers = some vs := by
  induction qs generalizing bs vs with
  | nil => cases hMatches; simp [run]
  | cons q qs ih =>
    induction bs generalizing vs with
    | nil =>
      cases hMatches with
      | cons h _ => exact (Finset.notMem_empty _ h.1).elim
    | cons b bs ihBlocks =>
      cases hMatches with
      | @cons _ v _ vs hFirst hRest =>
        cases hQuery : oracle.query q b with
        | none =>
          have hv : v ∈ vertices bs := by
            rcases Finset.mem_union.mp hFirst.1 with hb | hbs
            · exact (oracle.missed hQuery v hb hFirst.2.1).elim
            · exact hbs
          have hRetain : ∀ w ∈ v :: vs, w ∈ vertices bs := by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hv
            · have hwAll := matches_member hRest w hw
              refine (Finset.mem_union.mp hwAll).resolve_left ?_
              intro hwb
              exact (left_lt_later hOrdered hwb hv).not_ge ((List.pairwise_cons.mp hMono).1 _ hw)
          have hRetained := matches_restrict (List.Forall₂.cons hFirst hRest) hRetain
          simpa only [run, hQuery] using ihBlocks (List.pairwise_cons.mp hOrdered).2 hRetained hMono
        | some z =>
          have hBlock := oracle.found hQuery
          have hvLe := hFirst.2.2 z (Finset.mem_union.mpr (Or.inl hBlock.1)) hBlock.2.1
          have hzLe : z ≤ v := by
            rcases Finset.mem_union.mp hFirst.1 with hvB | hvRest
            · exact hBlock.2.2 v hvB hFirst.2.1
            · exact (left_lt_later hOrdered hBlock.1 hvRest).le
          obtain rfl := hzLe.antisymm hvLe
          have hTail := ih hOrdered hRest (List.pairwise_cons.mp hMono).2
          simp only [run, hQuery, hTail, Option.map_some]

/-- A successful batch on m rays and K blocks needs at most m+K−1
    oracle calls. The last live block is retained on success. -/
theorem queries_le_of_success (query : Q → Finset V → Option V)
    {qs : List Q} {bs : List (Finset V)} {word : List V}
    (hSuccess : (run query qs bs).answers = some word) :
    (run query qs bs).queries ≤ qs.length + (bs.length - 1) := by
  induction qs generalizing bs word with
  | nil => simp [run]
  | cons q qs ih =>
    induction bs generalizing word with
    | nil => simp [run] at hSuccess
    | cons b bs ihBlocks =>
      cases hQuery : query q b with
      | none =>
        have hRest : (run query (q :: qs) bs).answers = some word := by
          simpa only [run, hQuery] using hSuccess
        have hb : bs ≠ [] := fun he => by simp [he, run] at hRest
        have hCost := ihBlocks hRest
        simp only [run, hQuery, List.length_cons] at hCost ⊢
        have hl := List.length_pos_of_ne_nil hb
        omega
      | some v =>
        have hMap : ((run query qs (b :: bs)).answers.map (v :: ·)) = some word := by
          simpa only [run, hQuery] using hSuccess
        obtain ⟨rest, hRest, _⟩ := Option.map_eq_some_iff.mp hMap
        have hCost := ih hRest
        simp only [run, hQuery, List.length_cons] at hCost ⊢
        omega

theorem successful_query_bound {hits : Q → V → Prop} (oracle : BlockOracle hits)
    {qs : List Q} {bs : List (Finset V)} {vs : List V}
    (hOrdered : Ordered bs) (hMatches : Matches hits bs qs vs) (hMono : vs.Pairwise (· ≤ ·))
    (hSize : bs.length ≤ qs.length) :
    (run oracle.query qs bs).queries ≤ 2 * qs.length - 1 := by
  have h := queries_le_of_success _ (run_correct oracle hOrdered hMatches hMono)
  omega

/-- The power-of-two choice in Lemma 4.1 uses at most as many blocks as
    queries, and strictly more than half as many blocks. -/
theorem dyadic_block_count (m : ℕ) (hm : 0 < m) :
    m / 2 < 2 ^ m.log2 ∧ 2 ^ m.log2 ≤ m := by
  refine ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr ?_, Nat.log2_self_le hm.ne'⟩
  simpa only [Nat.pow_succ] using (Nat.lt_log2_self (n := m))

theorem dyadic_subblock_depth_le (sExp m : ℕ) (hm : 0 < m) (hmS : m ≤ 2 ^ sExp) :
    sExp - m.log2 ≤ (2 ^ sExp / m).log2 + 1 := by
  by_cases hExp : m.log2 + 1 ≤ sExp
  · have hMon := Nat.div_le_div_left (a := 2 ^ sExp) (Nat.lt_log2_self (n := m)).le hm
    rw [Nat.pow_div hExp (by decide)] at hMon
    have hPos : 0 < 2 ^ sExp / m := Nat.div_pos hmS hm
    have hLog := (Nat.le_log2 hPos.ne').mpr hMon
    omega
  · omega

/-- Charge the actual probe selected by the schedule, with constant
    overhead for the loop state and emitted hit. -/
def charged {B : Type*} (probe : Q → B → Cost.Counted (Option V)) :
    List Q → List B → Cost.Counted (Option (List V))
  | [], _ => ⟨some [], 4⟩
  | _ :: _, [] => ⟨none, 4⟩
  | q :: qs, b :: bs =>
    let p := probe q b
    match p.out with
    | none =>
      let rest := charged probe (q :: qs) bs
      ⟨rest.out, rest.steps + p.steps + 8⟩
    | some v =>
      let rest := charged probe qs (b :: bs)
      ⟨rest.out.map (v :: ·), rest.steps + p.steps + 8⟩
termination_by qs bs => qs.length + bs.length
decreasing_by all_goals simp_wf <;> omega

theorem charged_spec {B : Type*} (probe : Q → B → Cost.Counted (Option V)) (limit : ℕ)
    (qs : List Q) (bs : List B)
    (hBudget : ∀ q ∈ qs, ∀ b ∈ bs, (probe q b).steps ≤ limit) :
    (charged probe qs bs).out = (run (fun q b => (probe q b).out) qs bs).answers ∧
    (charged probe qs bs).steps ≤ (limit + 8) * (run (fun q b => (probe q b).out) qs bs).queries + 4 := by
  induction qs generalizing bs with
  | nil => simp [charged, run]
  | cons q qs ih =>
    induction bs with
    | nil => simp [charged, run]
    | cons b bs ihBlocks =>
      have hProbe := hBudget q (List.mem_cons_self ..) b (List.mem_cons_self ..)
      cases hNow : (probe q b).out with
      | none =>
        obtain ⟨hOut, hSteps⟩ := ihBlocks (fun x hx c hc => hBudget x hx c (List.mem_cons_of_mem _ hc))
        simp only [charged, run, hNow, hOut, Nat.mul_add, Nat.mul_one]
        exact ⟨trivial, by omega⟩
      | some v =>
        obtain ⟨hOut, hSteps⟩ := ih (b :: bs) (fun x hx c hc => hBudget x (List.mem_cons_of_mem _ hx) c hc)
        simp only [charged, run, hNow, hOut, Nat.mul_add, Nat.mul_one]
        exact ⟨trivial, by omega⟩

theorem run_map_congr {B C : Type*} (project : B → C)
    (query : Q → B → Option V) (reference : Q → C → Option V) (qs : List Q) (bs : List B)
    (hAgree : ∀ q ∈ qs, ∀ b ∈ bs, query q b = reference q (project b)) :
    run query qs bs = run reference qs (bs.map project) := by
  induction qs generalizing bs with
  | nil => simp [run]
  | cons q qs ih =>
    induction bs with
    | nil => simp [run]
    | cons b bs ihBlocks =>
      have he := hAgree q (List.mem_cons_self ..) b (List.mem_cons_self ..)
      cases hNow : query q b with
      | none =>
        have hRest := ihBlocks (fun x hx c hc => hAgree x hx c (List.mem_cons_of_mem _ hc))
        have hRef : reference q (project b) = none := he.symm.trans hNow
        simp only [run, List.map_cons, hNow, hRef, hRest]
      | some v =>
        have hRest := ih (b :: bs) (fun x hx c hc => hAgree x (List.mem_cons_of_mem _ hx) c hc)
        have hRef : reference q (project b) = some v := he.symm.trans hNow
        simp only [run, List.map_cons, hNow, hRef, hRest]

theorem charged_on_prepared_correct_and_bound {B : Type*} (members : B → Finset V)
    {hits : Q → V → Prop} (probe : Q → B → Cost.Counted (Option V)) (oracle : BlockOracle hits)
    {qs : List Q} {bs : List B} {vs : List V} {limit : ℕ}
    (hOracle : ∀ q ∈ qs, ∀ b ∈ bs, (probe q b).out = oracle.query q (members b))
    (hOrdered : Ordered (bs.map members)) (hMatches : Matches hits (bs.map members) qs vs)
    (hMono : vs.Pairwise (· ≤ ·))
    (hBudget : ∀ q ∈ qs, ∀ b ∈ bs, (probe q b).steps ≤ limit) (hSize : bs.length ≤ qs.length) :
    (charged probe qs bs).out = some vs ∧
      (charged probe qs bs).steps ≤ (limit + 8) * (2 * qs.length - 1) + 4 := by
  obtain ⟨hOut, hCost⟩ := charged_spec probe limit qs bs hBudget
  rw [run_map_congr members _ oracle.query qs bs hOracle] at hOut hCost
  have hLen : (bs.map members).length ≤ qs.length := by simpa using hSize
  exact ⟨hOut.trans (run_correct oracle hOrdered hMatches hMono), hCost.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (successful_query_bound oracle hOrdered hMatches hMono hLen)) _)⟩

theorem charged_correct_and_bound {hits : Q → V → Prop}
    (probe : Q → Finset V → Cost.Counted (Option V)) (oracle : BlockOracle hits)
    (hOracle : ∀ q b, (probe q b).out = oracle.query q b)
    {qs : List Q} {bs : List (Finset V)} {vs : List V} {limit : ℕ}
    (hOrdered : Ordered bs) (hMatches : Matches hits bs qs vs) (hMono : vs.Pairwise (· ≤ ·))
    (hBudget : ∀ q ∈ qs, ∀ b ∈ bs, (probe q b).steps ≤ limit) (hSize : bs.length ≤ qs.length) :
    (charged probe qs bs).out = some vs ∧
      (charged probe qs bs).steps ≤ (limit + 8) * (2 * qs.length - 1) + 4 := by
  obtain ⟨hOut, hCost⟩ := charged_spec probe limit qs bs hBudget
  have he : (fun q b => (probe q b).out) = oracle.query := funext fun q => funext (hOracle q)
  rw [he] at hOut hCost
  exact ⟨hOut.trans (run_correct oracle hOrdered hMatches hMono), hCost.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (successful_query_bound oracle hOrdered hMatches hMono hSize)) _)⟩

end ConvexLean.RayBatch

