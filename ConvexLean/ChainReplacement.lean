import ConvexLean.Turns
import Init.Data.Vector.OfFn

/-! Exact-length increasing chains and the minimum-last-slope recurrence
    in Section 6.2. The direct layer computation enumerates predecessors.
    Its correctness also specifies the result required of the line sweep. -/
noncomputable section
namespace ConvexLean.ChainReplacement

open scoped List
open Directions (Rightward edgeSlope)
open Scan (Path)

variable {n : Nat}
abbrev Edge (n : Nat) := Scan.Edge (Fin n)

/-- The first-slope threshold of an initial mark is bottom. -/
abbrev Threshold := WithBot ℝ

def key (P : Input n) (e : Edge n) : Threshold := (edgeSlope P e : ℝ)

theorem key_lt_key {P : Input n} {e f : Edge n} :
    key P e < key P f ↔ edgeSlope P e < edgeSlope P f := by simp [key]

def lastSlope (P : Input n) (θ : Threshold) (es : List (Edge n)) : Threshold :=
  (es.getLast?.map (key P)).getD θ

@[simp] theorem lastSlope_nil (P : Input n) (θ : Threshold) : lastSlope P θ [] = θ := rfl

@[simp] theorem lastSlope_snoc (P : Input n) (θ : Threshold) (es : List (Edge n)) (e : Edge n) :
    lastSlope P θ (es ++ [e]) = key P e := by simp [lastSlope, List.getLast?_concat]

/-- An increasing chain has consecutive vertices, moves right, and its
    actual edge slopes are strictly increasing. -/
structure Increasing (P : Input n) (p q : Fin n) (es : List (Edge n)) : Prop where
  path : Path p q es
  rightward : ∀ e ∈ es, Rightward P e
  ordered : es.Pairwise fun e f => key P e < key P f

theorem Increasing.vertex_order {P : Input n} {p q : Fin n} {es : List (Edge n)}
    (h : Increasing P p q es) : XSorted P (p :: es.map Prod.snd) := by
  apply trail_xSorted
  rw [(path_trail h.path).1]
  exact h.rightward

theorem Increasing.vertex_ccw {P : Input n} {p q : Fin n} {es : List (Edge n)}
    (h : Increasing P p q es) : CCW P (p :: es.map Prod.snd) := by
  apply ccw_of_trail h.vertex_order
  rw [(path_trail h.path).1]
  exact h.ordered.imp fun hlt => key_lt_key.mp hlt

/-- `A` can restrict the recurrence to a window. The start and every
    destination of a path edge must belong to that same window. -/
structure Feasible (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold)
    (q : Fin n) (es : List (Edge n)) : Prop where
  chain : Increasing P p q es
  start_mem : p ∈ A
  destinations : ∀ e ∈ es, e.2 ∈ A
  above : ∀ e ∈ es, θ < key P e

theorem Feasible.nil {P : Input n} {A : Finset (Fin n)} {p : Fin n} {θ : Threshold}
    (hp : p ∈ A) : Feasible P A p θ p [] :=
  ⟨⟨Path.nil p, by simp, List.Pairwise.nil⟩, hp, by simp, by simp⟩

private theorem key_le_last {P : Input n} {θ : Threshold} {es : List (Edge n)}
    (h : es.Pairwise fun e f => key P e < key P f) : ∀ e ∈ es, key P e ≤ lastSlope P θ es := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es last _ =>
    intro e he
    rw [lastSlope_snoc]
    rcases List.mem_append.mp he with hm | hl
    · exact ((List.pairwise_append.mp h).2.2 e hm last (by simp)).le
    · cases List.mem_singleton.mp hl
      exact le_rfl

theorem Feasible.threshold_le_last {P : Input n} {A : Finset (Fin n)}
    {p q : Fin n} {θ : Threshold} {es : List (Edge n)} (h : Feasible P A p θ q es) :
    θ ≤ lastSlope P θ es := by
  cases he : es.getLast? with
  | none => simp [lastSlope, he]
  | some e => simpa [lastSlope, he] using (h.above e (List.mem_of_getLast? he)).le

theorem Feasible.key_le_last {P : Input n} {A : Finset (Fin n)} {p q : Fin n}
    {θ : Threshold} {es : List (Edge n)} (h : Feasible P A p θ q es) {e : Edge n} (he : e ∈ es) :
    key P e ≤ lastSlope P θ es := ChainReplacement.key_le_last h.chain.ordered e he

theorem Feasible.last_lt_of_append {P : Input n} {A : Finset (Fin n)} {p u q : Fin n}
    {θ : Threshold} {es : List (Edge n)} (h : Feasible P A p θ q (es ++ [(u, q)])) :
    lastSlope P θ es < key P (u, q) := by
  cases he : es.getLast? with
  | none => simpa [lastSlope, he] using h.above (u, q) (by simp)
  | some e =>
    have hlt := (List.pairwise_append.mp h.chain.ordered).2.2 e (List.mem_of_getLast? he) (u, q) (by simp)
    simpa [lastSlope, he] using hlt

theorem Feasible.snoc {P : Input n} {A : Finset (Fin n)} {p u q : Fin n}
    {θ : Threshold} {es : List (Edge n)} (h : Feasible P A p θ u es)
    (hq : q ∈ A) (hx : Rightward P (u, q)) (hs : lastSlope P θ es < key P (u, q)) :
    Feasible P A p θ q (es ++ [(u, q)]) := by
  refine ⟨⟨Path.take (e := (u, q)) h.chain.path, ?_, ?_⟩, h.start_mem, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.chain.rightward e he
    · cases List.mem_singleton.mp he
      exact hx
  · refine List.pairwise_append.mpr ⟨h.chain.ordered, List.pairwise_singleton _ _, ?_⟩
    intro e he f hf
    cases List.mem_singleton.mp hf
    exact (h.key_le_last he).trans_lt hs
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.destinations e he
    · cases List.mem_singleton.mp he
      exact hq
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h.above e he
    · cases List.mem_singleton.mp he
      exact h.threshold_le_last.trans_lt hs

theorem Feasible.snoc_iff {P : Input n} {A : Finset (Fin n)} {p u q : Fin n} {θ : Threshold}
    {es : List (Edge n)} : Feasible P A p θ q (es ++ [(u, q)]) ↔
      Feasible P A p θ u es ∧ q ∈ A ∧ Rightward P (u, q) ∧ lastSlope P θ es < key P (u, q) := by
  constructor
  · intro h
    refine ⟨⟨⟨(Path.snoc_iff.mp h.chain.path).2, ?_, (List.pairwise_append.mp h.chain.ordered).1⟩,
      h.start_mem, ?_, ?_⟩, h.destinations (u, q) (by simp), h.chain.rightward (u, q) (by simp),
        h.last_lt_of_append⟩
    · exact fun e he => h.chain.rightward e (List.mem_append_left _ he)
    · exact fun e he => h.destinations e (List.mem_append_left _ he)
    · exact fun e he => h.above e (List.mem_append_left _ he)
  · rintro ⟨h, hq, hx, hs⟩
    exact h.snoc hq hx hs

structure Entry (n : Nat) where
  last : Threshold
  prev : Option (Fin n)

abbrev Layer (n : Nat) := Vector (Option (Entry n)) n

def get (t : Layer n) (q : Fin n) : Option (Entry n) := t[q.val]'q.isLt

def initial (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) : Layer n :=
  Vector.ofFn fun q => if q = p ∧ p ∈ A then some ⟨θ, none⟩ else none

private theorem get_initial (A : Finset (Fin n)) (p q : Fin n) (θ : Threshold) :
    get (initial A p θ) q = if q = p ∧ p ∈ A then some ⟨θ, none⟩ else none := by
  simp [get, initial]

private def prefer (a b : Option (Entry n)) : Option (Entry n) :=
  match a, b with
  | none, b => b
  | some a, none => some a
  | some a, some b => if a.last ≤ b.last then some a else some b

private theorem prefer_from (a b : Option (Entry n)) : prefer a b = a ∨ prefer a b = b := by
  cases a with
  | none => exact Or.inr rfl
  | some a =>
    cases b with
    | none => exact Or.inl rfl
    | some b => by_cases h : a.last ≤ b.last <;> simp [prefer, h]

private theorem prefer_min (a b : Option (Entry n)) (c : Entry n) (h : a = some c ∨ b = some c) :
    ∃ w, prefer a b = some w ∧ w.last ≤ c.last := by
  rcases h with rfl | rfl
  · cases b with
    | none => exact ⟨c, rfl, le_rfl⟩
    | some b =>
      by_cases h : c.last ≤ b.last
      · exact ⟨c, by simp [prefer, h], le_rfl⟩
      · exact ⟨b, by simp [prefer, h], (lt_of_not_ge h).le⟩
  · cases a with
    | none => exact ⟨c, rfl, le_rfl⟩
    | some a =>
      by_cases h : a.last ≤ c.last
      · exact ⟨a, by simp [prefer, h], h⟩
      · exact ⟨c, by simp [prefer, h], le_rfl⟩

private def select : List (Option (Entry n)) → Option (Entry n)
  | [] => none
  | a :: as => prefer a (select as)

private theorem select_from (xs : List (Option (Entry n))) {c : Entry n} (h : select xs = some c) :
    some c ∈ xs := by
  induction xs with
  | nil => simp [select] at h
  | cons a as ih =>
    rcases prefer_from a (select as) with he | he
    · exact List.mem_cons.mpr (Or.inl (he.symm.trans h).symm)
    · exact List.mem_cons.mpr (Or.inr (ih (he.symm.trans h)))

private theorem select_min (xs : List (Option (Entry n))) {c : Entry n} (h : some c ∈ xs) :
    ∃ w, select xs = some w ∧ w.last ≤ c.last := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with he | he
    · exact prefer_min a (select as) c (Or.inl he.symm)
    · obtain ⟨w, hw, hle⟩ := ih he
      obtain ⟨v, hv, hmin⟩ := prefer_min a (select as) w (Or.inr hw)
      exact ⟨v, hv, hmin.trans hle⟩

def candidate (P : Input n) (A : Finset (Fin n)) (t : Layer n) (q u : Fin n) : Option (Entry n) :=
  (get t u).bind fun old =>
    if q ∈ A ∧ (P.pt u).1 < (P.pt q).1 ∧ old.last < key P (u, q) then
      some ⟨key P (u, q), some u⟩ else none

theorem candidate_iff (P : Input n) (A : Finset (Fin n)) (t : Layer n) (q u : Fin n) (c : Entry n) :
    candidate P A t q u = some c ↔ ∃ old, get t u = some old ∧ q ∈ A ∧
      Rightward P (u, q) ∧ old.last < key P (u, q) ∧ c = ⟨key P (u, q), some u⟩ := by
  cases he : get t u with
  | none => simp [candidate, he]
  | some old =>
    by_cases h : q ∈ A ∧ (P.pt u).1 < (P.pt q).1 ∧ old.last < key P (u, q)
    · simp [candidate, he, Rightward, h.1, h.2.1, h.2.2, eq_comm]
    · simp [candidate, he, Rightward, h]
      intro hq hx hs
      exact (h ⟨hq, hx, hs⟩).elim

def step (P : Input n) (A : Finset (Fin n)) (t : Layer n) : Layer n :=
  Vector.ofFn fun q => select ((List.finRange n).map (candidate P A t q))

private theorem get_step (P : Input n) (A : Finset (Fin n)) (t : Layer n) (q : Fin n) :
    get (step P A t) q = select ((List.finRange n).map (candidate P A t q)) := by simp [step, get]

theorem step_chosen {P : Input n} {A : Finset (Fin n)} {t : Layer n} {q : Fin n} {c : Entry n}
    (h : get (step P A t) q = some c) : ∃ u old, get t u = some old ∧ q ∈ A ∧
      Rightward P (u, q) ∧ old.last < key P (u, q) ∧ c = ⟨key P (u, q), some u⟩ := by
  rw [get_step] at h
  obtain ⟨u, _, hc⟩ := List.mem_map.mp (select_from _ h)
  obtain ⟨old, hold⟩ := (candidate_iff _ _ _ _ _ _).mp hc
  exact ⟨u, old, hold⟩

theorem step_min {P : Input n} {A : Finset (Fin n)} {t : Layer n} {q u : Fin n}
    {old : Entry n} (hold : get t u = some old) (hq : q ∈ A)
    (hx : Rightward P (u, q)) (hs : old.last < key P (u, q)) :
    ∃ c, get (step P A t) q = some c ∧ c.last ≤ key P (u, q) := by
  rw [get_step]
  have hc := (candidate_iff P A t q u ⟨key P (u, q), some u⟩).mpr ⟨old, hold, hq, hx, hs, rfl⟩
  exact select_min _ (List.mem_map.mpr ⟨u, List.mem_finRange u, hc⟩)

/-- The previous layers are kept in reverse order for backtracking. -/
def history (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) :
    Nat → Layer n × List (Layer n)
  | 0 => (initial A p θ, [])
  | l + 1 =>
    let (t, past) := history P A p θ l
    (step P A t, t :: past)

def layer (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) : Layer n :=
  (history P A p θ l).1

@[simp] theorem layer_zero (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) :
    layer P A p θ 0 = initial A p θ := rfl

@[simp] theorem layer_succ (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) :
    layer P A p θ (l + 1) = step P A (layer P A p θ l) := by simp [layer, history]

/-- Every reported minimum has a feasible witness of exactly that layer's
    length, and no other feasible chain ends with a smaller slope. -/
theorem layer_spec (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) :
    ∀ q,
      (∀ c, get (layer P A p θ l) q = some c → ∃ es,
        es.length = l ∧ Feasible P A p θ q es ∧ lastSlope P θ es = c.last) ∧
      (∀ es, es.length = l → Feasible P A p θ q es → ∃ c,
        get (layer P A p θ l) q = some c ∧ c.last ≤ lastSlope P θ es) := by
  induction l with
  | zero =>
    intro q
    rw [layer_zero, get_initial]
    constructor
    · intro c hc
      by_cases h : q = p ∧ p ∈ A
      · have he : c = ⟨θ, none⟩ := (Option.some.inj (by simpa [h] using hc)).symm
        subst c
        obtain rfl := h.1
        exact ⟨[], rfl, Feasible.nil h.2, rfl⟩
      · simp [h] at hc
    · intro es hl he
      have hz := List.length_eq_zero_iff.mp hl
      subst es
      have hq := Path.nil_iff.mp he.chain.path
      exact ⟨⟨θ, none⟩, by simp [hq, he.start_mem], le_rfl⟩
  | succ l ih =>
    intro q
    rw [layer_succ]
    constructor
    · intro c hc
      obtain ⟨u, old, hget, hq, hx, hs, rfl⟩ := step_chosen hc
      obtain ⟨es, hlen, hw, hlast⟩ := (ih u).1 old hget
      exact ⟨es ++ [(u, q)], by simp [hlen], hw.snoc hq hx (by rwa [hlast]), by simp⟩
    · intro es
      induction es using List.reverseRecOn with
      | nil => simp
      | append_singleton es e _ =>
        intro hl hw
        obtain ⟨hq, _⟩ := Path.snoc_iff.mp hw.chain.path
        subst q
        obtain ⟨u, q⟩ := e
        have hlen : es.length = l := by simpa using hl
        obtain ⟨hp, hq, hx, hs⟩ := Feasible.snoc_iff.mp hw
        obtain ⟨old, hold, hmin⟩ := (ih u).2 es hlen hp
        simpa using step_min hold hq hx (hmin.trans_lt hs)

theorem layer_none_iff (P : Input n) (A : Finset (Fin n)) (p q : Fin n) (θ : Threshold) (l : Nat) :
    get (layer P A p θ l) q = none ↔ ¬ ∃ es, es.length = l ∧ Feasible P A p θ q es := by
  constructor
  · intro hnone ⟨es, hl, hf⟩
    obtain ⟨c, hc, _⟩ := (layer_spec P A p θ l q).2 es hl hf
    rw [hnone] at hc
    cases hc
  · intro hnone
    cases hc : get (layer P A p θ l) q with
    | none => rfl
    | some c =>
      obtain ⟨es, hl, hf, _⟩ := (layer_spec P A p θ l q).1 c hc
      exact (hnone ⟨es, hl, hf⟩).elim

def recoverFrom (p : Fin n) : Layer n → List (Layer n) → Fin n → List (Edge n) →
    Option (List (Edge n))
  | t, [], q, acc => if q = p then (get t q).map fun _ => acc else none
  | t, before :: past, q, acc => do
    let c ← get t q
    let u ← c.prev
    recoverFrom p before past u ((u, q) :: acc)

/-- The stored predecessors refer to preceding layers. Traverse those
    layers once, prepending each recovered edge to the output accumulator. -/
def reconstruct (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) (q : Fin n) :
    Option (List (Edge n)) :=
  let (t, past) := history P A p θ l
  recoverFrom p t past q []

theorem reconstruct_spec (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat)
    (q : Fin n) (c : Entry n) (hc : get (layer P A p θ l) q = some c) :
    ∃ es, reconstruct P A p θ l q = some es ∧ es.length = l ∧
      Feasible P A p θ q es ∧ lastSlope P θ es = c.last := by
  have aux (l : Nat) (q : Fin n) (c : Entry n) (hc : get (layer P A p θ l) q = some c) :
      ∃ es, es.length = l ∧ Feasible P A p θ q es ∧ lastSlope P θ es = c.last ∧
        ∀ acc, recoverFrom p (layer P A p θ l) (history P A p θ l).2 q acc = some (es ++ acc) := by
    induction l generalizing q c with
    | zero =>
      obtain ⟨es, hl, hw, hlast⟩ := (layer_spec P A p θ 0 q).1 c hc
      have hempty := List.length_eq_zero_iff.mp hl
      subst es
      have hq := Path.nil_iff.mp hw.chain.path
      refine ⟨[], rfl, hw, hlast, ?_⟩
      intro acc
      change recoverFrom p (layer P A p θ 0) [] q acc = some acc
      rw [recoverFrom, if_pos hq, hc]
      rfl
    | succ l ih =>
      have hentry : get (step P A (layer P A p θ l)) q = some c := by simpa using hc
      obtain ⟨u, old, hget, hq, hx, hs, rfl⟩ := step_chosen hentry
      obtain ⟨es, hl, hw, hlast, htrace⟩ := ih u old hget
      refine ⟨es ++ [(u, q)], by simp [hl], hw.snoc hq hx (by rwa [hlast]), by simp, ?_⟩
      intro acc
      have hPast : (history P A p θ (l + 1)).2 = layer P A p θ l :: (history P A p θ l).2 := by
        simp [history, layer]
      rw [hPast, recoverFrom, hc]
      change recoverFrom p (layer P A p θ l) (history P A p θ l).2 u ((u, q) :: acc) = _
      simpa only [List.append_assoc, List.singleton_append] using htrace ((u, q) :: acc)
  obtain ⟨es, hl, hw, hlast, hr⟩ := aux l q c hc
  refine ⟨es, ?_, hl, hw, hlast⟩
  simpa [reconstruct, layer] using hr []

theorem Increasing.interior_bounds {P : Input n} {p q z : Fin n} {es : List (Edge n)}
    (h : Increasing P p q es) (hz : z ∈ es.map Prod.snd) (hne : z ≠ q) :
    (P.pt p).1 < (P.pt z).1 ∧ (P.pt z).1 < (P.pt q).1 := by
  have he : es ≠ [] := by rintro rfl; simp at hz
  have hsort := h.vertex_order
  obtain ⟨middle, rfl⟩ := path_middle h.path he
  simp only [trail_destinations] at hz hsort
  exact hsort.interior (List.mem_append.mp hz |>.resolve_right fun hs => hne (List.mem_singleton.mp hs))

/-- An initial mark uses bottom, so an incoming edge cannot satisfy the
    first clause. For a finite mark the two clauses are the strict neighboring
    slope conditions of the paper. -/
def Hit (P : Input n) (θ : Threshold) (pre old : List (Edge n)) : Prop :=
  (∀ e, pre.getLast? = some e → key P e < θ) ∧
    ∃ e, old.head? = some e ∧ θ < key P e

private theorem before_mark {P : Input n} {θ : Threshold} {pre : List (Edge n)}
    (hOrdered : pre.Pairwise fun e f => key P e < key P f)
    (hMark : ∀ e, pre.getLast? = some e → key P e < θ) (e : Edge n) (he : e ∈ pre) :
    key P e < θ := by
  let last := pre.getLast (List.ne_nil_of_mem he)
  have hl : pre.getLast? = some last := List.getLast?_eq_some_getLast _
  have hm : lastSlope P θ pre < θ := by simpa [lastSlope, hl] using hMark last hl
  exact (key_le_last hOrdered e he).trans_lt hm

private theorem after_mark {P : Input n} {θ : Threshold} {es : List (Edge n)}
    (hOrdered : es.Pairwise fun e f => key P e < key P f)
    (hMark : ∃ e, es.head? = some e ∧ θ < key P e) (e : Edge n) (he : e ∈ es) :
    θ < key P e := by
  obtain ⟨f, hf, hlt⟩ := hMark
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hf
  rcases List.mem_cons.mp he with rfl | hm
  · exact hlt
  · exact hlt.trans ((List.pairwise_cons.mp hOrdered).1 e hm)

theorem join_replacement {P : Input n} {A : Finset (Fin n)} {a p q b : Fin n}
    {θ : Threshold} {pre old post new : List (Edge n)}
    (whole : Increasing P a b ((pre ++ old) ++ post))
    (hPre : Path a p pre) (hPost : Path q b post)
    (hit : Hit P θ pre old) (hNew : Feasible P A p θ q new)
    (hMin : lastSlope P θ new ≤ lastSlope P θ old) :
    Increasing P a b ((pre ++ new) ++ post) := by
  have hp : Path a q (pre ++ new) := Path.append_iff.mpr ⟨p, hPre, hNew.chain.path⟩
  obtain ⟨hPreOld, hPostOrd, hAlong⟩ := List.pairwise_append.mp whole.ordered
  have hPreOrd := (List.pairwise_append.mp hPreOld).1
  refine ⟨Path.append_iff.mpr ⟨q, hp, hPost⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact whole.rightward e (List.mem_append_left _ (List.mem_append_left _ he))
      · exact hNew.chain.rightward e he
    · exact whole.rightward e (List.mem_append_right _ he)
  · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hPreOrd, hNew.chain.ordered, ?_⟩,
      hPostOrd, ?_⟩
    · intro e he f hf
      exact (before_mark hPreOrd hit.1 e he).trans (hNew.above f hf)
    · intro e he f hf
      rcases List.mem_append.mp he with he | he
      · exact hAlong e (List.mem_append_left _ he) f hf
      · obtain ⟨first, hfirst, _⟩ := hit.2
        have hne : old ≠ [] := by rintro rfl; cases hfirst
        have hl : old.getLast? = some (old.getLast hne) := List.getLast?_eq_some_getLast _
        have hlast : lastSlope P θ old < key P f := by
          simpa [lastSlope, hl] using hAlong _ (List.mem_append_right _ (List.getLast_mem hne)) f hf
        exact ((hNew.key_le_last he).trans hMin).trans_lt hlast

theorem feasible_of_hit {P : Input n} {A : Finset (Fin n)} {a p q b : Fin n}
    {θ : Threshold} {pre old post : List (Edge n)} (whole : Increasing P a b ((pre ++ old) ++ post))
    (hOld : Path p q old) (hp : p ∈ A) (hAllowed : ∀ e ∈ old, e.2 ∈ A) (hit : Hit P θ pre old) :
    Feasible P A p θ q old := by
  have holdOrd := (List.pairwise_append.mp (List.pairwise_append.mp whole.ordered).1).2.1
  exact ⟨⟨hOld, fun e he => whole.rightward e (List.mem_append_left _ (List.mem_append_right _ he)), holdOrd⟩,
    hp, hAllowed, after_mark holdOrd hit.2⟩

/-- Lemma 6.4. The original window can be restricted to a subset containing
    the old segment. The chosen new segment uses that subset and fits both
    retained pieces, with the same endpoints and total number of edges. -/
theorem replace_at_mark {P : Input n} {A : Finset (Fin n)} {a p q b : Fin n}
    {θ : Threshold} {pre old post : List (Edge n)}
    (whole : Increasing P a b ((pre ++ old) ++ post))
    (hPre : Path a p pre) (hOld : Path p q old) (hPost : Path q b post)
    (hp : p ∈ A) (hAllowed : ∀ e ∈ old, e.2 ∈ A) (hit : Hit P θ pre old) :
    ∃ new, reconstruct P A p θ old.length q = some new ∧ new.length = old.length ∧
      Feasible P A p θ q new ∧ Increasing P a b ((pre ++ new) ++ post) ∧
        ((pre ++ new) ++ post).length = ((pre ++ old) ++ post).length := by
  have hold := feasible_of_hit whole hOld hp hAllowed hit
  obtain ⟨chosen, hc, hmin⟩ := (layer_spec P A p θ old.length q).2 old rfl hold
  obtain ⟨new, hnew, hlen, hf, hlast⟩ := reconstruct_spec P A p θ old.length q chosen hc
  have hJoined := join_replacement whole hPre hPost hit hf (hlast ▸ hmin)
  exact ⟨new, hnew, hlen, hf, hJoined, by simp [hlen]⟩

/-- The zero-layer scan only needs the one possible predecessor `p`. -/
def firstLayer (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) : Layer n :=
  let base := initial A p θ
  Vector.ofFn fun q => candidate P A base q p

theorem firstLayer_correct (P : Input n) (A : Finset (Fin n)) (p q : Fin n) (θ : Threshold) :
    get (firstLayer P A p θ) q = get (layer P A p θ 1) q := by
  rw [show (1 : Nat) = 0 + 1 from rfl, layer_succ, layer_zero]
  have he : get (firstLayer P A p θ) q = candidate P A (initial A p θ) q p := by
    simp [firstLayer, get]
  rw [he]
  cases ht : get (step P A (initial A p θ)) q with
  | none =>
    cases hc : candidate P A (initial A p θ) q p with
    | none => rfl
    | some c =>
      obtain ⟨old, ho, hq, hx, hs, _⟩ := (candidate_iff _ _ _ _ _ _).mp hc
      obtain ⟨out, hOut, _⟩ := step_min ho hq hx hs
      rw [ht] at hOut
      cases hOut
  | some c =>
    obtain ⟨u, old, hold, hq, hx, hs, hc⟩ := step_chosen ht
    have hu : u = p := by
      by_contra hn
      simp [get_initial, hn] at hold
    subst u
    exact (candidate_iff _ _ _ _ _ _).mpr ⟨old, hold, hq, hx, hs, hc⟩

/-- Strict activation of the target in a positive layer. Deleting `u`
    from a witness extended by `u → q` leaves a chain of the old length.
    Its replacement chord has slope strictly below that of `u → q`. -/
theorem target_activated {P : Input n} {A : Finset (Fin n)} {p u q : Fin n} {θ : Threshold}
    {l : Nat} (hl : 0 < l) {old : Entry n} (hold : get (layer P A p θ l) u = some old)
    (hq : q ∈ A) (hx : Rightward P (u, q)) (hs : old.last < key P (u, q)) :
    ∃ target, get (layer P A p θ l) q = some target ∧ target.last < key P (u, q) := by
  obtain ⟨es, hlen, hfe, hlast⟩ := (layer_spec P A p θ l u).1 old hold
  cases es using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton es e =>
    have he := (Path.snoc_iff.mp hfe.chain.path).1
    subst u
    obtain ⟨v, u⟩ := e
    obtain ⟨hpre, _, hx', hs'⟩ := Feasible.snoc_iff.mp hfe
    have hOldKey : key P (v, u) = old.last := by simpa using hlast
    have hSlopes := slope_between hx' hx (key_lt_key.mp (hOldKey ▸ hs))
    have hX : Rightward P (v, q) := hx'.trans hx
    have hlo : key P (v, u) < key P (v, q) := key_lt_key.mpr hSlopes.1
    have hhi : key P (v, q) < key P (u, q) := key_lt_key.mpr hSlopes.2
    have hchord := hpre.snoc hq hX (hs'.trans hlo)
    have hlen' : (es ++ [(v, q)]).length = l := by simpa using hlen
    obtain ⟨target, ht, hmin⟩ := (layer_spec P A p θ l q).2 _ hlen' hchord
    rw [lastSlope_snoc] at hmin
    exact ⟨target, ht, hmin.trans_lt hhi⟩

/-- A predecessor which removed `u` at a strictly earlier meeting also
    yields a strictly better candidate for every later target to its right.
    This comparison uses the old layer and survives removal of that predecessor. -/
theorem removed_tail_dominated {P : Input n} {v u q : Fin n} {a : Threshold}
    (hvu : Rightward P (v, u)) (huq : Rightward P (u, q))
    (hActive : a < key P (v, u)) (hTimes : key P (v, u) < key P (u, q)) :
    Rightward P (v, q) ∧ a < key P (v, q) ∧ key P (v, q) < key P (u, q) := by
  have h := slope_between hvu huq (key_lt_key.mp hTimes)
  exact ⟨hvu.trans huq, hActive.trans (key_lt_key.mpr h.1), key_lt_key.mpr h.2⟩

def lineAt (P : Input n) (u : Fin n) (time : ℝ) : ℝ := (P.pt u).2 - time * (P.pt u).1

/-- Difference of the dual heights, in the same real arithmetic used by the
    event comparator. The sign flips only at the pair slope. -/
theorem line_sub {P : Input n} {u q : Fin n} (hx : Rightward P (u, q)) (time : ℝ) :
    lineAt P q time - lineAt P u time =
      (edgeSlope P (u, q) - time) * ((P.pt q).1 - (P.pt u).1) := by
  change (P.pt u).1 < (P.pt q).1 at hx
  unfold lineAt edgeSlope
  calc
    _ = (P.pt q).2 - (P.pt u).2 - time * ((P.pt q).1 - (P.pt u).1) := by ring
    _ = _ := by rw [← slope_mul_dx hx.ne']; ring

theorem meeting_iff {P : Input n} {u q : Fin n} {time : ℝ} (hx : Rightward P (u, q)) :
    lineAt P u time = lineAt P q time ↔ edgeSlope P (u, q) = time := by
  have hd := line_sub hx time
  have hpos : 0 < (P.pt q).1 - (P.pt u).1 := sub_pos.mpr hx
  constructor
  · intro h
    rw [h, sub_self] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right hpos.ne')
  · intro h
    rw [h, sub_self, zero_mul] at hd
    exact (sub_eq_zero.mp hd).symm

theorem lower_before_meeting {P : Input n} {u q : Fin n} {time : ℝ}
    (hx : Rightward P (u, q)) (htime : time < edgeSlope P (u, q)) : lineAt P u time < lineAt P q time := by
  apply sub_pos.mp
  rw [line_sub hx time]
  exact mul_pos (sub_pos.mpr htime) (sub_pos.mpr hx)

theorem higher_after_meeting {P : Input n} {u q : Fin n} {time : ℝ}
    (hx : Rightward P (u, q)) (htime : edgeSlope P (u, q) < time) : lineAt P q time < lineAt P u time := by
  apply sub_neg.mp
  rw [line_sub hx time]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr htime) (sub_pos.mpr hx)

end ConvexLean.ChainReplacement
