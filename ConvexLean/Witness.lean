import ConvexLean.Scan
import Init.Data.Vector.Lemmas
import Lean.Elab.Tactic.Omega

/-! The vertex table contains record numbers and cached lengths. Each new
    record owns an immutable parent number in the append-only pool. -/
namespace ConvexLean.Witness

open Scan (Edge)

variable {n : Nat}

structure Slot where
  id : Nat
  length : Nat

structure Record (n : Nat) where
  vertex : Fin n
  length : Nat
  parent : Option (Nat × Fin n)
  group : Nat

structure State (n : Nat) where
  slots : Vector (Option Slot) n
  pool : Array (Record n)

def State.get (s : State n) (v : Fin n) : Option Slot := s.slots[v.val]'v.isLt

def State.score (s : State n) : Scan.Table (Fin n) :=
  fun v => (s.get v).map Slot.length

def initial (p : Fin n) (capacity : Nat) : State n :=
  { slots := (Vector.replicate n none).set p.val (some ⟨0, 0⟩) p.isLt
    pool := (Array.emptyWithCapacity capacity).push ⟨p, 0, none, 0⟩ }

def append (s : State n) (g : Nat) (e : Edge (Fin n)) (src : Slot) : State n :=
  let len := src.length + 1
  { slots := s.slots.set e.2.val (some ⟨s.pool.size, len⟩) e.2.isLt
    pool := s.pool.push ⟨e.2, len, some (src.id, e.1), g⟩ }

def relax (g : Nat) (e : Edge (Fin n)) (s : State n) : State n :=
  match s.get e.1 with
  | none => s
  | some src =>
    match s.get e.2 with
    | none => append s g e src
    | some dst => if src.length + 1 ≤ dst.length then s else append s g e src

def block (g : Nat) (s : State n) (es : List (Edge (Fin n))) : State n :=
  es.foldr (relax g) s

/-- The group counter is kept alongside the live state during the fold. -/
def sweep (start : Nat × State n) (bs : List (List (Edge (Fin n)))) : Nat × State n :=
  bs.foldl (fun (g, s) b => (g + 1, block (g + 1) s b)) start

def run (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n)))) : State n :=
  (sweep (0, initial p capacity) bs).2

/-- Follow parent links, prepending each edge to an accumulator. A fuel
    failure is observable for arbitrary states, but excluded for scan states. -/
def recover (pool : Array (Record n)) : Nat → Nat → List (Edge (Fin n)) →
    Option (List (Edge (Fin n)))
  | 0, _, _ => none
  | fuel + 1, id, acc =>
    match pool[id]? with
    | none => none
    | some r =>
      match r.parent with
      | none => some acc
      | some (prev, u) => recover pool fuel prev ((u, r.vertex) :: acc)

def State.path (s : State n) (v : Fin n) : Option (List (Edge (Fin n))) :=
  (s.get v).bind fun slot => recover s.pool (slot.length + 1) slot.id []

@[simp] theorem get_initial (p v : Fin n) (capacity : Nat) :
    (initial p capacity).get v = if v = p then some ⟨0, 0⟩ else none := by
  by_cases h : v = p
  · subst v
    simp [initial, State.get]
  · have hi : p.val ≠ v.val := fun he => h (Fin.ext he.symm)
    simp [initial, State.get, Vector.getElem_set_ne _ _ hi, h]

@[simp] theorem score_initial (p : Fin n) (capacity : Nat) :
    (initial p capacity).score = Scan.initial p := by
  funext v
  by_cases h : v = p <;> simp [State.score, Scan.initial, h]

@[simp] theorem get_append (s : State n) (g : Nat) (e : Edge (Fin n)) (src : Slot) (v : Fin n) :
    (append s g e src).get v =
      if v = e.2 then some ⟨s.pool.size, src.length + 1⟩ else s.get v := by
  by_cases h : v = e.2
  · subst v
    simp [append, State.get]
  · have hi : e.2.val ≠ v.val := fun he => h (Fin.ext he.symm)
    simp [append, State.get, Vector.getElem_set_ne _ _ hi, h]

theorem get_relax_ne (g : Nat) (e : Edge (Fin n)) (s : State n) (v : Fin n) (h : v ≠ e.2) :
    (relax g e s).get v = s.get v := by
  cases hs : s.get e.1 with
  | none => simp [relax, hs]
  | some src =>
    cases hd : s.get e.2 with
    | none => simp [relax, hs, hd, h]
    | some dst =>
      by_cases hc : src.length + 1 ≤ dst.length <;> simp [relax, hs, hd, hc, h]

theorem score_relax (g : Nat) (e : Edge (Fin n)) (s : State n) :
    (relax g e s).score = Scan.relax s.score s.score e := by
  funext v
  by_cases hv : v = e.2
  · subst v
    cases hs : s.get e.1 with
    | none => cases hd : s.get e.2 <;> simp [relax, Scan.relax, State.score, hs, hd, Scan.better]
    | some src =>
      cases hd : s.get e.2 with
      | none => simp [relax, Scan.relax, State.score, hs, hd, Scan.better, Nat.succ_eq_add_one]
      | some dst =>
        by_cases hc : src.length + 1 ≤ dst.length
        · simp [relax, Scan.relax, State.score, hs, hd, hc, Scan.better,
            Nat.succ_eq_add_one, Nat.max_eq_left hc]
        · simp [relax, Scan.relax, State.score, hs, hd, hc, Scan.better,
            Nat.succ_eq_add_one, Nat.max_eq_right (Nat.le_of_not_ge hc)]
  · simp [Scan.relax, State.score, hv, get_relax_ne g e s v hv]

theorem score_block (g : Nat) (s : State n) (es : List (Edge (Fin n))) :
    (block g s es).score = Scan.inPlace s.score es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (relax g e (block g s es)).score = _
    rw [score_relax, ih]
    rfl

theorem score_sweep (bs : List (List (Edge (Fin n)))) (g : Nat) (s : State n) :
    (sweep (g, s) bs).2.score = bs.foldl Scan.inPlace s.score := by
  induction bs generalizing g s with
  | nil => rfl
  | cons b bs ih =>
    change (sweep (g + 1, block (g + 1) s b) bs).2.score = _
    rw [ih, score_block]
    rfl

theorem score_run (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n)))) :
    (run p capacity bs).score = Scan.run p bs := by
  unfold run Scan.run
  rw [score_sweep, score_initial]

theorem pool_relax_le (g : Nat) (e : Edge (Fin n)) (s : State n) :
    (relax g e s).pool.size ≤ s.pool.size + 1 := by
  cases hs : s.get e.1 with
  | none => simp [relax, hs]
  | some src =>
    cases hd : s.get e.2 with
    | none => simp [relax, hs, hd, append]
    | some dst =>
      by_cases hc : src.length + 1 ≤ dst.length <;> simp [relax, hs, hd, hc, append]

theorem pool_block_le (g : Nat) (s : State n) (es : List (Edge (Fin n))) :
    (block g s es).pool.size ≤ s.pool.size + es.length := by
  induction es with
  | nil => simp [block]
  | cons e es ih =>
    exact Nat.le_trans (pool_relax_le g e (block g s es)) (Nat.add_le_add_right ih 1)

theorem pool_sweep_le (bs : List (List (Edge (Fin n)))) (g : Nat) (s : State n) :
    (sweep (g, s) bs).2.pool.size ≤ s.pool.size + (bs.map List.length).sum := by
  induction bs generalizing g s with
  | nil => simp [sweep]
  | cons b bs ih =>
    change (sweep (g + 1, block (g + 1) s b) bs).2.pool.size ≤ _
    calc
      _ ≤ (block (g + 1) s b).pool.size + (bs.map List.length).sum := ih _ _
      _ ≤ (s.pool.size + b.length) + (bs.map List.length).sum :=
        Nat.add_le_add_right (pool_block_le _ _ _) _
      _ = _ := by simp [Nat.add_assoc]

theorem pool_run_le (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n)))) :
    (run p capacity bs).pool.size ≤ 1 + (bs.map List.length).sum := by
  simpa [run, initial] using (pool_sweep_le bs 0 (initial p capacity))

/-- Previously written record numbers still denote the same records. -/
def Preserves (xs ys : Array (Record n)) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃r : Record n⦄, xs[i]? = some r → ys[i]? = some r

private theorem preserves_push (xs : Array (Record n)) (r : Record n) :
    Preserves xs (xs.push r) := by
  intro i old h
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.getElem?_push_lt hi, he]

theorem relax_cases (g : Nat) (e : Edge (Fin n)) (s : State n) :
    relax g e s = s ∨ ∃ src, s.get e.1 = some src ∧ relax g e s = append s g e src := by
  cases hs : s.get e.1 with
  | none => exact Or.inl (by simp [relax, hs])
  | some src =>
    cases hd : s.get e.2 with
    | none => exact Or.inr ⟨src, rfl, by simp [relax, hs, hd]⟩
    | some dst =>
      by_cases hc : src.length + 1 ≤ dst.length
      · exact Or.inl (by simp [relax, hs, hd, hc])
      · exact Or.inr ⟨src, rfl, by simp [relax, hs, hd, hc]⟩

theorem preserves_relax (g : Nat) (e : Edge (Fin n)) (s : State n) :
    Preserves s.pool (relax g e s).pool := by
  rcases relax_cases g e s with hr | ⟨src, _, hr⟩
  · rw [hr]
    intro i r h
    exact h
  · rw [hr]
    exact preserves_push _ _

theorem preserves_block (g : Nat) (s : State n) (es : List (Edge (Fin n))) :
    Preserves s.pool (block g s es).pool := by
  induction es with
  | nil =>
    intro i r h
    exact h
  | cons e es ih =>
    intro i r h
    exact preserves_relax g e (block g s es) (ih h)

theorem get_block_ne (g : Nat) (s : State n) (es : List (Edge (Fin n))) (v : Fin n)
    (h : ∀ e ∈ es, v ≠ e.2) : (block g s es).get v = s.get v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (relax g e (block g s es)).get v = _
    rw [get_relax_ne _ _ _ _ (h e (List.mem_cons_self ..))]
    exact ih fun f hf => h f (List.mem_cons_of_mem _ hf)

/-- A certificate for an immutable record. Its constructors advance across
    consecutive blocks. A parent is certified before processing the block
    that writes its child, and its record number is strictly smaller. -/
inductive Trace (p : Fin n) (pool : Array (Record n)) :
    List (List (Edge (Fin n))) → Nat → Record n → Prop
  | root (h : pool[0]? = some ⟨p, 0, none, 0⟩) : Trace p pool [] 0 ⟨p, 0, none, 0⟩
  | skip : Trace p pool bs i r → Trace p pool (bs ++ [b]) i r
  | take (h : Trace p pool bs parent src) (hi : parent < i) (he : (src.vertex, v) ∈ b)
      (hr : pool[i]? = some ⟨v, src.length + 1, some (parent, src.vertex), bs.length + 1⟩) :
      Trace p pool (bs ++ [b]) i ⟨v, src.length + 1, some (parent, src.vertex), bs.length + 1⟩

theorem Trace.lookup {p : Fin n} {pool : Array (Record n)}
    {bs : List (List (Edge (Fin n)))} {i : Nat} {r : Record n} (h : Trace p pool bs i r) :
    pool[i]? = some r := by
  induction h with
  | root h => exact h
  | skip _ ih => exact ih
  | take _ _ _ h _ => exact h

theorem Trace.group_le {p : Fin n} {pool : Array (Record n)}
    {bs : List (List (Edge (Fin n)))} {i : Nat} {r : Record n} (h : Trace p pool bs i r) :
    r.group ≤ bs.length := by
  induction h with
  | root _ => exact Nat.le_refl _
  | skip _ ih => simpa using Nat.le_succ_of_le ih
  | take _ _ _ _ _ => simp

theorem Trace.parent_earlier {p : Fin n} {pool : Array (Record n)}
    {bs : List (List (Edge (Fin n)))} {i : Nat} {r : Record n} (h : Trace p pool bs i r)
    {j : Nat} {u : Fin n} (hj : r.parent = some (j, u)) :
    j < i ∧ ∃ parent, pool[j]? = some parent ∧ parent.group < r.group := by
  induction h with
  | root _ => simp at hj
  | skip _ ih => exact ih hj
  | take ha hi _ _ _ =>
    have he : _ = j := congrArg Prod.fst (Option.some.inj hj)
    subst j
    exact ⟨hi, _, ha.lookup, Nat.lt_succ_of_le ha.group_le⟩

theorem Trace.transport {p : Fin n} {pool pool' : Array (Record n)}
    {bs : List (List (Edge (Fin n)))} {i : Nat} {r : Record n} (h : Trace p pool bs i r)
    (hp : Preserves pool pool') : Trace p pool' bs i r := by
  induction h with
  | root h => exact .root (hp h)
  | skip _ ih => exact .skip ih
  | take _ hi he hr ih => exact .take ih hi he (hp hr)

theorem Trace.decode {p : Fin n} {pool : Array (Record n)}
    {bs : List (List (Edge (Fin n)))} {i : Nat} {r : Record n} (h : Trace p pool bs i r) :
    ∃ es, Scan.Walk p bs r.vertex es ∧ es.length = r.length ∧
      ∀ acc, recover pool (r.length + 1) i acc = some (es ++ acc) := by
  induction h with
  | root h =>
    exact ⟨[], ⟨Scan.Selected.nil, Scan.Path.nil p⟩, rfl, by simp [recover, h]⟩
  | skip _ ih =>
    obtain ⟨es, ⟨hs, hw⟩, hl, hr⟩ := ih
    exact ⟨es, ⟨hs.skip, hw⟩, hl, hr⟩
  | take _ _ he hr ih =>
    obtain ⟨es, ⟨hs, hw⟩, hl, hb⟩ := ih
    refine ⟨es ++ [_], ⟨hs.take he, ?_⟩, by simp [hl], ?_⟩
    · exact Scan.Path.take (e := (_, _)) hw
    · intro acc
      rw [recover]
      simp only [hr, List.append_assoc, List.singleton_append]
      exact hb _

structure Valid (p : Fin n) (bs : List (List (Edge (Fin n)))) (s : State n) : Prop where
  slot : ∀ v z, s.get v = some z → ∃ r, s.pool[z.id]? = some r ∧ r.vertex = v ∧ r.length = z.length
  record : ∀ i r, s.pool[i]? = some r → Trace p s.pool bs i r

theorem initial_valid (p : Fin n) (capacity : Nat) : Valid p [] (initial p capacity) := by
  have hroot : (initial p capacity).pool[0]? = some ⟨p, 0, none, 0⟩ := by
    simp [initial]
  constructor
  · intro v z h
    by_cases hv : v = p
    · subst v
      have hz : z = ⟨0, 0⟩ := (Option.some.inj (by simpa using h :
        some (⟨0, 0⟩ : Slot) = some z)).symm
      subst z
      exact ⟨_, hroot, rfl, rfl⟩
    · simp [hv] at h
  · intro i r h
    have hi := (Array.getElem?_eq_some_iff.mp h).choose
    have hs : (initial p capacity).pool.size = 1 := by simp [initial]
    have hz : i = 0 := by omega
    subst i
    have he := Option.some.inj (hroot.symm.trans h)
    subst r
    exact .root hroot

theorem Valid.skip {p : Fin n} {bs : List (List (Edge (Fin n)))} {s : State n}
    (h : Valid p bs s) (b : List (Edge (Fin n))) : Valid p (bs ++ [b]) s :=
  ⟨h.slot, fun i r hi => (h.record i r hi).skip⟩

private theorem append_valid {p : Fin n} {bs : List (List (Edge (Fin n)))}
    {b : List (Edge (Fin n))} {s : State n} {e : Edge (Fin n)} {src : Slot} {r : Record n}
    (h : Valid p (bs ++ [b]) s) (he : e ∈ b) (ht : Trace p s.pool bs src.id r)
    (hv : r.vertex = e.1) (hl : r.length = src.length) :
    Valid p (bs ++ [b]) (append s (bs.length + 1) e src) := by
  let t := append s (bs.length + 1) e src
  let child : Record n := ⟨e.2, src.length + 1, some (src.id, e.1), bs.length + 1⟩
  have hp : Preserves s.pool t.pool := preserves_push _ _
  have hc : t.pool[s.pool.size]? = some child := Array.getElem?_push_size
  have hn : Trace p t.pool (bs ++ [b]) s.pool.size child := by
    have hi := (Array.getElem?_eq_some_iff.mp ht.lookup).choose
    have he' : (r.vertex, e.2) ∈ b := by simpa [hv] using he
    have hc' : t.pool[s.pool.size]? =
        some ⟨e.2, r.length + 1, some (src.id, r.vertex), bs.length + 1⟩ := by
      simpa [child, hv, hl] using hc
    simpa [child, hv, hl] using Trace.take (ht.transport hp) hi he' hc'
  constructor
  · intro v z hz
    by_cases hve : v = e.2
    · subst v
      have hz' : some (⟨s.pool.size, src.length + 1⟩ : Slot) = some z := by simpa using hz
      have heq := Option.some.inj hz'
      subst z
      exact ⟨child, hc, rfl, rfl⟩
    · obtain ⟨old, ho, hvo, hlo⟩ := h.slot v z (by simpa [hve] using hz)
      exact ⟨old, hp ho, hvo, hlo⟩
  · intro i old ho
    by_cases hi : i = s.pool.size
    · subst i
      have heq := Option.some.inj (hc.symm.trans ho)
      subst old
      exact hn
    · have hprev : s.pool[i]? = some old := by simpa [append, Array.getElem?_push, hi] using ho
      exact (h.record i old hprev).transport hp

theorem block_valid {p : Fin n} {bs : List (List (Edge (Fin n)))}
    {s : State n} (h : Valid p bs s) (b : List (Edge (Fin n))) (hb : Scan.Safe b) :
    Valid p (bs ++ [b]) (block (bs.length + 1) s b) := by
  have aux (es : List (Edge (Fin n))) (hall : ∀ e ∈ es, e ∈ b) (hes : Scan.Safe es) :
      Valid p (bs ++ [b]) (block (bs.length + 1) s es) := by
    induction es with
    | nil => exact h.skip b
    | cons e es ih =>
      obtain ⟨hs, ht⟩ := List.pairwise_cons.mp hes
      let g := bs.length + 1
      let t := block g s es
      have hvalid := ih (fun f hf => hall f (List.mem_cons_of_mem _ hf)) ht
      change Valid p (bs ++ [b]) (relax g e t)
      rcases relax_cases g e t with hr | ⟨src, hsrc, hr⟩
      · rw [hr]
        exact hvalid
      · rw [hr]
        have hs' : s.get e.1 = some src := (get_block_ne g s es e.1 hs).symm.trans hsrc
        obtain ⟨r, hrec, hv, hl⟩ := h.slot e.1 src hs'
        have htrace := (h.record src.id r hrec).transport (preserves_block g s es)
        exact append_valid hvalid (hall e (List.mem_cons_self ..)) htrace hv hl
  exact aux b (fun _ h' => h') hb

theorem sweep_group (bs : List (List (Edge (Fin n)))) (g : Nat) (s : State n) :
    (sweep (g, s) bs).1 = g + bs.length := by
  induction bs generalizing g s with
  | nil => simp [sweep]
  | cons b bs ih =>
    change (sweep (g + 1, block (g + 1) s b) bs).1 = _
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

theorem run_snoc (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n))))
    (b : List (Edge (Fin n))) :
    run p capacity (bs ++ [b]) = block (bs.length + 1) (run p capacity bs) b := by
  have hi : (sweep (0, initial p capacity) bs).1 = bs.length := by
    simpa using sweep_group bs 0 (initial p capacity)
  simp only [run, sweep, List.foldl_append, List.foldl_cons, List.foldl_nil] at hi ⊢
  rw [hi]

theorem run_valid (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n))))
    (h : ∀ b ∈ bs, Scan.Safe b) : Valid p bs (run p capacity bs) := by
  induction bs using Scan.reverseInduction with
  | nil => exact initial_valid p capacity
  | append_singleton bs b ih =>
    rw [run_snoc]
    exact block_valid (ih (fun c hc => h c (List.mem_append_left [b] hc))) b (h b (by simp))

theorem path_sound {p : Fin n} {bs : List (List (Edge (Fin n)))} {s : State n}
    (h : Valid p bs s) (v : Fin n) (es : List (Edge (Fin n)))
    (he : s.path v = some es) : Scan.Walk p bs v es ∧ s.score v = some es.length := by
  cases hs : s.get v with
  | none => simp [State.path, hs] at he
  | some z =>
    obtain ⟨r, hr, hv, hl⟩ := h.slot v z hs
    obtain ⟨ws, hw, hlen, hrec⟩ := (h.record z.id r hr).decode
    have heq : ws = es := Option.some.inj (by simpa [State.path, hs, ← hl, hrec] using he)
    subst es
    exact ⟨hv ▸ hw, by simp [State.score, hs, hlen, hl]⟩

theorem path_exists {p : Fin n} {bs : List (List (Edge (Fin n)))} {s : State n}
    (h : Valid p bs s) (v : Fin n) (m : Nat) (hm : s.score v = some m) :
    ∃ es, s.path v = some es ∧ Scan.Walk p bs v es ∧ es.length = m := by
  cases hs : s.get v with
  | none => simp [State.score, hs] at hm
  | some z =>
    obtain ⟨r, hr, hv, hl⟩ := h.slot v z hs
    obtain ⟨es, hw, hlen, hrec⟩ := (h.record z.id r hr).decode
    have hz : z.length = m := by simpa [State.score, hs] using hm
    exact ⟨es, by simp [State.path, hs, ← hl, hrec], hv ▸ hw, hlen.trans (hl.trans hz)⟩

/-- The reconstructed path exists at every reachable vertex, realizes the
    reported score, and dominates every path allowed by the direction blocks. -/
theorem run_path_optimal (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n))))
    (h : ∀ b ∈ bs, Scan.Safe b) (v : Fin n) (m : Nat)
    (hm : (run p capacity bs).score v = some m) :
    ∃ es, (run p capacity bs).path v = some es ∧ Scan.Walk p bs v es ∧ es.length = m ∧
      ∀ ws, Scan.Walk p bs v ws → ws.length ≤ m := by
  obtain ⟨es, hr, hs, hl⟩ := path_exists (run_valid p capacity bs h) v m hm
  rw [score_run] at hm
  exact ⟨es, hr, hs, hl, ((Scan.run_some_iff p bs h v m).mp hm).2⟩

theorem run_slot_length_le (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n))))
    (h : ∀ b ∈ bs, Scan.Safe b) (v : Fin n) (z : Slot)
    (hz : (run p capacity bs).get v = some z) : z.length ≤ (bs.map List.length).sum := by
  have hs : (run p capacity bs).score v = some z.length := by simp [State.score, hz]
  obtain ⟨es, _, hw, he⟩ := path_exists (run_valid p capacity bs h) v z.length hs
  exact he ▸ hw.1.length_le_sum

theorem run_slot_id_lt (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n))))
    (h : ∀ b ∈ bs, Scan.Safe b) (v : Fin n) (z : Slot)
    (hz : (run p capacity bs).get v = some z) : z.id < (run p capacity bs).pool.size := by
  obtain ⟨r, hr, _, _⟩ := (run_valid p capacity bs h).slot v z hz
  exact (Array.getElem?_eq_some_iff.mp hr).choose

end ConvexLean.Witness
