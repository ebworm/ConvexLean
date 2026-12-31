import ConvexLean.FastChains

/-! Search the stored dynamic layers from longest to shortest, and recover
the selected path from those same tables. -/

noncomputable section

namespace ConvexLean.ShortLayers

open Cost (Counted)
open ChainReplacement (Edge Entry Layer Feasible get recoverFrom)

variable {n : Nat}

def layers (P : Input n) (p : Fin n) (limit : Nat) : Counted (List (Layer n)) :=
  let t := FastChains.tables P Finset.univ p ⊥ limit
  ⟨t.out.1 :: t.out.2, t.steps + 4⟩

@[simp] theorem layers_succ (P : Input n) (p : Fin n) (l : Nat) :
    (layers P p (l + 1)).out = (FastChains.tables P Finset.univ p ⊥ (l + 1)).out.1 ::
      (layers P p l).out :=
  rfl

theorem layers_steps (P : Input n) (p : Fin n) (limit : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (layers P p limit).steps ≤
      (2100 * (n + 1) * ((n + 1).log2 + 1) + 12) * limit + 20 * n + 20 := by
  have h := FastChains.tables_steps P Finset.univ p ⊥ hx limit
  change (FastChains.tables P Finset.univ p ⊥ limit).steps + 4 ≤ _
  omega

@[simp] theorem layers_length (P : Input n) (p : Fin n) (l : Nat) :
    (layers P p l).out.length = l + 1 := by
  induction l with
  | zero => rfl
  | succ l ih => simp [ih]

theorem layers_drop (P : Input n) (p : Fin n) {limit len : Nat} (h : len ≤ limit) :
    (layers P p limit).out.drop (limit - len) = (layers P p len).out := by
  induction limit with
  | zero =>
    have := Nat.eq_zero_of_le_zero h
    subst len
    rfl
  | succ limit ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hp
    · simp
    · have hl : len ≤ limit := Nat.le_of_lt_succ hp
      rw [layers_succ, show limit + 1 - len = (limit - len) + 1 by omega, List.drop_succ_cons]
      exact ih hl

def Reaches (P : Input n) (p q : Fin n) (length : Nat) : Prop :=
  ∃ c, get (FastChains.tables P Finset.univ p ⊥ length).out.1 q = some c

theorem reaches_iff (P : Input n) (p q : Fin n) (l : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) :
    Reaches P p q l ↔ ∃ es, es.length = l ∧ Feasible P Finset.univ p ⊥ q es := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨es, _, hl, hf, _⟩ := FastChains.reconstruct_spec hx hc
    exact ⟨es, hl, hf⟩
  · rintro ⟨es, hl, hf⟩
    obtain ⟨c, hc, _⟩ := (ChainReplacement.layer_spec P Finset.univ p ⊥ l q).2 es hl hf
    have hs := FastChains.tables_score P Finset.univ p ⊥ hx l q
    rw [hc] at hs
    cases hc' : get (FastChains.tables P Finset.univ p ⊥ l).out.1 q with
    | none => simp [hc'] at hs
    | some c' => exact ⟨c', hc'⟩

def lastReachable (q : Fin n) : Nat → List (Layer n) → Counted (Option Nat)
  | _, [] => ⟨none, 4⟩
  | length, t :: past =>
    match get t q with
    | some _ => ⟨some length, 8⟩
    | none =>
      let tail := lastReachable q (length - 1) past
      ⟨tail.out, tail.steps + 8⟩

theorem lastReachable_steps (q : Fin n) (length : Nat) (stack : List (Layer n)) :
    (lastReachable q length stack).steps ≤ 8 * stack.length + 4 := by
  induction stack generalizing length with
  | nil => rfl
  | cons t past ih =>
    cases hg : get t q with
    | none =>
      have h := ih (length - 1)
      simp only [lastReachable, hg, List.length_cons]
      omega
    | some c =>
      simp only [lastReachable, hg, List.length_cons]
      omega

def IsLast (P : Input n) (p q : Fin n) (limit : Nat) : Option Nat → Prop
  | none => ∀ l ≤ limit, ¬ Reaches P p q l
  | some l => l ≤ limit ∧ Reaches P p q l ∧ ∀ k ≤ limit, Reaches P p q k → k ≤ l

theorem lastReachable_spec (P : Input n) (p q : Fin n) (limit : Nat) :
    IsLast P p q limit (lastReachable q limit (layers P p limit).out).out := by
  induction limit with
  | zero =>
    have hstack : (layers P p 0).out = [(FastChains.tables P Finset.univ p ⊥ 0).out.1] := rfl
    rw [hstack, lastReachable]
    cases h : get (FastChains.tables P Finset.univ p ⊥ 0).out.1 q with
    | none =>
      intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      simp [Reaches, h]
    | some c => exact ⟨le_rfl, ⟨c, h⟩, fun _ hk _ => hk⟩
  | succ limit ih =>
    rw [layers_succ, lastReachable]
    cases h : get (FastChains.tables P Finset.univ p ⊥ (limit + 1)).out.1 q with
    | some c => exact ⟨le_rfl, ⟨c, h⟩, fun _ hk _ => hk⟩
    | none =>
      have htop : ¬ Reaches P p q (limit + 1) := by simp [Reaches, h]
      let result := (lastReachable q limit (layers P p limit).out).out
      change IsLast P p q (limit + 1) result
      change IsLast P p q limit result at ih
      cases he : result with
      | none =>
        rw [he] at ih
        intro k hk hr
        rcases Nat.eq_or_lt_of_le hk with rfl | hk
        · exact htop hr
        · exact ih k (Nat.le_of_lt_succ hk) hr
      | some l =>
        rw [he] at ih
        obtain ⟨hl, hr, hbest⟩ := ih
        refine ⟨hl.trans (Nat.le_succ _), hr, ?_⟩
        intro k hk hreach
        rcases Nat.eq_or_lt_of_le hk with rfl | hk
        · exact (htop hreach).elim
        · exact hbest k (Nat.le_of_lt_succ hk) hreach

def readPath (p : Fin n) : Layer n → List (Layer n) → Fin n → List (Edge n) →
    Counted (Option (List (Edge n)))
  | t, [], q, acc => ⟨(if q = p then (get t q).map fun _ => acc else none), 12⟩
  | t, t' :: past, q, acc =>
    match (get t q).bind Entry.prev with
    | none => ⟨none, 12⟩
    | some u =>
      let prior := readPath p t' past u ((u, q) :: acc)
      ⟨prior.out, prior.steps + 12⟩

theorem readPath_out (p q : Fin n) (t : Layer n) (past : List (Layer n)) (acc : List (Edge n)) :
    (readPath p t past q acc).out = recoverFrom p t past q acc := by
  induction past generalizing t q acc with
  | nil => rfl
  | cons t' past ih =>
    cases h : get t q with
    | none => simp [readPath, recoverFrom, h]
    | some c => cases hu : c.prev <;> simp [readPath, recoverFrom, h, hu, ih]

theorem readPath_steps (p q : Fin n) (t : Layer n) (past : List (Layer n)) (acc : List (Edge n)) :
    (readPath p t past q acc).steps ≤ 12 * (past.length + 1) := by
  induction past generalizing t q acc with
  | nil => rfl
  | cons t' past ih =>
    cases h : (get t q).bind Entry.prev with
    | none => simp [readPath, h, List.length_cons]
    | some u =>
      have hr := ih u t' ((u, q) :: acc)
      simp only [readPath, h, List.length_cons]
      omega

def recover (p q : Fin n) (limit length : Nat) (stack : List (Layer n)) :
    Counted (Option (List (Edge n))) :=
  let skip := limit - length
  match stack.drop skip with
  | [] => ⟨none, 4 * skip + 8⟩
  | t :: past =>
    let result := readPath p t past q []
    ⟨result.out, 4 * skip + result.steps + 8⟩

theorem recover_spec (P : Input n) (p q : Fin n) {limit length : Nat}
    (hx : Function.Injective fun i => (P.pt i).1) (hl : length ≤ limit)
    (hr : Reaches P p q length) :
    ∃ es, (recover p q limit length (layers P p limit).out).out = some es ∧
      es.length = length ∧ Feasible P Finset.univ p ⊥ q es := by
  obtain ⟨c, hc⟩ := hr
  obtain ⟨es, hPath, hlen, hFeasible, _⟩ := FastChains.reconstruct_spec hx hc
  refine ⟨es, ?_, hlen, hFeasible⟩
  dsimp only [recover]
  rw [layers_drop P p hl]
  change (readPath p (FastChains.tables P Finset.univ p ⊥ length).out.1
    (FastChains.tables P Finset.univ p ⊥ length).out.2 q []).out = some es
  rwa [readPath_out]

theorem recover_steps (p q : Fin n) (limit length : Nat) (stack : List (Layer n)) :
    (recover p q limit length stack).steps ≤ 4 * limit + 12 * (stack.length + 1) + 8 := by
  have hskip := Nat.sub_le limit length
  have hlen : (stack.drop (limit - length)).length = stack.length - (limit - length) := List.length_drop
  dsimp only [recover]
  split
  · change 4 * (limit - length) + 8 ≤ _
    omega
  · rename_i t past he
    rw [he, List.length_cons] at hlen
    have hp := readPath_steps p q t past []
    change 4 * (limit - length) + (readPath p t past q []).steps + 8 ≤ _
    omega

end ConvexLean.ShortLayers
