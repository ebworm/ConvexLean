import ConvexLean.FastChains

/-! Materialize every chosen endpoint chain from one shared predecessor
    history. The charge includes all successful and failed recovery queries. -/
noncomputable section
namespace ConvexLean.FastChains

open ChainReplacement (Edge Layer Threshold Feasible get recoverFrom)
open Cost (Counted)

variable {n : Nat}

def recoverCounted (p : Fin n) : Layer n → List (Layer n) → Fin n → List (Edge n) → Counted (Option (List (Edge n)))
  | t, [], q, acc => ⟨if q = p then (get t q).map fun _ => acc else none, 24⟩
  | t, before :: past, q, acc =>
    match (get t q).bind ChainReplacement.Entry.prev with
    | none => ⟨none, 24⟩
    | some u =>
      let rest := recoverCounted p before past u ((u, q) :: acc)
      ⟨rest.out, rest.steps + 24⟩

theorem recoverCounted_out (p : Fin n) (t : Layer n) (past : List (Layer n)) (q : Fin n)
    (acc : List (Edge n)) : (recoverCounted p t past q acc).out = recoverFrom p t past q acc := by
  induction past generalizing t q acc with
  | nil => rfl
  | cons before past ih =>
    cases h : get t q with
    | none => simp [recoverCounted, recoverFrom, h] <;> rfl
    | some c => cases hp : c.prev <;> simp [recoverCounted, recoverFrom, h, hp, ih]

theorem recoverCounted_steps (p : Fin n) (t : Layer n) (past : List (Layer n)) (q : Fin n)
    (acc : List (Edge n)) : (recoverCounted p t past q acc).steps ≤ 24 * (past.length + 1) := by
  induction past generalizing t q acc with
  | nil => simp [recoverCounted]
  | cons before past ih =>
    cases h : (get t q).bind ChainReplacement.Entry.prev with
    | none => simp only [recoverCounted, h, List.length_cons, Nat.mul_succ]; omega
    | some u =>
      have hh := ih before u ((u, q) :: acc)
      simp only [recoverCounted, h, List.length_cons, Nat.mul_succ]
      omega

theorem tables_past_length (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) :
    (tables P A p θ l).out.2.length = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [tables, ih]

private theorem recover_slot {p : Fin n} {t : Layer n} {past : List (Layer n)} {q : Fin n}
    {acc es : List (Edge n)} (h : recoverFrom p t past q acc = some es) : ∃ c, get t q = some c := by
  cases hm : get t q with
  | some c => exact ⟨c, rfl⟩
  | none =>
    cases past with
    | nil =>
      rw [recoverFrom, hm] at h
      split at h <;> cases h
    | cons before past =>
      rw [recoverFrom, hm] at h
      cases h

theorem reconstruct_sound {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold} {l : Nat}
    {es : List (Edge n)} (hx : Function.Injective fun i => (P.pt i).1)
    (h : reconstruct P A p θ l q = some es) : es.length = l ∧ Feasible P A p θ q es := by
  have hBack : recoverFrom p (tables P A p θ l).out.1 (tables P A p θ l).out.2 q [] = some es := by
    simpa [reconstruct] using h
  obtain ⟨c, hc⟩ := recover_slot hBack
  obtain ⟨actual, ha, hLength, hFeasible, _⟩ := reconstruct_spec hx hc
  rw [h] at ha
  have he := Option.some.inj ha
  subst actual
  exact ⟨hLength, hFeasible⟩

structure Chosen (n : Nat) where
  endpoint : Fin n
  edges : List (Edge n)

private def enumerate (p : Fin n) (t : Layer n) (past : List (Layer n)) : List (Fin n) → Counted (List (Chosen n))
  | [] => ⟨[], 8⟩
  | q :: qs =>
    let next := recoverCounted p t past q []
    let tail := enumerate p t past qs
    let selected := match next.out with
      | none => tail.out
      | some es => ⟨q, es⟩ :: tail.out
    ⟨selected, next.steps + tail.steps + 16⟩

private theorem enumerate_mem (p : Fin n) (t : Layer n) (past : List (Layer n)) (qs : List (Fin n))
    (chosen : Chosen n) : chosen ∈ (enumerate p t past qs).out ↔
      chosen.endpoint ∈ qs ∧ recoverFrom p t past chosen.endpoint [] = some chosen.edges := by
  induction qs with
  | nil => simp [enumerate]
  | cons q qs ih =>
    have hOut := recoverCounted_out p t past q []
    cases h : (recoverCounted p t past q []).out with
    | none =>
      rw [h] at hOut
      simp only [enumerate, h, ih, List.mem_cons]
      constructor
      · exact fun ⟨hm, he⟩ => ⟨Or.inr hm, he⟩
      · rintro ⟨he | hm, hr⟩
        · rw [he, ← hOut] at hr
          cases hr
        · exact ⟨hm, hr⟩
    | some es =>
      rw [h] at hOut
      simp only [enumerate, h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hm, hr⟩)
        · exact ⟨Or.inl rfl, hOut.symm⟩
        · exact ⟨Or.inr hm, hr⟩
      · rintro ⟨he | hm, hr⟩
        · left
          rw [he, ← hOut] at hr
          have hs := Option.some.inj hr
          cases chosen
          cases he
          cases hs
          rfl
        · exact Or.inr ⟨hm, hr⟩

private theorem enumerate_length (p : Fin n) (t : Layer n) (past : List (Layer n)) (qs : List (Fin n)) :
    (enumerate p t past qs).out.length ≤ qs.length := by
  induction qs with
  | nil => simp [enumerate]
  | cons q qs ih =>
    cases h : (recoverCounted p t past q []).out <;> simp only [enumerate, h, List.length_cons] <;> omega

private theorem enumerate_steps (p : Fin n) (t : Layer n) (past : List (Layer n)) (qs : List (Fin n)) :
    (enumerate p t past qs).steps ≤ (24 * (past.length + 1) + 16) * qs.length + 8 := by
  induction qs with
  | nil => simp [enumerate]
  | cons q qs ih =>
    have hn := recoverCounted_steps p t past q []
    change (recoverCounted p t past q []).steps + (enumerate p t past qs).steps + 16 ≤
      (24 * (past.length + 1) + 16) * (qs.length + 1) + 8
    rw [Nat.mul_succ (24 * (past.length + 1) + 16)]
    omega

/-- All reachable endpoints, with one chosen chain per endpoint, from this
    single fast table computation. -/
def pool (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) : Counted (List (Chosen n)) :=
  let run := tables P A p θ l
  let chosen := enumerate p run.out.1 run.out.2 (List.finRange n)
  ⟨chosen.out, run.steps + chosen.steps + 16 * n + 16⟩

theorem pool_mem (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) (c : Chosen n) :
    c ∈ (pool P A p θ l).out ↔ reconstruct P A p θ l c.endpoint = some c.edges := by
  simpa [pool, reconstruct, List.mem_finRange] using enumerate_mem p (tables P A p θ l).out.1
    (tables P A p θ l).out.2 (List.finRange n) c

theorem pool_length (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) :
    (pool P A p θ l).out.length ≤ n := by
  simpa [pool] using enumerate_length p (tables P A p θ l).out.1 (tables P A p θ l).out.2 (List.finRange n)

theorem pool_steps (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) :
    (pool P A p θ l).steps ≤
      (2100 * (n + 1) * ((n + 1).log2 + 1) + 12) * l + 20 * n + 16 +
      (24 * (l + 1) + 16) * n + 8 + 16 * n + 16 := by
  let t := tables P A p θ l
  have hTable := tables_steps P A p θ hx l
  have hEnumerate := enumerate_steps p t.out.1 t.out.2 (List.finRange n)
  have hPast : t.out.2.length = l := tables_past_length P A p θ l
  rw [hPast, List.length_finRange] at hEnumerate
  change t.steps ≤ _ at hTable
  change t.steps + (enumerate p t.out.1 t.out.2 (List.finRange n)).steps + 16 * n + 16 ≤ _
  omega

end ConvexLean.FastChains

namespace ConvexLean.FastChains

open ChainReplacement (Layer Threshold)
open Cost (Counted)

variable {n : ℕ}

/-- Recover the usual endpoint pool from a substituted counted history. -/
def poolFrom (p : Fin n) (history : Counted (Layer n × List (Layer n))) : Counted (List (Chosen n)) :=
  let chosen := enumerate p history.out.1 history.out.2 (List.finRange n)
  ⟨chosen.out, history.steps + chosen.steps + 16*n + 16⟩

theorem poolFrom_ref (Q : Input n) (p : Fin n) (threshold : Threshold) (l : ℕ)
    (history : Counted (Layer n × List (Layer n)))
    (hOut : history.out = (tables Q Finset.univ p threshold l).out)
    (hSteps : history.steps ≤ 100000*(tables Q Finset.univ p threshold l).steps) :
    (poolFrom p history).out = (pool Q Finset.univ p threshold l).out ∧
      (poolFrom p history).steps ≤ 100000*(pool Q Finset.univ p threshold l).steps := by
  simp only [poolFrom, pool, hOut, true_and]
  omega

end ConvexLean.FastChains
