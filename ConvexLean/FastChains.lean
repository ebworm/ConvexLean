import ConvexLean.DriverCorrectness

/-! Repeated fast layers with a persistent table of predecessors. Scores
    agree with the reference even when ties choose different predecessors. -/
noncomputable section
namespace ConvexLean.FastChains

open ChainReplacement (Edge Entry Layer Threshold Feasible get candidate lastSlope layer)
open DynamicSweep (ScoresEqual)
open Cost (Counted)

variable {n : Nat}

private theorem nextLayer_congr (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold)
    (l : Nat) {a b : Layer n} (h : ScoresEqual a b) :
    DynamicSweep.nextLayer P A p θ l a = DynamicSweep.nextLayer P A p θ l b := by
  cases l with
  | zero => rfl
  | succ l => exact DynamicSweep.run_congr P h

theorem next_from_scores {P : Input n} {A : Finset (Fin n)} {p : Fin n} {θ : Threshold} {l : Nat}
    {provided : Layer n} (hx : Function.Injective fun i => (P.pt i).1)
    (hOld : ScoresEqual provided (layer P A p θ l)) :
    let next := DynamicSweep.nextLayer P A p θ l provided
    ScoresEqual next.out (layer P A p θ (l + 1)) ∧
      (∀ q c, get next.out q = some c → ∃ u, candidate P A provided q u = some c) ∧
      next.steps ≤ 2100 * (n + 1) * ((n + 1).log2 + 1) := by
  obtain ⟨hScore, hPrev, hSteps⟩ := DynamicSweep.nextLayer_verified (l := l) (θ := θ) (p := p) (A := A) hx rfl
  have hEq := nextLayer_congr P A p θ l hOld
  change ScoresEqual (DynamicSweep.nextLayer P A p θ l provided).out _ ∧ _ ∧ _
  simp only [hEq]
  refine ⟨hScore, ?_, hSteps⟩
  intro q c hc
  obtain ⟨u, hu⟩ := hPrev q c hc
  exact ⟨u, (DynamicSweep.candidate_congr P A hOld q u).trans hu⟩

def tables (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) :
    Nat → Counted (Layer n × List (Layer n))
  | 0 => ⟨(ChainReplacement.initial A p θ, []), 20 * n + 16⟩
  | l + 1 =>
    let before := tables P A p θ l
    let next := DynamicSweep.nextLayer P A p θ l before.out.1
    ⟨(next.out, before.out.1 :: before.out.2), before.steps + next.steps + 12⟩

theorem tables_score (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold)
    (hx : Function.Injective fun i => (P.pt i).1) (l : Nat) :
    ScoresEqual (tables P A p θ l).out.1 (layer P A p θ l) := by
  induction l with
  | zero => exact fun _ => rfl
  | succ l ih => exact (next_from_scores hx ih).1

theorem tables_steps (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold)
    (hx : Function.Injective fun i => (P.pt i).1) (l : Nat) :
    (tables P A p θ l).steps ≤
      (2100 * (n + 1) * ((n + 1).log2 + 1) + 12) * l + 20 * n + 16 := by
  induction l with
  | zero => simp [tables]
  | succ l ih =>
    let prior := tables P A p θ l
    let next := DynamicSweep.nextLayer P A p θ l prior.out.1
    have hi := (next_from_scores hx (tables_score P A p θ hx l)).2.2
    change next.steps ≤ _ at hi
    change prior.steps ≤ _ at ih
    change prior.steps + next.steps + 12 ≤ _
    rw [Nat.mul_succ]
    omega

def reconstruct (P : Input n) (A : Finset (Fin n)) (p : Fin n) (θ : Threshold) (l : Nat) (q : Fin n) :
    Option (List (Edge n)) :=
  let (t, past) := (tables P A p θ l).out
  ChainReplacement.recoverFrom p t past q []

/-- Recover the witness using the actual dynamic predecessor choices. -/
theorem reconstruct_spec {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold} {l : Nat}
    {c : Entry n} (hx : Function.Injective fun i => (P.pt i).1)
    (hc : get (tables P A p θ l).out.1 q = some c) :
    ∃ es, reconstruct P A p θ l q = some es ∧ es.length = l ∧ Feasible P A p θ q es ∧
      lastSlope P θ es = c.last := by
  have aux (l : Nat) (q : Fin n) (c : Entry n) (hc : get (tables P A p θ l).out.1 q = some c) :
      ∃ es, es.length = l ∧ Feasible P A p θ q es ∧ lastSlope P θ es = c.last ∧
        ∀ acc, ChainReplacement.recoverFrom p (tables P A p θ l).out.1 (tables P A p θ l).out.2 q acc =
          some (es ++ acc) := by
    induction l generalizing q c with
    | zero =>
      have h' : get (layer P A p θ 0) q = some c := hc
      obtain ⟨es, hl, hw, hlast⟩ := (ChainReplacement.layer_spec P A p θ 0 q).1 c h'
      have hempty := List.length_eq_zero_iff.mp hl
      subst es
      have hq := Scan.Path.nil_iff.mp hw.chain.path
      refine ⟨[], rfl, hw, hlast, ?_⟩
      intro acc
      change ChainReplacement.recoverFrom p (tables P A p θ 0).out.1 [] q acc = some acc
      rw [ChainReplacement.recoverFrom, ite_eq_left hq, hc]
      rfl
    | succ l ih =>
      let prior := tables P A p θ l
      have hPrev := (next_from_scores hx (tables_score P A p θ hx l)).2.1
      obtain ⟨u, hCand⟩ := hPrev q c hc
      obtain ⟨old, hOld, hq, hx', hSlope, rfl⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp hCand
      obtain ⟨es, he, hf, hlast, hBack⟩ := ih u old hOld
      refine ⟨es ++ [(u, q)], by simp [he], hf.snoc hq hx' (by rwa [hlast]), by simp, ?_⟩
      intro acc
      change ChainReplacement.recoverFrom p (tables P A p θ (l + 1)).out.1
        (prior.out.1 :: prior.out.2) q acc = _
      rw [ChainReplacement.recoverFrom, hc]
      change ChainReplacement.recoverFrom p prior.out.1 prior.out.2 u ((u, q) :: acc) = _
      simpa only [List.append_assoc, List.singleton_append] using hBack ((u, q) :: acc)
  obtain ⟨es, he, hf, hlast, hRecover⟩ := aux l q c hc
  exact ⟨es, by simpa [reconstruct] using hRecover [], he, hf, hlast⟩

theorem reconstruct_minimum {P : Input n} {A : Finset (Fin n)} {p q : Fin n} {θ : Threshold}
    {es : List (Edge n)} (hx : Function.Injective fun i => (P.pt i).1)
    (hOld : Feasible P A p θ q es) :
    ∃ new, reconstruct P A p θ es.length q = some new ∧ new.length = es.length ∧
      Feasible P A p θ q new ∧ lastSlope P θ new ≤ lastSlope P θ es := by
  obtain ⟨c, hc, hMin⟩ := (ChainReplacement.layer_spec P A p θ es.length q).2 es rfl hOld
  have hEq := tables_score P A p θ hx es.length q
  rw [hc] at hEq
  cases hNew : get (tables P A p θ es.length).out.1 q with
  | none => simp [hNew] at hEq
  | some c' =>
    have hLast : c'.last = c.last := by simpa [hNew] using hEq
    obtain ⟨new, hn, hl, hf, hs⟩ := reconstruct_spec hx hNew
    exact ⟨new, hn, hl, hf, hs.trans_le (hLast.trans_le hMin)⟩

end ConvexLean.FastChains
