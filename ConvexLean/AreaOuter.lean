import ConvexLean.AreaTraversal
import ConvexLean.AreaRecurrence
import ConvexLean.AreaExhaustive

/-! Layer, cut and anchor composition for the measured area solver. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open EmptyDagSolve (WeightedCandidate weightedChoice weightedChoice_scores MatchesScores)

variable {n : Nat} {State : Type*}

def runLayers (update : Nat → State → Counted State) : Nat → State → Counted State
  | 0, s => ⟨s, 2⟩
  | k + 1, s =>
    let earlier := runLayers update k s
    let here := update k earlier.out
    ⟨here.out, earlier.steps + here.steps + 4⟩

theorem runLayers_out (update : Nat → State → Counted State) (k : Nat) (s : State) :
    (runLayers update k s).out = (List.range k).foldl (fun st j => (update j st).out) s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runLayers, ih, List.range_succ, List.foldl_append]

theorem runLayers_steps (update : Nat → State → Counted State) (k : Nat) (s : State) (B : Nat)
    (hUpdate : ∀ j < k, ∀ st, (update j st).steps ≤ B) :
    (runLayers update k s).steps ≤ k * (B + 4) + 2 := by
  induction k with
  | zero => simp [runLayers]
  | succ k ih =>
    have hEarly := ih (fun j hj st => hUpdate j (hj.trans (Nat.lt_succ_self _)) st)
    have hHere := hUpdate k (Nat.lt_succ_self _) (runLayers update k s).out
    simp only [runLayers, Nat.succ_mul]
    omega

structure BisectionProgram (State : Type*) (n : Nat) where
  initial : State
  leaf : Nat → State → Counted State
  cut : Nat → Nat → State → Counted State
  finish : State → Counted (Option (Prefix (Fin n)))

def runAnchor (h : Nat) (setup : Counted (BisectionProgram State n)) : Counted (Option (Prefix (Fin n))) :=
  let p := setup.out
  let tree := AreaTraversal.run p.leaf p.cut 0 h p.initial
  let result := p.finish tree.out
  ⟨result.out, setup.steps + tree.steps + result.steps + 8⟩

theorem runAnchor_steps (h : Nat) (setup : Counted (BisectionProgram State n)) (A L C F : Nat)
    (hSetup : setup.steps ≤ A) (hLeaf : ∀ v st, (setup.out.leaf v st).steps ≤ L)
    (hCut : ∀ base j st, j < h → (setup.out.cut base j st).steps ≤ C * 2 ^ j)
    (hFinish : ∀ st, (setup.out.finish st).steps ≤ F) :
    (runAnchor h setup).steps ≤ A + 2 ^ h * (L + h * (C + 12)) + F + 8 := by
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hSetup (AreaTraversal.run_steps _ _ _ _ _ _ _ hLeaf hCut)) (hFinish _)) 8

def recoverAt (p : Fin n) : Option (Prefix (Fin n)) → Counted (Option (WeightedCandidate n))
  | none => ⟨none, 4⟩
  | some w => let word := w.recover; ⟨some (p :: word.out, w.score), word.steps + 6⟩

theorem recoverAt_correct (p : Fin n) (w : Option (Prefix (Fin n))) :
    (recoverAt p w).out = w.map fun z => (p :: z.word, z.score) := by
  cases w with
  | none => rfl
  | some w => simp [recoverAt, w.recover_spec.1]

theorem recoverAt_steps (p : Fin n) (w : Option (Prefix (Fin n)))
    (hLen : ∀ tip, w = some tip → tip.word.length ≤ n) : (recoverAt p w).steps ≤ 4 * n + 8 := by
  cases w with
  | none => simp only [recoverAt]; omega
  | some w =>
    have h := hLen w rfl
    simp only [recoverAt, w.recover_spec.2]
    omega

def runAnchors (solve : Fin n → Counted (Option (Prefix (Fin n)))) : List (Fin n) →
    Counted (Option (WeightedCandidate n))
  | [] => ⟨none, 2⟩
  | p :: ps =>
    let here := solve p
    let polygon := recoverAt p here.out
    let rest := runAnchors solve ps
    ⟨weightedChoice polygon.out rest.out, here.steps + polygon.steps + rest.steps + 9⟩

theorem runAnchors_steps (solve : Fin n → Counted (Option (Prefix (Fin n)))) (anchors : List (Fin n)) (B : Nat)
    (hSolve : ∀ p ∈ anchors, (solve p).steps ≤ B)
    (hLen : ∀ p ∈ anchors, ∀ tip, (solve p).out = some tip → tip.word.length ≤ n) :
    (runAnchors solve anchors).steps ≤ anchors.length * (B + 4 * n + 17) + 2 := by
  induction anchors with
  | nil => simp [runAnchors]
  | cons p ps ih =>
    have hHere := hSolve p List.mem_cons_self
    have hRec := recoverAt_steps p (solve p).out (hLen p List.mem_cons_self)
    have hTail := ih (fun q hq => hSolve q (List.mem_cons_of_mem _ hq))
      (fun q hq => hLen q (List.mem_cons_of_mem _ hq))
    simp only [runAnchors, List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem runAnchors_correct (solve : Fin n → Counted (Option (Prefix (Fin n))))
    (eligible : Fin n → WeightedCandidate n → Prop) (anchors : List (Fin n))
    (hSolve : ∀ p ∈ anchors, MatchesScores ((solve p).out.map fun z => (p :: z.word, z.score)) (eligible p)) :
    MatchesScores (runAnchors solve anchors).out (fun candidate => ∃ p ∈ anchors, eligible p candidate) := by
  induction anchors with
  | nil => simp [runAnchors, MatchesScores]
  | cons p ps ih =>
    have hHere := hSolve p List.mem_cons_self
    rw [← recoverAt_correct] at hHere
    have hTail := ih (fun q hq => hSolve q (List.mem_cons_of_mem _ hq))
    have hBoth := weightedChoice_scores hHere hTail
    have hPred : (fun candidate => ∃ q ∈ p :: ps, eligible q candidate) =
        fun candidate => eligible p candidate ∨ ∃ q ∈ ps, eligible q candidate := by
      funext a
      apply propext
      constructor
      · rintro ⟨q, hq, ha⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl ha
        · exact Or.inr ⟨q, hq, ha⟩
      · rintro (ha | ⟨q, hq, ha⟩)
        · exact ⟨p, List.mem_cons_self, ha⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, ha⟩
    rw [hPred]
    exact hBoth

theorem solveAll_steps (solve : Fin n → Counted (Option (Prefix (Fin n)))) (B : Nat)
    (hSolve : ∀ p, (solve p).steps ≤ B) (hLen : ∀ p tip, (solve p).out = some tip → tip.word.length ≤ n) :
    (runAnchors solve (List.finRange n)).steps ≤ n * (B + 4 * n + 17) + 2 := by
  simpa only [List.length_finRange] using runAnchors_steps solve (List.finRange n) B
    (fun p _ => hSolve p) (fun p _ => hLen p)

theorem solveAll_correct (P : Input n) (hGP : Projection.GeneralPosition P) (size : Option Nat)
    (solve : Fin n → Counted (Option (Prefix (Fin n))))
    (hSolve : ∀ p, MatchesScores ((solve p).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P (sheared P) size [p])) :
    match (runAnchors solve (List.finRange n)).out with
    | none => ¬ ∃ vs, AreaExhaustive.Feasible P size vs
    | some a => AreaExhaustive.Feasible P size a.1 ∧ a.2 = PolygonArea.boundaryScore P a.1 ∧
        ∀ vs, AreaExhaustive.Feasible P size vs → PolygonArea.boundaryScore P vs ≤ a.2 := by
  apply AreaExhaustive.represented_scores_correct P hGP size
  have hRun := runAnchors_correct solve (fun p => AreaExhaustive.Represented P (sheared P) size [p])
    (List.finRange n) (fun p _ => hSolve p)
  have hEq : (fun a => ∃ p ∈ List.finRange n, AreaExhaustive.Represented P (sheared P) size [p] a) =
      AreaExhaustive.Represented P (sheared P) size (List.finRange n) := by
    funext a
    apply propext
    constructor
    · rintro ⟨p, hp, q, hq, word, hRest⟩
      have hqp := List.mem_singleton.mp hq
      subst q
      exact ⟨p, hp, word, hRest⟩
    · rintro ⟨p, hp, word, hRest⟩
      exact ⟨p, hp, p, List.mem_singleton_self _, word, hRest⟩
  rwa [hEq] at hRun

end ConvexLean.AreaRecurrence
