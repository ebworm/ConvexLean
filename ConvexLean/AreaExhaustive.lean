import ConvexLean.BoundaryArea
import ConvexLean.EmptyWeightedSolve
import ConvexLean.EmptyDenseMeasured

/-! An exact measured maximum-area solver using the accepting-path scan.
Both unrestricted and prescribed-size modes share the same candidates. -/

noncomputable section

namespace ConvexLean.AreaExhaustive

open Cost (Counted)
open EmptyDagSolve (AnchorDAG WeightedCandidate MatchesScores weightedChoice weightedChoice_scores)
open Projection (GeneralPosition RightVertex TerrainClique indices)
open PolygonArea (boundaryScore)
open scoped Classical

variable {n m : Nat} {P : Input n} {p : Fin n}

def enumerate (D : DagDP.Indexed m) (goal : Fin m) : Nat → Fin m → Counted (List (List (Fin m)))
  | 0, u => ⟨if u = goal then [[]] else [], 4⟩
  | fuel + 1, u =>
    if u = goal then ⟨[[]], 4⟩ else
      let children := (D.successors u).attach.map fun v =>
        let result := enumerate D goal fuel v.val
        (⟨result.out.map (v.val :: ·), result.steps + 8 * result.out.length + 8⟩ : Counted (List (List (Fin m))))
      ⟨children.flatMap Counted.out,
        (children.map fun child => child.steps + 8 * child.out.length + 8).sum + 8⟩

theorem enumerate_out (D : DagDP.Indexed m) (goal u : Fin m) {fuel : Nat} (hFuel : m - u.val ≤ fuel) :
    (enumerate D goal fuel u).out = D.paths goal u := by
  induction fuel generalizing u with
  | zero => have hu := u.isLt; omega
  | succ fuel ih =>
    rw [enumerate, DagDP.Indexed.paths]
    by_cases h : u = goal
    · simp [h]
    · simp only [ite_eq_right h, List.flatMap_map]
      apply congrArg (fun f => (D.successors u).attach.flatMap f)
      funext v
      have hv := D.advances v.property
      change u.val < v.val.val at hv
      rw [ih v.val (by omega)]

def permits (size : Option Nat) (length : Nat) : Prop :=
  match size with
  | none => True
  | some k => length = k

private def candidate (P : Input n) (size : Option Nat) (vs : List (Fin n)) : Option (WeightedCandidate n) :=
  if permits size vs.length then some (vs, boundaryScore P vs) else none

private theorem candidate_eq_some (P : Input n) (size : Option Nat) (vs : List (Fin n))
    (a : WeightedCandidate n) : candidate P size vs = some a ↔
      permits size vs.length ∧ a = (vs, boundaryScore P vs) := by
  by_cases h : permits size vs.length <;> simp [candidate, h, eq_comm]

def scanWords (P : Input n) (size : Option Nat) : List (List (Fin n)) → Counted (Option (WeightedCandidate n))
  | [] => ⟨none, 4⟩
  | vs :: rest =>
    let tail := scanWords P size rest
    ⟨weightedChoice (candidate P size vs) tail.out, tail.steps + 32 * vs.length + 16⟩

theorem scanWords_steps (P : Input n) (size : Option Nat) (words : List (List (Fin n))) :
    (scanWords P size words).steps = (words.map fun vs => 32 * vs.length + 16).sum + 4 := by
  induction words with
  | nil => rfl
  | cons vs rest ih => simp only [scanWords, ih, List.map_cons, List.sum_cons]; omega

theorem scanWords_correct (P : Input n) (size : Option Nat) (words : List (List (Fin n))) :
    MatchesScores (scanWords P size words).out
      (fun a => ∃ vs ∈ words, permits size vs.length ∧ a = (vs, boundaryScore P vs)) := by
  induction words with
  | nil => simp [scanWords, MatchesScores]
  | cons vs rest ih =>
    have here : MatchesScores (candidate P size vs) (fun a => candidate P size vs = some a) := by
      cases he : candidate P size vs with
      | none => simp [MatchesScores]
      | some a => simp [MatchesScores]
    have he : (fun a => ∃ bs ∈ vs :: rest, permits size bs.length ∧ a = (bs, boundaryScore P bs)) =
        (fun a => candidate P size vs = some a ∨ ∃ bs ∈ rest, permits size bs.length ∧
          a = (bs, boundaryScore P bs)) := by
      funext a
      apply propext
      simp [List.mem_cons, exists_eq_or_imp, candidate_eq_some]
    rw [he]
    exact weightedChoice_scores here ih

def wordsAt (A : AnchorDAG P p) : Counted (List (List (Fin n))) :=
  let paths := enumerate A.dag A.target A.size A.source
  ⟨paths.out.map (fun nodes => p :: indices (A.read nodes)),
    paths.steps + (paths.out.map fun nodes => 24 * nodes.length + 24).sum + 4⟩

theorem wordsAt_out (A : AnchorDAG P p) :
    (wordsAt A).out = A.words.map (fun word => p :: indices word) := by
  have h := enumerate_out A.dag A.target A.source (fuel := A.size) (Nat.sub_le _ _)
  simp [wordsAt, AnchorDAG.words, h, List.map_map, Function.comp_def]

def areaAt (P : Input n) {Q : Input n} {p : Fin n} (A : AnchorDAG Q p) (size : Option Nat) :
    Counted (Option (WeightedCandidate n)) :=
  let words := wordsAt A
  let result := scanWords P size words.out
  ⟨result.out, words.steps + result.steps + 4⟩

theorem areaAt_steps (P : Input n) {Q : Input n} {p : Fin n} (A : AnchorDAG Q p) (size : Option Nat) :
    let paths := enumerate A.dag A.target A.size A.source
    (areaAt P A size).steps = paths.steps + (paths.out.map (fun nodes => 24 * nodes.length + 24)).sum +
      (A.words.map (fun word => 32 * (p :: indices word).length + 16)).sum + 12 := by
  simp only [areaAt, scanWords_steps, wordsAt_out, List.map_map, Function.comp_def]
  simp only [wordsAt]
  omega

private theorem areaAt_correct (P : Input n) {Q : Input n} {p : Fin n} (A : AnchorDAG Q p) (size : Option Nat) :
    MatchesScores (areaAt P A size).out (fun a => ∃ word : List (RightVertex Q p),
      2 ≤ word.length ∧ TerrainClique word ∧ permits size (p :: indices word).length ∧
        a = (p :: indices word, boundaryScore P (p :: indices word))) := by
  have h := scanWords_correct P size (wordsAt A).out
  have he : (fun a => ∃ vs ∈ (wordsAt A).out, permits size vs.length ∧ a = (vs, boundaryScore P vs)) =
      (fun a => ∃ word : List (RightVertex Q p), 2 ≤ word.length ∧ TerrainClique word ∧
        permits size (p :: indices word).length ∧ a = (p :: indices word, boundaryScore P (p :: indices word))) := by
    funext a
    apply propext
    simp only [wordsAt_out, List.mem_map, A.mem_words]
    constructor
    · rintro ⟨_, ⟨word, ⟨hl, hc⟩, rfl⟩, hLen, rfl⟩
      exact ⟨word, hl, hc, hLen, rfl⟩
    · rintro ⟨word, hl, hc, hLen, rfl⟩
      exact ⟨_, ⟨word, ⟨hl, hc⟩, rfl⟩, hLen, rfl⟩
  rw [he] at h
  exact h

def scanAnchors (P Q : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG Q p)) (size : Option Nat) :
    List (Fin n) → Counted (Option (WeightedCandidate n))
  | [] => ⟨none, 4⟩
  | p :: ps =>
    let built := prepare p
    let here := areaAt P built.out size
    let rest := scanAnchors P Q prepare size ps
    ⟨weightedChoice here.out rest.out, built.steps + here.steps + rest.steps + 12⟩

theorem scanAnchors_steps (P Q : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG Q p))
    (size : Option Nat) (ps : List (Fin n)) : (scanAnchors P Q prepare size ps).steps =
      (ps.map (fun p => (prepare p).steps + (areaAt P (prepare p).out size).steps + 12)).sum + 4 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [scanAnchors, ih, List.map_cons, List.sum_cons]; omega

def Represented (P Q : Input n) (size : Option Nat) (ps : List (Fin n)) (a : WeightedCandidate n) : Prop :=
  ∃ p ∈ ps, ∃ word : List (RightVertex Q p), 2 ≤ word.length ∧ TerrainClique word ∧
    permits size (p :: indices word).length ∧ a = (p :: indices word, boundaryScore P (p :: indices word))

private theorem scanAnchors_correct (P Q : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG Q p))
    (size : Option Nat) (ps : List (Fin n)) :
    MatchesScores (scanAnchors P Q prepare size ps).out (Represented P Q size ps) := by
  induction ps with
  | nil => simp [scanAnchors, Represented, MatchesScores]
  | cons p ps ih =>
    have he : Represented P Q size (p :: ps) =
        fun a => (∃ word : List (RightVertex Q p), 2 ≤ word.length ∧ TerrainClique word ∧
          permits size (p :: indices word).length ∧ a = (p :: indices word, boundaryScore P (p :: indices word))) ∨
          Represented P Q size ps a := by
      funext a
      apply propext
      simp [Represented, List.mem_cons, exists_eq_or_imp]
    rw [he]
    exact weightedChoice_scores (areaAt_correct P (prepare p).out size) ih

structure Feasible (P : Input n) (size : Option Nat) (vs : List (Fin n)) : Prop where
  distinct : vs.Nodup
  ordered : CCW P vs
  polygon : 3 ≤ vs.length
  requested : permits size vs.length
  empty : InEmptyConvexPosition P vs.toFinset

def solve (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (size : Option Nat) : Counted (Option (WeightedCandidate n)) :=
  scanAnchors P (sheared P) prepare size (List.finRange n)

private theorem represented_feasible (P : Input n) (hGP : GeneralPosition P) {size : Option Nat}
    {a : WeightedCandidate n} (h : Represented P (sheared P) size (List.finRange n) a) :
    Feasible P size a.1 ∧ a.2 = boundaryScore P a.1 := by
  obtain ⟨p, _, word, hLen, hC, hSize, rfl⟩ := h
  have hQ := (generalPosition_sheared_iff P).mpr hGP
  have hAng := Projection.clique_angular hC
  have ⟨hOrd, hE⟩ := (Projection.emptyAnchoredPolygon_iff_clique hQ hAng hLen).mpr hC
  exact ⟨⟨Projection.anchored_nodup_of_angular hAng, (ccw_sheared_iff P _).mp hOrd,
    by simp only [List.length_cons, List.length_map]; omega, hSize,
    (emptyPosition_sheared_iff P _).mp hE⟩, rfl⟩

private theorem represented_rotated (P : Input n) (hGP : GeneralPosition P) {size : Option Nat}
    {vs : List (Fin n)} (h : Feasible P size vs) :
    ∃ a, Represented P (sheared P) size (List.finRange n) a ∧ a.2 = boundaryScore P vs := by
  have hQ := (generalPosition_sheared_iff P).mpr hGP
  obtain ⟨p, word, hClique, hLen, hSameLen, hArea⟩ := PolygonArea.boundary_is_anchored_word
    (sheared P) (sheared_x_injective P) hQ vs h.distinct ((ccw_sheared_iff P _).mpr h.ordered) h.polygon
    ((emptyPosition_sheared_iff P _).mpr h.empty)
  refine ⟨(p :: indices word, boundaryScore P (p :: indices word)), ?_, (hArea P).symm⟩
  exact ⟨p, List.mem_finRange _, word, hLen, hClique, by rw [hSameLen]; exact h.requested, rfl⟩

def GeometricBest (P : Input n) (size : Option Nat) : Option (WeightedCandidate n) → Prop
  | none => ¬ ∃ vs, Feasible P size vs
  | some a => Feasible P size a.1 ∧ a.2 = boundaryScore P a.1 ∧
      ∀ vs, Feasible P size vs → boundaryScore P vs ≤ a.2

theorem represented_scores_correct (P : Input n) (hGP : GeneralPosition P) (size : Option Nat)
    (out : Option (WeightedCandidate n))
    (h : MatchesScores out (Represented P (sheared P) size (List.finRange n))) : GeometricBest P size out := by
  cases out with
  | none =>
    rintro ⟨vs, hFeasible⟩
    obtain ⟨a, ha, _⟩ := represented_rotated P hGP hFeasible
    exact h ⟨a, ha⟩
  | some a =>
    obtain ⟨hGood, hArea⟩ := represented_feasible P hGP h.1
    refine ⟨hGood, hArea, ?_⟩
    intro vs hv
    obtain ⟨b, hb, hScore⟩ := represented_rotated P hGP hv
    exact hScore ▸ h.2 b hb

theorem solve_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (size : Option Nat) :
    match (solve P prepare size).out with
    | none => ¬ ∃ vs, Feasible P size vs
    | some a => Feasible P size a.1 ∧ a.2 = boundaryScore P a.1 ∧
        ∀ vs, Feasible P size vs → boundaryScore P vs ≤ a.2 :=
  represented_scores_correct P hGP size _ (scanAnchors_correct P (sheared P) prepare size (List.finRange n))

def solveDense (P : Input n) (hGP : GeneralPosition P) (size : Option Nat) : Counted (Option (WeightedCandidate n)) :=
  solve P (fun p => EmptyDenseSolve.prepareMeasured (sheared P) p ((generalPosition_sheared_iff P).mpr hGP)) size

theorem solveDense_correct (P : Input n) (hGP : GeneralPosition P) (size : Option Nat) :
    match (solveDense P hGP size).out with
    | none => ¬ ∃ vs, Feasible P size vs
    | some a => Feasible P size a.1 ∧ a.2 = boundaryScore P a.1 ∧
        ∀ vs, Feasible P size vs → boundaryScore P vs ≤ a.2 :=
  solve_correct P hGP _ size

end ConvexLean.AreaExhaustive
