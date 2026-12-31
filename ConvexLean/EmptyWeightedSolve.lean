import ConvexLean.EmptyDagWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The weighted optimum across all anchors. -/

namespace ConvexLean.EmptyDagSolve

noncomputable section

open Cost (Counted)
open Projection
open scoped BigOperators

variable {n : ℕ} {P : Input n}

theorem totalWeight_eq_sum (w : Fin n → ℝ) (vs : List (Fin n)) (h : vs.Nodup) :
    totalWeight w vs = ∑ v ∈ vs.toFinset, w v := by
  induction vs with
  | nil => simp [totalWeight]
  | cons v vs ih =>
    obtain ⟨hFresh, hRest⟩ := List.nodup_cons.mp h
    have he : v ∉ vs.toFinset := by simpa using hFresh
    rw [List.toFinset_cons, Finset.sum_insert he]
    exact congrArg (w v + ·) (ih hRest)

abbrev WeightedCandidate (n : ℕ) := List (Fin n) × ℝ

def weightedChoice : Option (WeightedCandidate n) → Option (WeightedCandidate n) → Option (WeightedCandidate n)
  | none, b => b
  | some a, none => some a
  | some a, some b => if a.2 ≤ b.2 then some b else some a

def MatchesScores (wanted : Option (WeightedCandidate n)) (available : WeightedCandidate n → Prop) : Prop :=
  match wanted with
  | none => ¬ ∃ a, available a
  | some a => available a ∧ ∀ b, available b → b.2 ≤ a.2

theorem weightedChoice_scores {a b : Option (WeightedCandidate n)} {A B : WeightedCandidate n → Prop}
    (ha : MatchesScores a A) (hb : MatchesScores b B) :
    MatchesScores (weightedChoice a b) (fun c => A c ∨ B c) := by
  cases a with
  | none =>
    cases b with
    | none =>
      rintro ⟨c, hc | hc⟩
      · exact ha ⟨c, hc⟩
      · exact hb ⟨c, hc⟩
    | some b =>
      refine ⟨Or.inr hb.1, fun c h => ?_⟩
      rcases h with h | h
      · exact (ha ⟨c, h⟩).elim
      · exact hb.2 c h
  | some a =>
    cases b with
    | none =>
      refine ⟨Or.inl ha.1, fun c h => ?_⟩
      rcases h with h | h
      · exact ha.2 c h
      · exact (hb ⟨c, h⟩).elim
    | some b =>
      by_cases h : a.2 ≤ b.2
      · simp only [weightedChoice, ite_eq_left h]
        exact ⟨Or.inr hb.1, fun c hc => hc.elim (fun h' => (ha.2 c h').trans h) (hb.2 c)⟩
      · simp only [weightedChoice, ite_eq_right h]
        exact ⟨Or.inl ha.1, fun c hc => hc.elim (ha.2 c) (fun h' => (hb.2 c h').trans (le_of_not_ge h))⟩

def weightedScan (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (w : Fin n → ℝ) :
    List (Fin n) → Counted (Option (WeightedCandidate n))
  | [] => ⟨none, 2⟩
  | p :: ps =>
    let here := prepare p
    let result := weightedAt here.out w
    let others := weightedScan prepare w ps
    ⟨weightedChoice result.out others.out, here.steps + result.steps + others.steps + 9⟩

theorem weightedScan_scores (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (w : Fin n → ℝ)
    (ps : List (Fin n)) : MatchesScores (weightedScan prepare w ps).out
      (fun r => ∃ p ∈ ps, (weightedAt (prepare p).out w).out = some r) := by
  induction ps with
  | nil => simp [weightedScan, MatchesScores]
  | cons p ps ih =>
    have hHere := show MatchesScores (weightedAt (prepare p).out w).out
      (fun r => (weightedAt (prepare p).out w).out = some r) from by
        cases h : (weightedAt (prepare p).out w).out <;> simp [MatchesScores, h]
    have hUnion := weightedChoice_scores hHere ih
    have hP : (fun r => ∃ q ∈ p :: ps, (weightedAt (prepare q).out w).out = some r) =
        fun r => (weightedAt (prepare p).out w).out = some r ∨
          ∃ q ∈ ps, (weightedAt (prepare q).out w).out = some r := by
      funext r
      apply propext
      simp [List.mem_cons, exists_eq_or_imp]
    rw [hP]
    exact hUnion

theorem weightedScan_steps (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (w : Fin n → ℝ)
    (ps : List (Fin n)) :
    (weightedScan prepare w ps).steps ≤
      (ps.map fun p => (prepare p).steps + 42 * (prepare p).out.size +
        12 * (prepare p).out.dag.arcCount + 32).sum + 2 := by
  induction ps with
  | nil => simp [weightedScan]
  | cons p ps ih =>
    have h := weightedAt_steps (prepare p).out w
    simp only [weightedScan, List.map_cons, List.sum_cons]
    omega

def weightedSolve (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p))
    (w : Fin n → ℝ) : Counted (Option (WeightedCandidate n)) := weightedScan prepare w (List.finRange n)

theorem weightedSolve_correct (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) (w : Fin n → ℝ) :
    match (weightedSolve P prepare w).out with
    | none => ¬ ∃ s : Finset (Fin n), 3 ≤ s.card ∧ InEmptyConvexPosition P s
    | some (vs, score) =>
        vs.Nodup ∧ CCW P vs ∧ 3 ≤ vs.length ∧ InEmptyConvexPosition P vs.toFinset ∧
        score = totalWeight w vs ∧
        ∀ s : Finset (Fin n), 3 ≤ s.card → InEmptyConvexPosition P s → (∑ v ∈ s, w v) ≤ score := by
  let Q := sheared P
  have hGQ : GeneralPosition Q := (generalPosition_sheared_iff P).mpr hGP
  have hScan := weightedScan_scores prepare w (List.finRange n)
  have hReach (s : Finset (Fin n)) (hL : 3 ≤ s.card) (hS : InEmptyConvexPosition P s) :
      ∃ p r, (weightedAt (prepare p).out w).out = some r ∧ (∑ v ∈ s, w v) ≤ r.2 := by
    obtain ⟨p, qs, hc, hl, he, _⟩ := empty_subset_clique Q (sheared_x_injective P) hGQ s
      ((emptyPosition_sheared_iff P s).mpr hS) hL
    have hAt := weightedAt_spec (prepare p).out w hGQ
    cases h : (weightedAt (prepare p).out w).out with
    | none => rw [h] at hAt; exact (hAt ⟨qs, hl, hc⟩).elim
    | some r =>
      rw [h] at hAt
      have hNo := anchored_nodup_of_angular (clique_angular hc)
      have hBound := hAt.2.2.2.2.2 qs hl hc
      rw [totalWeight_eq_sum w _ hNo, he] at hBound
      exact ⟨p, r, h, hBound⟩
  change MatchesScores (weightedSolve P prepare w).out
    (fun r => ∃ p ∈ List.finRange n, (weightedAt (prepare p).out w).out = some r) at hScan
  cases he : (weightedSolve P prepare w).out with
  | none =>
    rw [he] at hScan
    rintro ⟨s, hl, hs⟩
    obtain ⟨p, r, h, _⟩ := hReach s hl hs
    exact hScan ⟨r, p, List.mem_finRange p, h⟩
  | some r =>
    rw [he] at hScan
    obtain ⟨⟨p, _, hp⟩, hBest⟩ := hScan
    have hAt := weightedAt_spec (prepare p).out w hGQ
    rw [hp] at hAt
    obtain ⟨hNo, hCcw, hEmpty, hLen, hScore, _⟩ := hAt
    refine ⟨hNo, (ccw_sheared_iff P _).mp hCcw, hLen, (emptyPosition_sheared_iff P _).mp hEmpty,
      hScore, ?_⟩
    intro s hs h
    obtain ⟨q, other, hq, hBound⟩ := hReach s hs h
    exact hBound.trans (hBest other ⟨q, List.mem_finRange q, hq⟩)

end
end ConvexLean.EmptyDagSolve
