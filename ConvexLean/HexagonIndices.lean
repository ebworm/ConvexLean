import ConvexLean.HexagonRepresentation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Recovering a tight hexagon's indices from an unordered group subset. -/

namespace ConvexLean.PathRepresentation.Hexagons

open scoped List

abbrev Triple := ℕ × ℕ × ℕ

def indexAt (x : Triple) (g : Fin 6) : ℕ :=
  match g.val with
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2
  | 3 => x.1 + x.2.1
  | 4 => x.2.1 + x.2.2
  | _ => x.2.2 + x.1

def exceptional (s : Finset (Fin 6)) : Prop :=
  s = {0, 1, 3} ∨ s = {1, 2, 4} ∨ s = {0, 2, 5}

instance (s : Finset (Fin 6)) : Decidable (exceptional s) := by unfold exceptional; infer_instance

def determiningTriple (a b c : Fin 6) : Prop := a < b ∧ b < c ∧ ¬ exceptional {a, b, c}

instance (a b c : Fin 6) : Decidable (determiningTriple a b c) := by unfold determiningTriple; infer_instance

theorem recover_three {a b c : Fin 6} (h : determiningTriple a b c) {x y : Triple}
    (ha : indexAt x a = indexAt y a) (hb : indexAt x b = indexAt y b) (hc : indexAt x c = indexAt y c) : x = y := by
  obtain ⟨hab, hbc, hn⟩ := h
  fin_cases a <;> fin_cases b <;> norm_num at hab <;> fin_cases c <;> norm_num at hbc
  all_goals first
    | exact (hn (by decide)).elim
    | (norm_num [indexAt] at ha hb hc; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> omega)

def determines (s : Finset (Fin 6)) : Prop := ∀ x y, (∀ g ∈ s, indexAt x g = indexAt y g) → x = y

private theorem find_determiningTriple : ∀ s : Finset (Fin 6), 3 ≤ s.card → ¬ exceptional s →
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, determiningTriple a b c := by
  decide

private theorem nonexceptional_of_four : ∀ s : Finset (Fin 6), 4 ≤ s.card → ¬ exceptional s := by decide

theorem determines_three (s : Finset (Fin 6)) (hCard : 3 ≤ s.card) (hExc : ¬ exceptional s) : determines s := by
  obtain ⟨a, ha, b, hb, c, hc, ht⟩ := find_determiningTriple s hCard hExc
  exact fun _ _ he => recover_three ht (he a ha) (he b hb) (he c hc)

theorem determines_four (s : Finset (Fin 6)) (hCard : 4 ≤ s.card) : determines s :=
  determines_three s (by omega) (nonexceptional_of_four s hCard)

theorem exceptional_intersect (s t : Finset (Fin 6)) (hs : exceptional s) (ht : exceptional t) : ¬ Disjoint s t := by
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide

theorem splice_tight (x y : Triple) (p q : Fin 6 → ℕ)
    (hRedistribute : ∀ g, p g + q g = indexAt x g + indexAt y g)
    (hp : p 0 + p 1 ≤ p 3 ∧ p 1 + p 2 ≤ p 4 ∧ p 2 + p 0 ≤ p 5)
    (hq : q 0 + q 1 ≤ q 3 ∧ q 1 + q 2 ≤ q 4 ∧ q 2 + q 0 ≤ q 5) :
    ∀ g, indexAt (p 0, p 1, p 2) g = p g := by
  have h0 : p 0 + q 0 = x.1 + y.1 := hRedistribute 0
  have h1 : p 1 + q 1 = x.2.1 + y.2.1 := hRedistribute 1
  have h2 : p 2 + q 2 = x.2.2 + y.2.2 := hRedistribute 2
  have h3 : p 3 + q 3 = (x.1 + x.2.1) + (y.1 + y.2.1) := hRedistribute 3
  have h4 : p 4 + q 4 = (x.2.1 + x.2.2) + (y.2.1 + y.2.2) := hRedistribute 4
  have h5 : p 5 + q 5 = (x.2.2 + x.1) + (y.2.2 + y.1) := hRedistribute 5
  obtain ⟨hp3, hp4, hp5⟩ := hp
  obtain ⟨hq3, hq4, hq5⟩ := hq
  intro g
  fin_cases g
  · rfl
  · rfl
  · rfl
  · change p 0 + p 1 = p 3; omega
  · change p 1 + p 2 = p 4; omega
  · change p 2 + p 0 = p 5; omega

end ConvexLean.PathRepresentation.Hexagons
