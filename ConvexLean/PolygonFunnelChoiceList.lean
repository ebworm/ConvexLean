import ConvexLean.PolygonFunnelArmCandidate

/-! Generate and compare the at most five candidates of a genuine two-arm
funnel. A selected candidate carries its position for the next update. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open BalancedStatus (Balanced size)
open MeetingTree (Tree)
open Cost (Counted)

noncomputable section

variable {n : ℕ}

inductive FunnelChoice (n : ℕ)
  | left (rank : ℕ) (vertex : Fin n)
  | right (rank : ℕ) (vertex : Fin n)
  | cusp (vertex : Fin n)

def FunnelChoice.vertex : FunnelChoice n → Fin n
  | .left _ v => v
  | .right _ v => v
  | .cusp v => v

def cuspCandidateTest (P : Input n) (c firstLeft firstRight p q t : Fin n) : Bool :=
  decide (0 < orient (P.pt c) (P.pt firstLeft) (P.pt t)) &&
    decide (orient (P.pt c) (P.pt firstRight) (P.pt t) < 0) &&
      portalCrossingTest P c t p q

theorem cuspCandidateTest_correct (P : Input n) (c firstLeft firstRight p q t : Fin n) :
    cuspCandidateTest P c firstLeft firstRight p q t = true ↔
      0 < orient (P.pt c) (P.pt firstLeft) (P.pt t) ∧
      orient (P.pt c) (P.pt firstRight) (P.pt t) < 0 ∧
      VisibilityTest.Crosses (P.pt c) (P.pt t) (P.pt p) (P.pt q) := by
  simp [cuspCandidateTest,portalCrossingTest_correct,and_assoc]

def optionalArmChoice (tag : ℕ → Fin n → FunnelChoice n) : Option (ℕ × Fin n) → List (FunnelChoice n)
  | none => []
  | some (k,v) => [tag k v]

theorem optionalArmChoice_length (tag : ℕ → Fin n → FunnelChoice n) (row : Option (ℕ × Fin n)) :
    (optionalArmChoice tag row).length ≤ 1 := by
  cases row with
  | none => simp [optionalArmChoice]
  | some row => cases row; simp [optionalArmChoice]

theorem mem_optionalArmChoice {tag : ℕ → Fin n → FunnelChoice n} {row : Option (ℕ × Fin n)}
    {choice : FunnelChoice n} : choice ∈ optionalArmChoice tag row ↔
    ∃ k v, row = some (k,v) ∧ choice = tag k v := by
  cases row with
  | none => simp [optionalArmChoice]
  | some row => cases row; simp [optionalArmChoice]

def cuspChoice (P : Input n) (c u v p q t : Fin n) : List (FunnelChoice n) :=
  if cuspCandidateTest P c u v p q t then [.cusp c] else []

def twoArmCandidates (P : Input n) (c u v p q t : Fin n) (left right : Tree n) :
    Counted (List (FunnelChoice n)) :=
  let first := armTangentCandidate P c p q t left
  let second := reflectedArmCandidate P c p q t right
  ⟨[.left (size left-1) p,.right (size right-1) q] ++ cuspChoice P c u v p q t ++
      optionalArmChoice .left first.out ++ optionalArmChoice .right second.out,
    first.steps+second.steps+56⟩

theorem twoArmCandidates_length (P : Input n) (c u v p q t : Fin n) (left right : Tree n) :
    (twoArmCandidates P c u v p q t left right).out.length ≤ 5 := by
  have hLeft := optionalArmChoice_length FunnelChoice.left (armTangentCandidate P c p q t left).out
  have hRight := optionalArmChoice_length FunnelChoice.right (reflectedArmCandidate P c p q t right).out
  have hCusp : (cuspChoice P c u v p q t).length ≤ 1 := by unfold cuspChoice; split <;> simp
  simp only [twoArmCandidates,List.length_append,List.length_cons,List.length_nil]
  omega

theorem twoArmCandidates_steps {P : Input n} {left right : Tree n}
    (hLeft : Balanced P left) (hRight : Balanced P right) (c u v p q t : Fin n) :
    (twoArmCandidates P c u v p q t left right).steps ≤
      304*((size left).log2+(size right).log2)+568 := by
  have hl := armTangentCandidate_steps (coordinates := P) hLeft c p q t
  have hr := reflectedArmCandidate_steps (coordinates := P) hRight c p q t
  simp only [twoArmCandidates]
  omega

def minimumFunnelChoice (score : Fin n → ℝ) : List (FunnelChoice n) → Counted (Option (FunnelChoice n))
  | [] => ⟨none,8⟩
  | choice :: choices =>
    let rest := minimumFunnelChoice score choices
    let best := match rest.out with
      | none => choice
      | some other => if score choice.vertex ≤ score other.vertex then choice else other
    ⟨some best,rest.steps+48⟩

def MinimumFunnelChoice (score : Fin n → ℝ) (choices : List (FunnelChoice n)) :
    Option (FunnelChoice n) → Prop
  | none => choices = []
  | some winner => winner ∈ choices ∧ ∀ row ∈ choices, score winner.vertex ≤ score row.vertex

theorem minimumFunnelChoice_verified (score : Fin n → ℝ) (choices : List (FunnelChoice n)) :
    let result := minimumFunnelChoice score choices
    MinimumFunnelChoice score choices result.out ∧ result.steps ≤ 48*choices.length+8 := by
  induction choices with
  | nil => simp [minimumFunnelChoice,MinimumFunnelChoice]
  | cons row rows ih =>
    let rest := minimumFunnelChoice score rows
    have hMin : MinimumFunnelChoice score rows rest.out := ih.1
    have hCost : rest.steps ≤ 48*rows.length+8 := ih.2
    refine ⟨?_,?_⟩
    · change MinimumFunnelChoice score (row :: rows) (some (match rest.out with
        | none => row
        | some other => if score row.vertex ≤ score other.vertex then row else other))
      cases he : rest.out with
      | none =>
        have hNil : rows = [] := by simpa only [he,MinimumFunnelChoice] using hMin
        subst rows
        simp [MinimumFunnelChoice]
      | some other =>
        have hGood : other ∈ rows ∧ ∀ r ∈ rows, score other.vertex ≤ score r.vertex := by
          simpa only [he,MinimumFunnelChoice] using hMin
        change MinimumFunnelChoice score (row :: rows)
          (some (if score row.vertex ≤ score other.vertex then row else other))
        by_cases hBest : score row.vertex ≤ score other.vertex
        · rw [ite_eq_left hBest]
          refine ⟨List.mem_cons_self,?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hh
          · exact le_rfl
          · exact hBest.trans (hGood.2 r hh)
        · rw [ite_eq_right hBest]
          refine ⟨List.mem_cons_of_mem _ hGood.1,?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hh
          · exact le_of_not_ge hBest
          · exact hGood.2 r hh
    · change rest.steps+48 ≤ 48*(row :: rows).length+8
      simp only [List.length_cons,Nat.mul_succ]
      omega

def selectTwoArmParent (P : Input n) (c u v p q t : Fin n) (left right : Tree n)
    (distance : Fin n → ℝ) : Counted (Option (FunnelChoice n)) :=
  let choices := twoArmCandidates P c u v p q t left right
  let selected := minimumFunnelChoice
    (fun x => distance x+euclideanDistance (P.pt x) (P.pt t)) choices.out
  ⟨selected.out,choices.steps+selected.steps+8⟩

theorem selectTwoArmParent_steps {P : Input n} {left right : Tree n}
    (hLeft : Balanced P left) (hRight : Balanced P right) (c u v p q t : Fin n) (distance : Fin n → ℝ) :
    (selectTwoArmParent P c u v p q t left right distance).steps ≤
      304*((size left).log2+(size right).log2)+824 := by
  have hStart := twoArmCandidates_steps hLeft hRight c u v p q t
  have hLen := twoArmCandidates_length P c u v p q t left right
  have hMin := (minimumFunnelChoice_verified (fun x => distance x+euclideanDistance (P.pt x) (P.pt t))
    (twoArmCandidates P c u v p q t left right).out).2
  simp only [selectTwoArmParent]
  omega

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
