import ConvexLean.PolygonArea
import ConvexLean.Cost

/-! A score carries a shared reverse chain. Appending an entering edge
adds one determinant and one list cell, and the final chain is recovered
only after the winning input is chosen. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open PolygonArea (det pathDet)

variable {Vertex InputPort OutputPort : Type*}

def chainSum (v : Vertex → Point) : List Vertex → ℝ
  | [] => 0
  | x :: xs => pathDet (v x) (xs.map v)

private theorem pathDet_at_end (u v w : Point) (ps : List Point) :
    pathDet u (ps ++ [v, w]) = pathDet u (ps ++ [v]) + det v w := by
  induction ps generalizing u with
  | nil => simp [pathDet]
  | cons x xs ih => simp [pathDet, ih, add_assoc]

theorem chainSum_at_end (vectors : Vertex → Point) (vs : List Vertex) (u v : Vertex) :
    chainSum vectors (vs ++ [u, v]) = chainSum vectors (vs ++ [u]) + det (vectors u) (vectors v) := by
  cases vs with
  | nil => simp [chainSum, pathDet]
  | cons a as => simpa [chainSum] using pathDet_at_end (vectors a) (vectors u) (vectors v) (as.map vectors)

structure Prefix (Vertex : Type*) where
  last : Vertex
  earlier : List Vertex
  score : ℝ

def Prefix.word (p : Prefix Vertex) : List Vertex := p.earlier.reverse ++ [p.last]

def Prefix.initial (u : Vertex) : Prefix Vertex := ⟨u, [], 0⟩

def Prefix.extend (vectors : Vertex → Point) (v : Vertex) (p : Prefix Vertex) : Counted (Prefix Vertex) :=
  ⟨⟨v, p.last :: p.earlier, p.score + det (vectors p.last) (vectors v)⟩, 16⟩

theorem Prefix.extend_word (vectors : Vertex → Point) (v : Vertex) (p : Prefix Vertex) :
    (p.extend vectors v).out.word = p.word ++ [v] := by
  simp [Prefix.word, Prefix.extend, List.append_assoc]

def Prefix.Valid (vectors : Vertex → Point) (p : Prefix Vertex) : Prop := p.score = chainSum vectors p.word

theorem Prefix.initial_valid (vectors : Vertex → Point) (u : Vertex) : (initial u).Valid vectors := rfl

theorem Prefix.extend_valid (vectors : Vertex → Point) (v : Vertex) (p : Prefix Vertex) (h : p.Valid vectors) :
    (p.extend vectors v).out.Valid vectors := by
  change p.score + det (vectors p.last) (vectors v) = chainSum vectors (p.extend vectors v).out.word
  rw [p.extend_word vectors v, h]
  simpa [Prefix.word, List.append_assoc] using (chainSum_at_end vectors p.earlier.reverse p.last v).symm

def Prefix.recover (p : Prefix Vertex) : Counted (List Vertex) := ⟨(p.last :: p.earlier).reverse, 4 * (p.earlier.length + 1) + 2⟩

theorem Prefix.recover_spec (p : Prefix Vertex) :
    p.recover.out = p.word ∧ p.recover.steps = 4 * p.word.length + 2 := by
  simp [Prefix.recover, Prefix.word]

structure Ports (Vertex InputPort OutputPort : Type*) where
  arrive : InputPort → Vertex
  depart : OutputPort → Vertex
  cross : OutputPort → InputPort → Prop
  localMatch : InputPort → OutputPort → Prop
  match_vertex : ∀ i o, localMatch i o → arrive i = depart o

def Ports.InputWords (G : Ports Vertex InputPort OutputPort) (outputs : OutputPort → List Vertex → Prop)
    (i : InputPort) (word : List Vertex) : Prop :=
  ∃ o prior, G.cross o i ∧ outputs o prior ∧ word = prior ++ [G.arrive i]

def Ports.OutputWords (G : Ports Vertex InputPort OutputPort) (inputs : InputPort → List Vertex → Prop)
    (allowStart : Bool) (o : OutputPort) (word : List Vertex) : Prop :=
  (allowStart = true ∧ word = [G.depart o]) ∨ ∃ i, G.localMatch i o ∧ inputs i word

structure Optimal (vectors : Vertex → Point) (tail : Vertex) (eligible : List Vertex → Prop)
    (p : Prefix Vertex) : Prop where
  last : p.last = tail
  valid : p.Valid vectors
  admissible : eligible p.word
  maximum : ∀ qs, eligible qs → chainSum vectors qs ≤ p.score

def Best (vectors : Vertex → Point) (tail : Vertex) (eligible : List Vertex → Prop) : Option (Prefix Vertex) → Prop
  | none => ∀ qs, ¬ eligible qs
  | some p => Optimal vectors tail eligible p

def ScoreBest (score : OutputPort → Option ℝ) (eligible : OutputPort → Prop) : Option OutputPort → Prop
  | none => ∀ o r, eligible o → score o ≠ some r
  | some o => eligible o ∧ ∃ r, score o = some r ∧ ∀ w s, eligible w → score w = some s → s ≤ r

def Ports.crossScore (G : Ports Vertex InputPort OutputPort) (vectors : Vertex → Point)
    (states : OutputPort → Option (Prefix Vertex)) (i : InputPort) (o : OutputPort) : Option ℝ :=
  (states o).map fun p => p.score + det (vectors (G.depart o)) (vectors (G.arrive i))

def Ports.followWrite (G : Ports Vertex InputPort OutputPort) (vectors : Vertex → Point)
    (states : OutputPort → Option (Prefix Vertex)) (i : InputPort) (winner : Option OutputPort) :
    Counted (Option (Prefix Vertex)) :=
  match winner with
  | none => ⟨none, 4⟩
  | some o => match states o with
    | none => ⟨none, 8⟩
    | some w =>
      let next := w.extend vectors (G.arrive i)
      ⟨some next.out, next.steps + 8⟩

theorem Ports.followWrite_steps (G : Ports Vertex InputPort OutputPort) (vectors : Vertex → Point)
    (states : OutputPort → Option (Prefix Vertex)) (i : InputPort) (winner : Option OutputPort) :
    (G.followWrite vectors states i winner).steps ≤ 24 := by
  cases winner with
  | none => simp [followWrite]
  | some o => cases h : states o <;> simp [followWrite, h, Prefix.extend]

theorem Ports.followWrite_correct (G : Ports Vertex InputPort OutputPort) (vectors : Vertex → Point)
    (states : OutputPort → Option (Prefix Vertex)) (outputs : OutputPort → List Vertex → Prop)
    (hTail : ∀ o qs, outputs o qs → ∃ before, qs = before ++ [G.depart o])
    (hStates : ∀ o, Best vectors (G.depart o) (outputs o) (states o))
    (i : InputPort) (winner : Option OutputPort)
    (hWinner : ScoreBest (G.crossScore vectors states i) (fun o => G.cross o i) winner) :
    Best vectors (G.arrive i) (G.InputWords outputs i) (G.followWrite vectors states i winner).out := by
  cases winner with
  | none =>
    rintro _ ⟨o, prior, hCross, hPrefix, rfl⟩
    have hState := hStates o
    cases ho : states o with
    | none => rw [ho] at hState; exact hState prior hPrefix
    | some w =>
      exact hWinner o (w.score + det (vectors (G.depart o)) (vectors (G.arrive i))) hCross
        (by simp [crossScore, ho])
  | some o =>
    obtain ⟨hCross, r, hr, hMax⟩ := hWinner
    have hState := hStates o
    cases ho : states o with
    | none => simp [crossScore, ho] at hr
    | some w =>
      rw [ho] at hState
      have h := show Optimal vectors (G.depart o) (outputs o) w from hState
      have hr' : r = w.score + det (vectors (G.depart o)) (vectors (G.arrive i)) := by
        simpa [crossScore, ho, eq_comm] using hr
      simp only [followWrite, ho, Best]
      refine ⟨rfl, w.extend_valid _ _ h.valid, ?_, ?_⟩
      · rw [w.extend_word]
        exact ⟨o, w.word, hCross, h.admissible, rfl⟩
      · rintro _ ⟨o', qs, hCross', hQ, rfl⟩
        have hOther := hStates o'
        cases hOtherState : states o' with
        | none => rw [hOtherState] at hOther; exact (hOther qs hQ).elim
        | some w' =>
          rw [hOtherState] at hOther
          have hOther := show Optimal vectors (G.depart o') (outputs o') w' from hOther
          obtain ⟨before, rfl⟩ := hTail o' qs hQ
          have hm := hOther.maximum _ hQ
          have hBest := hMax o' (w'.score + det (vectors (G.depart o')) (vectors (G.arrive i))) hCross'
            (by simp [crossScore, hOtherState])
          rw [hr'] at hBest
          simp only [List.append_assoc, List.singleton_append, chainSum_at_end]
          change _ ≤ w.score + det (vectors w.last) (vectors (G.arrive i))
          rw [h.last]
          exact (add_le_add hm le_rfl).trans hBest

end ConvexLean.AreaRecurrence
