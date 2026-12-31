import ConvexLean.OrdinarySuffix

/-! The emission-to-emission states for ordinary anchored polygons. -/

namespace ConvexLean.OrdinaryDAG

open PathRepresentation
open RaySearch (Terrain)

variable {n : ℕ}

noncomputable def key (T : Terrain (Fin n)) (u v : Fin n) : ℝ := slope (T.pt u) (T.pt v)

def Continue (T : Terrain (Fin n)) (u v : Fin n) : List (Fin n) → Prop
  | [] => True
  | w :: ws => v < w ∧ key T u v < key T v w ∧ Continue T v w ws

def Word (T : Terrain (Fin n)) : List (Fin n) → Prop
  | u :: v :: vs => u < v ∧ Continue T u v vs
  | _ => False

inductive Node (n : ℕ)
  | source
  | sink
  | first (v : Fin n)
  | turned (previous current : Fin n)
  deriving DecidableEq

def Node.label : Node n → Option (Fin n)
  | .source | .sink => none
  | .first v | .turned _ v => some v

def Node.rank : Node n → ℕ
  | .source => 0
  | .sink => n + 1
  | .first v | .turned _ v => v.val + 1

inductive Step (T : Terrain (Fin n)) : Node n → Node n → Prop
  | start (u : Fin n) : Step T .source (.first u)
  | second {u v : Fin n} (h : u < v) : Step T (.first u) (.turned u v)
  | advance {u v w : Fin n} (h : v < w) (hTurn : key T u v < key T v w) :
    Step T (.turned u v) (.turned v w)
  | finish (u v : Fin n) : Step T (.turned u v) .sink

theorem Step.rank {T : Terrain (Fin n)} {a b : Node n} (h : Step T a b) : a.rank < b.rank := by
  cases h with
  | start v => exact Nat.zero_lt_succ _
  | second h => exact Nat.succ_lt_succ h
  | advance h _ => exact Nat.succ_lt_succ h
  | finish u v => exact Nat.succ_lt_succ v.isLt

def contracted (T : Terrain (Fin n)) : LabeledDAG (Node n) (Fin n) where
  arc := Step T
  rank := Node.rank
  advances := Step.rank
  label := Node.label
  source := .source
  sink := .sink
  source_ne_sink := by intro h; cases h
  source_empty := rfl
  sink_empty := rfl

def suffixNodes (v : Fin n) : List (Fin n) → List (Node n)
  | [] => [.sink]
  | w :: ws => .turned v w :: suffixNodes w ws

@[simp] theorem suffixNodes_read (T : Terrain (Fin n)) (v : Fin n) (ws : List (Fin n)) :
    (contracted T).read (suffixNodes v ws) = ws := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih =>
    change w :: (contracted T).read (suffixNodes w ws) = w :: ws
    rw [ih]

private theorem sink_walk (T : Terrain (Fin n)) {xs : List (Node n)}
    (h : Walk (Step T) .sink .sink xs) : xs = [] := by
  cases h with
  | nil => rfl
  | cons he _ => cases he

theorem continuation_walk (T : Terrain (Fin n)) {u v : Fin n} {ws : List (Fin n)}
    (h : Continue T u v ws) : Walk (Step T) (.turned u v) .sink (suffixNodes v ws) := by
  induction ws generalizing u v with
  | nil => exact .cons (.finish u v) (.nil _)
  | cons w ws ih =>
    exact .cons (.advance h.1 h.2.1) (ih h.2.2)

theorem continuation_read (T : Terrain (Fin n)) {u v : Fin n} {nodes : List (Node n)}
    (h : Walk (Step T) (.turned u v) .sink nodes) :
    ∃ ws, Continue T u v ws ∧ nodes = suffixNodes v ws := by
  induction nodes generalizing u v with
  | nil => cases h
  | cons node nodes ih =>
    cases h with
    | cons hStep hTail =>
      cases hStep with
      | finish u v => exact ⟨[], trivial, by simp [suffixNodes, sink_walk T hTail]⟩
      | @advance u v w hRight hTurn =>
        obtain ⟨ws, hWs, rfl⟩ := ih hTail
        exact ⟨w :: ws, ⟨hRight, hTurn, hWs⟩, rfl⟩

def verticesOfWord : List (Fin n) → List (Node n)
  | a :: b :: vs => .first a :: .turned a b :: suffixNodes b vs
  | _ => []

private theorem source_walk_read (T : Terrain (Fin n)) {xs : List (Node n)}
    (h : (contracted T).Path xs) :
    ∃ vs, Word T vs ∧ xs = verticesOfWord vs ∧ (contracted T).read xs = vs := by
  change Walk (Step T) .source .sink xs at h
  cases h with
  | cons hArc hTail =>
    cases hArc with
    | start a =>
      cases hTail with
      | cons hArc hRest =>
        cases hArc with
        | @second a b hr =>
          obtain ⟨vs, hVs, rfl⟩ := continuation_read T hRest
          refine ⟨a :: b :: vs, ⟨hr, hVs⟩, rfl, ?_⟩
          change a :: b :: (contracted T).read (suffixNodes b vs) = a :: b :: vs
          rw [suffixNodes_read]

theorem contracted_represents (T : Terrain (Fin n)) : (contracted T).Represents (Word T) := by
  intro vs
  constructor
  · rintro ⟨xs, hx, hr⟩
    obtain ⟨word, hw, _, he⟩ := source_walk_read T hx
    exact (he.symm.trans hr) ▸ hw
  · intro h
    cases vs with
    | nil => exact h.elim
    | cons a tail =>
      cases tail with
      | nil => exact h.elim
      | cons b vs =>
        refine ⟨verticesOfWord (a :: b :: vs), .cons (.start a) (.cons (.second h.1) (continuation_walk T h.2)), ?_⟩
        change a :: b :: (contracted T).read (suffixNodes b vs) = a :: b :: vs
        rw [suffixNodes_read]

theorem contracted_unambiguous (T : Terrain (Fin n)) : (contracted T).Unambiguous := by
  intro xs ys hx hy he
  obtain ⟨left, _, hX, hReadX⟩ := source_walk_read T hx
  obtain ⟨right, _, hY, hReadY⟩ := source_walk_read T hy
  rw [hReadX, hReadY] at he
  exact hX.trans ((congrArg verticesOfWord he).trans hY.symm)

end ConvexLean.OrdinaryDAG
