import ConvexLean.OrderedGraph
import ConvexLean.PathRepresentation
import Mathlib.Order.Fin.Basic

/-! The emission-to-emission graph for Section 3.3. Its arcs contract the
choice list, connection route, and arrival port between consecutive letters. -/

namespace ConvexLean.CliquePrefix

open OrderedGraph PathRepresentation

variable {n : ℕ}

structure Groups (G : OrderedGraph (Fin n)) where
  input : Fin n → Fin n → Fin n
  output : Fin n → Fin n → Fin n
  same_row : ∀ {x x' v w}, G.edge x v → G.edge x' v → G.edge v w →
    input v x = input v x' → (G.edge x w ↔ G.edge x' w)
  same_column : ∀ {x v w w'}, G.edge x v → G.edge v w → G.edge v w' →
    output v w = output v w' → (G.edge x w ↔ G.edge x w')

variable {G : OrderedGraph (Fin n)} (groups : Groups G)

/-- The compatibility test may read any representative of either group. -/
def Groups.Compatible (v input output : Fin n) : Prop :=
  ∃ x w, G.edge x v ∧ G.edge v w ∧ groups.input v x = input ∧
    groups.output v w = output ∧ G.edge x w

theorem compatible_iff {x v w : Fin n} (hx : G.edge x v) (hw : G.edge v w) :
    groups.Compatible v (groups.input v x) (groups.output v w) ↔ G.edge x w := by
  constructor
  · rintro ⟨x', w', hx', hw', hi, ho, he⟩
    exact (groups.same_column hx hw' hw ho).mp ((groups.same_row hx' hx hw' hi).mp he)
  · intro h
    exact ⟨x, w, hx, hw, rfl, rfl, h⟩

inductive Node (n : ℕ)
  | source
  | sink
  | initial (v : Fin n)
  | arrived (v group : Fin n)
  deriving DecidableEq, Repr

namespace Node

def label : Node n → Option (Fin n)
  | .source | .sink => none
  | .initial v | .arrived v _ => some v

def rank : Node n → ℕ
  | .source => 0
  | .sink => n + 1
  | .initial v | .arrived v _ => v.val + 1

end Node

inductive Step (groups : Groups G) : Node n → Node n → Prop
  | empty : Step groups .source .sink
  | start (v : Fin n) : Step groups .source (.initial v)
  | stopInitial (v : Fin n) : Step groups (.initial v) .sink
  | stopArrived (v i : Fin n) : Step groups (.arrived v i) .sink
  | fromInitial {v w : Fin n} : G.edge v w →
    Step groups (.initial v) (.arrived w (groups.input w v))
  | fromArrived {x v w : Fin n} (h₁ : G.edge x v) (h₂ : G.edge v w) (h₃ : G.edge x w) :
    Step groups (.arrived v (groups.input v x)) (.arrived w (groups.input w v))

theorem step_rank {u v : Node n} (h : Step groups u v) : u.rank < v.rank := by
  cases h with
  | empty => exact Nat.zero_lt_succ _
  | start a => exact Nat.zero_lt_succ _
  | stopInitial a => exact Nat.succ_lt_succ a.isLt
  | stopArrived a i => exact Nat.succ_lt_succ a.isLt
  | fromInitial h => exact Nat.succ_lt_succ (G.edge_lt h)
  | fromArrived _ h _ => exact Nat.succ_lt_succ (G.edge_lt h)

/-- A labeled DAG with the vertex choices and connection routes contracted. -/
def dag : LabeledDAG (Node n) (Fin n) where
  arc := Step groups
  rank := Node.rank
  advances := step_rank groups
  label := Node.label
  source := .source
  sink := .sink
  source_ne_sink := by intro h; cases h
  source_empty := rfl
  sink_empty := rfl

private theorem sink_walk {xs : List (Node n)} (h : Walk (Step groups) .sink .sink xs) : xs = [] := by
  cases h with
  | nil => rfl
  | cons hs _ => cases hs

private theorem from_copy {x v : Fin n} {node : Node n} (hx : G.edge x v)
    (hs : Step groups (.arrived v (groups.input v x)) node) :
    node = .sink ∨ ∃ w, node = .arrived w (groups.input w v) ∧ G.edge v w ∧ G.edge x w := by
  generalize hi : groups.input v x = i at hs
  cases hs with
  | stopArrived => exact Or.inl rfl
  | fromArrived h₁ h₂ h₃ =>
    exact Or.inr ⟨_, rfl, h₂, (groups.same_row hx h₁ h₂ hi).mpr h₃⟩

/-- The destination nodes after emitting `v`; the final destination is the sink. -/
def restNodes (v : Fin n) : List (Fin n) → List (Node n)
  | [] => [.sink]
  | w :: ws => .arrived w (groups.input w v) :: restNodes w ws

def wordNodes : List (Fin n) → List (Node n)
  | [] => [.sink]
  | v :: vs => .initial v :: restNodes groups v vs

@[simp] theorem read_restNodes (v : Fin n) (vs : List (Fin n)) :
    (dag groups).read (restNodes groups v vs) = vs := by
  induction vs generalizing v with
  | nil => rfl
  | cons w ws ih =>
    change w :: (dag groups).read (restNodes groups w ws) = w :: ws
    rw [ih]

@[simp] theorem read_wordNodes (word : List (Fin n)) :
    (dag groups).read (wordNodes groups word) = word := by
  cases word with
  | nil => rfl
  | cons v vs =>
    change v :: (dag groups).read (restNodes groups v vs) = v :: vs
    rw [read_restNodes]

private theorem clique_cons_from_continuation (hX : G.Capped) {x v w : Fin n} {ws : List (Fin n)}
    (hxv : G.edge x v) (hxw : G.edge x w) (hTail : G.Clique (v :: w :: ws)) :
    G.Clique (x :: v :: w :: ws) := by
  obtain ⟨hV, hW⟩ := List.pairwise_cons.mp hTail
  refine List.pairwise_cons.mpr ⟨?_, hTail⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hxv
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hxw
  have hvw := hV w (by simp)
  have hwz := (List.pairwise_cons.mp hW).1 z hz
  exact hX (G.edge_lt hxv) (G.edge_lt hvw) (G.edge_lt hwz) hxw
    (hV z (List.mem_cons_of_mem _ hz))

private theorem copy_sound (hX : G.Capped) {x v : Fin n} (hx : G.edge x v) {xs : List (Node n)}
    (h : Walk (Step groups) (.arrived v (groups.input v x)) .sink xs) :
    ∃ vs, xs = restNodes groups v vs ∧ G.Clique (x :: v :: vs) := by
  induction xs generalizing x v with
  | nil => cases h
  | cons node xs ih =>
    cases h with
    | cons hs ht =>
      rcases from_copy groups hx hs with rfl | ⟨w, rfl, hvw, hxw⟩
      · have he := sink_walk groups ht
        exact ⟨[], by simp [restNodes, he], by simp [OrderedGraph.Clique, hx]⟩
      · obtain ⟨ws, he, hc⟩ := ih hvw ht
        exact ⟨w :: ws, by simp [restNodes, he], clique_cons_from_continuation hX hx hxw hc⟩

private theorem copy_complete {x v : Fin n} {vs : List (Fin n)} (h : G.Clique (x :: v :: vs)) :
    Walk (Step groups) (.arrived v (groups.input v x)) .sink (restNodes groups v vs) := by
  induction vs generalizing x v with
  | nil => exact .cons (.stopArrived _ _) (.nil _)
  | cons w ws ih =>
    obtain ⟨hx, hv⟩ := List.pairwise_cons.mp h
    exact .cons (.fromArrived (hx v (by simp)) ((List.pairwise_cons.mp hv).1 w (by simp))
      (hx w (by simp))) (ih hv)

private theorem initial_sound (hX : G.Capped) {v : Fin n} {xs : List (Node n)}
    (h : Walk (Step groups) (.initial v) .sink xs) :
    ∃ vs, xs = restNodes groups v vs ∧ G.Clique (v :: vs) := by
  cases h with
  | cons hs ht =>
    cases hs with
    | stopInitial =>
      have he := sink_walk groups ht
      exact ⟨[], by simp [restNodes, he], by simp [OrderedGraph.Clique]⟩
    | fromInitial hvw =>
      obtain ⟨ws, rfl, hc⟩ := copy_sound groups hX hvw ht
      exact ⟨_ :: ws, rfl, hc⟩

private theorem initial_complete {v : Fin n} {vs : List (Fin n)} (h : G.Clique (v :: vs)) :
    Walk (Step groups) (.initial v) .sink (restNodes groups v vs) := by
  cases vs with
  | nil => exact .cons (.stopInitial _) (.nil _)
  | cons w ws => exact .cons (.fromInitial ((List.pairwise_cons.mp h).1 w (by simp))) (copy_complete groups h)

/-- Each source-to-sink path has exactly the canonical emission nodes of its clique word. -/
theorem path_iff (hX : G.Capped) (xs : List (Node n)) :
    (dag groups).Path xs ↔ ∃ word, xs = wordNodes groups word ∧ G.Clique word := by
  constructor
  · intro h
    change Walk (Step groups) .source .sink xs at h
    cases h with
    | cons hs ht =>
      cases hs with
      | empty =>
        have he := sink_walk groups ht
        exact ⟨[], by simp [wordNodes, he], by simp [OrderedGraph.Clique]⟩
      | start v =>
        obtain ⟨vs, rfl, hc⟩ := initial_sound groups hX ht
        exact ⟨v :: vs, rfl, hc⟩
  · rintro ⟨word, rfl, hc⟩
    cases word with
    | nil => exact .cons .empty (.nil _)
    | cons v vs => exact .cons (.start v) (initial_complete groups hc)

theorem represents_cliques (hX : G.Capped) : (dag groups).Represents G.Clique := by
  intro w
  constructor
  · rintro ⟨xs, hx, hr⟩
    obtain ⟨word, rfl, hc⟩ := (path_iff groups hX xs).mp hx
    rw [read_wordNodes] at hr
    exact hr ▸ hc
  · intro hc
    exact ⟨wordNodes groups w, (path_iff groups hX _).mpr ⟨w, rfl, hc⟩, read_wordNodes groups w⟩

theorem unambiguous (hX : G.Capped) : (dag groups).Unambiguous := by
  intro xs ys hx hy he
  obtain ⟨u, rfl, _⟩ := (path_iff groups hX xs).mp hx
  obtain ⟨v, rfl, _⟩ := (path_iff groups hX ys).mp hy
  simpa using congrArg (wordNodes groups) (by simpa using he : u = v)

end ConvexLean.CliquePrefix
