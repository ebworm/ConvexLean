import ConvexLean.SparseCutArcs

/-! Materialize the epsilon choices and labeled copies of the sparse
    clique DAG once the first compatible entry of each input is supplied. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open Cost (Counted)
open DyadicCuts

inductive Node (H : ℕ)
  | source
  | sink
  | initial (vertex : ℕ)
  | arrived (vertex : ℕ) (input : Port H)
  | choice (vertex index : ℕ)
  | auxiliary (port : Port H)
  deriving DecidableEq

def Node.label {H : ℕ} : Node H → Option ℕ
  | .initial v | .arrived v _ => some v
  | _ => none

abbrev Edge (H : ℕ) := Node H × Node H

def optionEdge {H : ℕ} (first : Node H) (next : Option (Node H)) : List (Edge H) :=
  (next.map (first,·)).toList

theorem optionEdge_length {H : ℕ} (first : Node H) (next : Option (Node H)) :
    (optionEdge first next).length ≤ 1 := Option.length_toList_le

def choiceEntry (v count : ℕ) (idx : Option ℕ) : Option (Node H) :=
  idx.bind fun i => if i < count then some (.choice v i) else none

def choices {H : ℕ} (v : ℕ) : ℕ → List (AtVertex H) → List (Edge H)
  | _, [] => []
  | j, e :: es =>
    (.choice v j,.auxiliary e.port) ::
      ((if es.isEmpty then [] else [(.choice v j,.choice v (j+1))]) ++ choices v (j+1) es)

theorem choices_length {H : ℕ} (v j : ℕ) (ports : List (AtVertex H)) :
    (choices v j ports).length ≤ 2*ports.length := by
  induction ports generalizing j with
  | nil => rfl
  | cons a as ih =>
    have hh := ih (j+1)
    cases he : as.isEmpty
    · simp [choices,he] at ⊢
      omega
    · simp [choices,he] at ⊢
      omega

def inputEdges {H : ℕ} (v count : ℕ) (entry : Port H → Option ℕ) (p : AtVertex H) :
    List (Edge H) :=
  [(.auxiliary p.port,.arrived v p.port),(.arrived v p.port,.sink)] ++
    optionEdge (.arrived v p.port) (choiceEntry v count (entry p.port))

theorem inputEdges_length {H : ℕ} (v count : ℕ) (entry : Port H → Option ℕ) (p : AtVertex H) :
    (inputEdges v count entry p).length ≤ 3 := by
  have hh := optionEdge_length (Node.arrived v p.port) (choiceEntry v count (entry p.port))
  simp only [inputEdges,List.length_append,List.length_cons,List.length_nil]
  omega

def vertexEdges {H : ℕ} (allowShort : Bool) (v : ℕ) (entry : Port H → Option ℕ)
    (outs ins : List (AtVertex H)) : List (Edge H) :=
  [(.source,.initial v)] ++ (if allowShort then [(.initial v,.sink)] else []) ++
    optionEdge (.initial v) (choiceEntry v outs.length (some 0)) ++
    ins.flatMap (inputEdges v outs.length entry) ++ choices v 0 outs

theorem vertexEdges_length {H : ℕ} (allowShort : Bool) (v : ℕ) (entry : Port H → Option ℕ)
    (outs ins : List (AtVertex H)) :
    (vertexEdges allowShort v entry outs ins).length ≤ 3 + 3*ins.length + 2*outs.length := by
  have hI : (ins.flatMap (inputEdges v outs.length entry)).length ≤ 3*ins.length := by
    induction ins with
    | nil => rfl
    | cons a as ih =>
      have h := inputEdges_length v outs.length entry a
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  have hO := choices_length v 0 outs
  have hE := optionEdge_length (Node.initial (H := H) v) (choiceEntry v outs.length (some 0))
  cases allowShort <;> simp only [vertexEdges,List.length_append,List.length_cons,List.length_nil,
    Bool.false_eq_true,ite_false,ite_true] <;> omega

def assemble {H : ℕ} (n : ℕ) (allowShort : Bool) (runs : List (Result H)) (ports : Lists H)
    (entry : ℕ → Port H → Option ℕ) : Counted (List (Edge H)) :=
  let auxiliary := allArcs runs
  let localEdges := (List.range n).flatMap fun v =>
    vertexEdges allowShort v (entry v) (ports.leftPorts.getD v []) (ports.rightPorts.getD v [])
  let start := if allowShort then [(Node.source,Node.sink)] else []
  ⟨start ++ (auxiliary.out.map fun e => (Node.auxiliary e.1,Node.auxiliary e.2)) ++ localEdges,
    auxiliary.steps + 8*auxiliary.out.length + 24*localEdges.length + 16*n + 8⟩

end ConvexLean.CutSchedule.SparseCutRuns
