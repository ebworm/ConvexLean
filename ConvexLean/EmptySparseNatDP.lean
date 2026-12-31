import ConvexLean.DagLongestNat
import ConvexLean.EmptySparseSpace

/-! The combinatorial phase of the empty-convex-subset solver uses natural
path scores and integer indices into the anchor DAG. -/

namespace ConvexLean.EmptySparseNatDP

open Cost (Counted)
open EmptyDagSolve Projection

variable {n : ℕ} {P : Input n} {p : Fin n}

def weight (A : AnchorDAG P p) (u : Fin A.size) : ℕ :=
  if (A.emit u).isSome then 1 else 0

private theorem weight_cast (A : AnchorDAG P p) (u : Fin A.size) :
    (weight A u : ℝ) = A.weight u := by
  cases A.emit u <;> simp [weight, AnchorDAG.weight, *]

def solveAt (A : AnchorDAG P p) : Counted (Option (List (Fin n))) :=
  let best := A.dag.runNatLongest (weight A) A.target A.source
  match best.out with
  | none => ⟨none, best.steps + 4⟩
  | some nodes =>
    let qs := (A.source :: nodes).filterMap A.emit
    ⟨some (p :: indices qs), best.steps + 8 * (A.source :: nodes).length + 6⟩

theorem solveAt_eq (A : AnchorDAG P p) : solveAt A = EmptyDagSolve.solveAt A := by
  have hw : (fun u => (weight A u : ℝ)) = A.weight := funext (weight_cast A)
  cases h : (A.dag.runLongest A.weight A.target A.source).out <;>
    simp only [solveAt, EmptyDagSolve.solveAt, A.dag.runNatLongest_eq, hw, h]

def runAnchor (prepare : (v : Fin n) → Counted (AnchorDAG P v)) (v : Fin n) :
    Counted (Option (List (Fin n))) :=
  let input := prepare v
  let answer := solveAt input.out
  ⟨answer.out, input.steps + answer.steps⟩

theorem runAnchor_eq (prepare : (v : Fin n) → Counted (AnchorDAG P v)) (v : Fin n) :
    runAnchor prepare v = fromPreparer prepare v := by
  simp only [runAnchor, fromPreparer, solveAt_eq]

def scan (prepare : (v : Fin n) → Counted (AnchorDAG P v)) (base : List (Fin n)) :
    List (Fin n) → Counted (List (Fin n))
  | [] => ⟨base, 2⟩
  | v :: vs =>
    let rest := scan prepare base vs
    let here := runAnchor prepare v
    match here.out with
    | none => ⟨rest.out, rest.steps + here.steps + 4⟩
    | some current =>
      ⟨if current.length ≤ rest.out.length then rest.out else current,
        rest.steps + here.steps + current.length + rest.out.length + 6⟩

def solve (prepare : (v : Fin n) → Counted (AnchorDAG P v)) : Counted (List (Fin n)) :=
  let order := List.finRange n
  scan prepare (order.take 2) order

private theorem scan_eq (prepare : (v : Fin n) → Counted (AnchorDAG P v))
    (base order : List (Fin n)) :
    scan prepare base order = EmptyDagSolve.scanAnchors prepare base order := by
  induction order with
  | nil => rfl
  | cons v rest ih =>
    cases h : (fromPreparer prepare v).out <;>
      simp only [scan, ih, runAnchor_eq, scanAnchors, h]

theorem solve_eq (P : Input n) (prepare : (v : Fin n) → Counted (AnchorDAG (sheared P) v)) :
    solve prepare = EmptyDagSolve.solve P prepare :=
  scan_eq _ _ _

theorem solve_optimal (P : Input n) (hGP : GeneralPosition P)
    (prepare : (v : Fin n) → Counted (AnchorDAG (sheared P) v)) :
    EmptyOptimal P (solve prepare).out := by
  rw [solve_eq P]
  exact EmptyDagSolve.solve_optimal P hGP prepare

end ConvexLean.EmptySparseNatDP
