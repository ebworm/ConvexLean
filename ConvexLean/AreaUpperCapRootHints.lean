import ConvexLean.AreaBoundaryPredecessor

/-! The first and final pieces each supply at most one ordinate at
which their two affine bounds meet. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def upperCapRootHint {V : Type*} (p : BoundaryPiece V) : Option ℝ :=
  match p.west, p.east with
  | some west, some east =>
    if east.line.slope = west.line.slope then none
    else some ((west.line.intercept - east.line.intercept) / (east.line.slope - west.line.slope))
  | _, _ => none

theorem upperCapRootHint_of_meeting {V : Type*} (p : BoundaryPiece V) (west east : BoundaryLimit V)
    (hWest : p.west = some west) (hEast : p.east = some east) (y : ℝ)
    (hDiff : east.line.slope ≠ west.line.slope) (hMeet : west.line.eval y = east.line.eval y) : upperCapRootHint p = some y := by
  simp only [upperCapRootHint, hWest, hEast, ite_eq_right hDiff, Option.some.injEq]
  apply (div_eq_iff (sub_ne_zero.mpr hDiff)).mpr
  unfold AffineLine.eval at hMeet
  linear_combination hMeet

abbrev UpperCapHints := Option ℝ × Option ℝ

def countedLastBoundaryPiece {V : Type*} : List (BoundaryPiece V) → Counted (Option (BoundaryPiece V))
  | [] => ⟨none, 4⟩
  | p :: tail =>
    let rest := countedLastBoundaryPiece tail
    ⟨rest.out.or (some p), rest.steps + 8⟩

theorem countedLastBoundaryPiece_verified {V : Type*} (pieces : List (BoundaryPiece V)) :
    (countedLastBoundaryPiece pieces).out = pieces.getLast? ∧
      (countedLastBoundaryPiece pieces).steps = 8 * pieces.length + 4 := by
  induction pieces with
  | nil => simp [countedLastBoundaryPiece]
  | cons p tail ih =>
    simp only [countedLastBoundaryPiece, List.length_cons, List.getLast?_cons, ih.1, ih.2]
    exact ⟨by cases tail.getLast? <;> rfl, by omega⟩

def prepareUpperCapHints {V : Type*} : List (BoundaryCursorData V) → Counted (List UpperCapHints)
  | [] => ⟨[], 4⟩
  | row :: tail =>
    let rest := prepareUpperCapHints tail
    let last := countedLastBoundaryPiece row.remaining
    ⟨(row.remaining.head?.bind upperCapRootHint, last.out.bind upperCapRootHint) :: rest.out, rest.steps + last.steps + 56⟩

theorem prepareUpperCapHints_verified {V : Type*} (rows : List (BoundaryCursorData V)) :
    let result := prepareUpperCapHints rows
    result.out = rows.map (fun row => (row.remaining.head?.bind upperCapRootHint, row.remaining.getLast?.bind upperCapRootHint)) ∧
      result.steps = 8 * (rows.map (fun row => row.remaining.length)).sum + 60 * rows.length + 4 := by
  induction rows with
  | nil => simp [prepareUpperCapHints]
  | cons row tail ih =>
    obtain ⟨hLast, hWork⟩ := countedLastBoundaryPiece_verified row.remaining
    obtain ⟨hRest, hRestWork⟩ := ih
    simp only [prepareUpperCapHints, hLast, hWork, hRest, hRestWork, List.map_cons, List.sum_cons, List.length_cons]
    exact ⟨True.intro, by omega⟩

end ConvexLean.AreaEnvelope
