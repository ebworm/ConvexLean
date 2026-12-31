import ConvexLean.AreaStrictLineFeasibility

/-! Restrict every inequality for an upper edge to its tie line. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)

noncomputable section

def valueGapOnLine (line : AffineLine) (base other : Lift) : AffineLine :=
  ⟨(other.1.1 - base.1.1) * line.slope + (other.1.2 - base.1.2),
    (other.1.1 - base.1.1) * line.intercept + (other.2 - base.2)⟩

theorem valueGapOnLine_eval (line : AffineLine) (base other : Lift) (y : ℝ) :
    (valueGapOnLine line base other).eval y = value (line.eval y, y) other - value (line.eval y, y) base := by
  simp only [valueGapOnLine, AffineLine.eval, value]
  ring

private def remainingSites (sites : List Lift) (a b : Lift) : List Lift :=
  sites.filter fun w => decide (w ≠ a ∧ w ≠ b)

def findUpperEdge (sites : List Lift) (a b : Lift) : Counted (Option Point) :=
  let line := bridgeLine a b
  let constraints := (remainingSites sites a b).map (valueGapOnLine line a)
  let ordinate := findStrictLineOrdinate constraints
  ⟨ordinate.out.map (fun y => (line.eval y, y)), ordinate.steps + 36 * sites.length + 20⟩

theorem findUpperEdge_verified (sites : List Lift) (a b : Lift) (hb : b ∈ sites) (hX : a.1.1 ≠ b.1.1) :
    let result := findUpperEdge sites a b
    result.steps ≤ 66 * sites.length + 56 ∧
    (∀ q, result.out = some q → ∀ w ∈ sites,
      value q w ≤ value q a ∧ (value q w = value q a ↔ w = a ∨ w = b)) ∧
    (result.out.isSome = true ↔ UpperHullEdge {w | w ∈ sites} a b) := by
  intro result
  let line := bridgeLine a b
  let others := remainingSites sites a b
  let constraints := others.map (valueGapOnLine line a)
  let search := findStrictLineOrdinate constraints
  have hMem (w : Lift) : w ∈ others ↔ w ∈ sites ∧ w ≠ a ∧ w ≠ b := by simp [others, remainingSites]
  obtain ⟨hCost, hSound, hComplete⟩ := findStrictLineOrdinate_verified constraints
  have hBound : constraints.length ≤ sites.length := by
    dsimp only [constraints, others, remainingSites]
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hExpose (q : Point) (h : result.out = some q) : ∀ w ∈ sites,
      value q w ≤ value q a ∧ (value q w = value q a ↔ w = a ∨ w = b) := by
    change (search.out.map fun y => (line.eval y, y)) = some q at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    intro w hw
    by_cases ha : w = a
    · simp [ha]
    by_cases hB : w = b
    · have hEq := (bridgeLine_tie a b hX y).symm
      change value (line.eval y, y) b = value (line.eval y, y) a at hEq
      simp [hB, hEq]
    have hLess := hSound y hy _ (List.mem_map_of_mem ((hMem w).mpr ⟨hw, ha, hB⟩))
    rw [valueGapOnLine_eval] at hLess
    have hStrict := sub_neg.mp hLess
    exact ⟨hStrict.le, by simp [hStrict.ne, ha, hB]⟩
  refine ⟨?_, hExpose, ?_⟩
  · change search.steps + 36 * sites.length + 20 ≤ _
    change search.steps ≤ 30 * constraints.length + 36 at hCost
    omega
  · constructor
    · intro h
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      exact ⟨q, hExpose q hq⟩
    · rintro ⟨q, hq⟩
      have hTie := ((hq b hb).2.mpr (Or.inr rfl)).symm
      have hLine : (line.eval q.2, q.2) = q := Prod.ext (bridgeLine_unique a b hX hTie).symm rfl
      have hGood : ∀ constraint ∈ constraints, constraint.eval q.2 < 0 := by
        intro constraint hConstraint
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hConstraint
        obtain ⟨hSite, ha, hB⟩ := (hMem w).mp hw
        have hCompare := hq w hSite
        rw [valueGapOnLine_eval, hLine]
        exact sub_neg.mpr (hCompare.1.lt_of_ne fun hEq => (hCompare.2.mp hEq).elim ha hB)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hComplete.mpr ⟨q.2, hGood⟩)
      refine Option.isSome_iff_exists.mpr ⟨(line.eval y, y), ?_⟩
      change (search.out.map fun z => (line.eval z, z)) = _
      change search.out = some y at hy
      simp [hy]

end
end ConvexLean.AreaEnvelope
