import ConvexLean.AreaBoundaryOrdinate

/-! Intersect strict affine constraints on one real coordinate. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)

noncomputable section

structure StrictOrdinateWindow where
  lower : Option ℝ
  upper : Option ℝ

def StrictOrdinateWindow.Contains (window : StrictOrdinateWindow) (y : ℝ) : Prop :=
  afterOrdinate window.lower y ∧ beforeOrdinate window.upper y

private def includeLower (old : Option ℝ) (cut : ℝ) : Option ℝ :=
  some (old.elim cut (max cut))

private theorem after_includeLower (old : Option ℝ) (cut y : ℝ) :
    afterOrdinate (includeLower old cut) y ↔ afterOrdinate old y ∧ cut < y := by
  cases old <;> simp [includeLower, afterOrdinate, max_lt_iff, and_comm]

private theorem before_includeUpper (old : Option ℝ) (cut y : ℝ) :
    beforeOrdinate (earlierEnd old (some cut)) y ↔ beforeOrdinate old y ∧ y < cut := by
  cases old <;> simp [earlierEnd, beforeOrdinate, lt_min_iff, and_comm]

def intersectStrictLine (window : StrictOrdinateWindow) (line : AffineLine) : Option StrictOrdinateWindow :=
  if 0 < line.slope then some ⟨window.lower, earlierEnd window.upper (some (-line.intercept / line.slope))⟩
  else if line.slope < 0 then some ⟨includeLower window.lower (-line.intercept / line.slope), window.upper⟩
  else if line.intercept < 0 then some window else none

theorem intersectStrictLine_contains (window : StrictOrdinateWindow) (line : AffineLine) (y : ℝ) :
    (∃ out, intersectStrictLine window line = some out ∧ out.Contains y) ↔
      window.Contains y ∧ line.eval y < 0 := by
  by_cases hp : 0 < line.slope
  · have hLine : line.eval y < 0 ↔ y < -line.intercept / line.slope := by
      rw [lt_div_iff₀ hp, AffineLine.eval, mul_comm y]
      constructor <;> intro h <;> linarith
    simp [intersectStrictLine, hp, StrictOrdinateWindow.Contains, before_includeUpper, hLine, and_assoc]
  by_cases hn : line.slope < 0
  · have hLine : line.eval y < 0 ↔ -line.intercept / line.slope < y := by
      rw [div_lt_iff_of_neg hn, AffineLine.eval, mul_comm y]
      constructor <;> intro h <;> linarith
    simp [intersectStrictLine, hp, hn, StrictOrdinateWindow.Contains, after_includeLower, hLine]
    tauto
  have hz : line.slope = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  by_cases hi : line.intercept < 0 <;> simp [intersectStrictLine, hi, hz, AffineLine.eval]

def intersectStrictLines : StrictOrdinateWindow → List AffineLine → Counted (Option StrictOrdinateWindow)
  | window, [] => ⟨some window, 4⟩
  | window, line :: rest =>
    match intersectStrictLine window line with
    | none => ⟨none, 30⟩
    | some next =>
      let result := intersectStrictLines next rest
      ⟨result.out, result.steps + 30⟩

theorem intersectStrictLines_verified (window : StrictOrdinateWindow) (lines : List AffineLine) :
    ((intersectStrictLines window lines).steps ≤ 30 * lines.length + 4) ∧
    ∀ y, (∃ out, (intersectStrictLines window lines).out = some out ∧ out.Contains y) ↔
      window.Contains y ∧ ∀ line ∈ lines, line.eval y < 0 := by
  induction lines generalizing window with
  | nil => simp [intersectStrictLines]
  | cons line rest ih =>
    constructor
    · cases h : intersectStrictLine window line with
      | none => simp [intersectStrictLines, h] <;> omega
      | some next =>
        have hCost := (ih next).1
        simp only [intersectStrictLines, h, List.length_cons, Nat.mul_succ]
        omega
    · intro y
      have hLine := intersectStrictLine_contains window line y
      cases h : intersectStrictLine window line with
      | none =>
        simp [h] at hLine
        simp [intersectStrictLines, h]
        intro hWindow hLt
        exact (not_lt_of_ge (hLine hWindow) hLt).elim
      | some next =>
        simp [h] at hLine
        simp only [intersectStrictLines, h, (ih next).2 y, hLine, List.forall_mem_cons, and_assoc]

def findStrictLineOrdinate (lines : List AffineLine) : Counted (Option ℝ) :=
  let intersected := intersectStrictLines ⟨none, none⟩ lines
  ⟨intersected.out.bind (fun bounds => strictGapOrdinate bounds.lower bounds.upper 0 1), intersected.steps + 32⟩

theorem findStrictLineOrdinate_verified (lines : List AffineLine) :
    let result := findStrictLineOrdinate lines
    result.steps ≤ 30 * lines.length + 36 ∧
    (∀ y, result.out = some y → ∀ line ∈ lines, line.eval y < 0) ∧
    (result.out.isSome = true ↔ ∃ y, ∀ line ∈ lines, line.eval y < 0) := by
  intro result
  let all : StrictOrdinateWindow := ⟨none, none⟩
  have h := intersectStrictLines_verified all lines
  have hSound (y : ℝ) (hy : result.out = some y) : ∀ line ∈ lines, line.eval y < 0 := by
    obtain ⟨bounds, hB, hOrd⟩ := Option.bind_eq_some_iff.mp hy
    have hContains := strictGapOrdinate_sound hOrd
    exact ((h.2 y).mp ⟨bounds, hB, hContains.1, hContains.2.1⟩).2
  refine ⟨Nat.add_le_add_right h.1 32, hSound, ?_⟩
  constructor
  · intro hs
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨y, hSound y hy⟩
  · rintro ⟨y, hy⟩
    obtain ⟨bounds, hB, hIn⟩ := (h.2 y).mpr ⟨by simp [all, StrictOrdinateWindow.Contains, afterOrdinate, beforeOrdinate], hy⟩
    have lo : atOrAfterOrdinate bounds.lower y := fun b hb => (hIn.1 b hb).le
    have hs := strictGapOrdinate_complete (slope := 0) (height := 1) lo hIn.2 (by simp)
    change ((intersectStrictLines all lines).out.bind _).isSome = true
    simpa only [hB, Option.bind_some] using hs

end
end ConvexLean.AreaEnvelope
