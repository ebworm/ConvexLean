import ConvexLean.ShortWordBridge

/-! Integer orientation tests in the ordinary solver's preliminary scan. -/
namespace ConvexLean.OrdinaryIntegerPrecheck

open Cost (Counted)
open GeometricWordSize
open ShortWordBridge (PreparedRank)
open WordArithmetic (Fraction)
open OrdinaryPrecheck (Result)

variable {n : ℕ} {P : Input n}

private def testTurn (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (a b c : Fin n) : Counted Fraction :=
  ((Operand.turn (R.origin a) (R.origin b) (R.origin c)).formula.run d.fraction)

private theorem testTurn_value (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) (a b c : Fin n) :
    (testTurn d R a b c).out.value = orient (R.input.pt a) (R.input.pt b) (R.input.pt c) := by
  rw [testTurn, WordArithmetic.Expr.run_out]
  change (orientExpr (fixedPoint (R.origin a)) (fixedPoint (R.origin b))
    (fixedPoint (R.origin c))).value d = _
  rw [orientExpr_value, ShortWordBridge.fixedPoint_ranked P R d hd,
    ShortWordBridge.fixedPoint_ranked P R d hd, ShortWordBridge.fixedPoint_ranked P R d hd]

private theorem testTurn_steps (d : Coordinates n) (R : PreparedRank P) (a b c : Fin n) :
    (testTurn d R a b c).steps ≤ 512 := by
  rw [testTurn, WordArithmetic.Expr.run_steps]
  simp [Operand.formula, orientExpr, fixedPoint, shearFactor, WordArithmetic.Expr.operations]

private def offLine (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (a b : Fin n) :
    List (Fin n) → Counted (Option (Fin n × Fraction))
  | [] => ⟨none, 4⟩
  | c :: cs =>
    let turn := testTurn d R a b c
    if turn.out.num = 0 then
      let rest := offLine d R a b cs
      ⟨rest.out, turn.steps + rest.steps + 16⟩
    else ⟨some (c, turn.out), turn.steps + 16⟩

private theorem num_eq_zero (f : Fraction) : f.num = 0 ↔ f.value = 0 := by
  simp [Fraction.value, div_eq_zero_iff, f.value_den_pos.ne']

private theorem num_pos (f : Fraction) : 0 < f.num ↔ 0 < f.value := by
  rw [Fraction.value, div_pos_iff_of_pos_right f.value_den_pos]
  exact_mod_cast (Iff.rfl : (0 : ℤ) < f.num ↔ 0 < f.num)

private theorem offLine_out (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) (a b : Fin n)
    (xs : List (Fin n)) :
    (offLine d R a b xs).out.map (fun (i, v) => (i, v.value)) =
      (OrdinaryPrecheck.offLine R.input a b xs).out := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    let t := testTurn d R a b c
    have ht : t.out.value = orient (R.input.pt a) (R.input.pt b) (R.input.pt c) := testTurn_value d hd R a b c
    have hEq : t.out.num = 0 ↔ orient (R.input.pt a) (R.input.pt b) (R.input.pt c) = 0 := by
      rw [← ht]
      exact num_eq_zero t.out
    by_cases h : t.out.num = 0
    · simpa only [offLine, OrdinaryPrecheck.offLine, ← show t = testTurn d R a b c from rfl,
        ite_eq_left h, ite_eq_left (hEq.mp h)] using ih
    · simp only [offLine, OrdinaryPrecheck.offLine, ← show t = testTurn d R a b c from rfl,
        ite_eq_right h, ite_eq_right (mt hEq.mpr h), Option.map_some, ht]

private theorem offLine_steps (d : Coordinates n) (R : PreparedRank P) (a b : Fin n) (xs : List (Fin n)) :
    (offLine d R a b xs).steps ≤ 528 * xs.length + 4 := by
  induction xs with
  | nil => simp [offLine]
  | cons c cs ih =>
    have ht := testTurn_steps d R a b c
    by_cases h : (testTurn d R a b c).out.num = 0
    · simp only [offLine, ite_eq_left h, List.length_cons]
      omega
    · simp only [offLine, ite_eq_right h, List.length_cons]
      omega

def run (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) : Counted (Result n) :=
  match List.finRange n with
  | a :: b :: rest =>
    let found := offLine d R a b rest
    match found.out with
    | none => ⟨.solved [a, b], 8 * n + found.steps + 16⟩
    | some (c, turn) =>
      ⟨.hasTriangle (if 0 < turn.num then [a, b, c] else [b, a, c]), 8 * n + found.steps + 24⟩
  | points => ⟨.solved points, 8 * n + 16⟩

theorem run_out (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) :
    (run d R).out = (OrdinaryPrecheck.run R.input).out := by
  cases hs : List.finRange n with
  | nil => simp [run, OrdinaryPrecheck.run, hs]
  | cons a tail =>
    cases tail with
    | nil => simp [run, OrdinaryPrecheck.run, hs]
    | cons b rest =>
      have h := offLine_out d hd R a b rest
      simp only [run, OrdinaryPrecheck.run, hs, ← h]
      cases (offLine d R a b rest).out with
      | none => rfl
      | some z =>
        obtain ⟨c, f⟩ := z
        change Result.hasTriangle (if 0 < f.num then [a, b, c] else [b, a, c]) =
          Result.hasTriangle (if 0 < f.value then [a, b, c] else [b, a, c])
        by_cases hp : 0 < f.num
        · simp [hp, (num_pos f).mp hp]
        · simp [hp, mt (num_pos f).mpr hp]

theorem run_steps (d : Coordinates n) (R : PreparedRank P) : (run d R).steps ≤ 536 * n + 28 := by
  have hLength : (List.finRange n).length = n := List.length_finRange
  cases hs : List.finRange n with
  | nil => simp only [run, hs]; omega
  | cons a tail =>
    cases tail with
    | nil => simp only [run, hs]; omega
    | cons b rest =>
      have hFound := offLine_steps d R a b rest
      rw [hs] at hLength
      simp only [List.length_cons] at hLength
      cases he : (offLine d R a b rest).out with
      | none => simp only [run, hs, he]; omega
      | some z => obtain ⟨c, f⟩ := z; simp only [run, hs, he]; omega

end ConvexLean.OrdinaryIntegerPrecheck
