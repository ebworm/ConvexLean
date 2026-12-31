import ConvexLean.OrdinaryWordCoverage

/-! Build and sweep the ordinary size estimate with integer direction comparisons. -/
namespace ConvexLean.OrdinaryIntegerEstimate

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Edge)
open StartWindows (wordBits wordBits_pos wordBits_bound)
open ShortWordBridge (PreparedRank originEdge)
open WordArithmetic (Fraction)

variable {n : ℕ}

private def rightward (e : Edge n) : Bool := decide (e.1.val < e.2.val)

private theorem rightward_eq {Q : Input n} (R : RankInput.Ranked Q) (e : Edge n) :
    rightward e = decide ((R.input.pt e.1).1 < (R.input.pt e.2).1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rightward, decide_eq_true_eq]
  exact R.strict.lt_iff_lt.symm

private def sameDirection (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q)
    (a b : Edge n) : Counted Bool :=
  let t := ((Operand.markedSlope false none (R.origin a.1, R.origin a.2)).formula.run d.fraction)
  let u := ((Operand.markedSlope false none (R.origin b.1, R.origin b.2)).formula.run d.fraction)
  ⟨(rightward a == rightward b) && decide (t.out.num * u.out.den = u.out.num * t.out.den),
    t.steps + u.steps + 16⟩

theorem sameDirection_steps (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (a b : Edge n) :
    (sameDirection d R a b).steps ≤ 1179648 := by
  have ha := (Operand.markedSlope false none (R.origin a.1, R.origin a.2)).operationsBound
  have hb := (Operand.markedSlope false none (R.origin b.1, R.origin b.2)).operationsBound
  simp only [sameDirection, WordArithmetic.Expr.run_steps]
  omega

private theorem fraction_eq (a b : Fraction) : a.num * b.den = b.num * a.den ↔ a.value = b.value := by
  have h := a.lt_iff_cross b
  have h' := b.lt_iff_cross a
  constructor
  · intro he
    rcases lt_trichotomy a.value b.value with hl | hEq | hr
    · exact False.elim ((ne_of_lt (h.mp hl)) he)
    · exact hEq
    · exact False.elim ((ne_of_lt (h'.mp hr)) he.symm)
  · intro he
    rcases lt_trichotomy (a.num * b.den) (b.num * a.den) with hl | hEq | hr
    · exact False.elim ((ne_of_lt (h.mpr hl)) he)
    · exact hEq
    · exact False.elim ((ne_of_lt (h'.mpr hr)) he.symm)

private theorem sameDirection_spec (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (R : PreparedRank P) (a b : Edge n) :
    (sameDirection d R a b).out = true ↔ Directions.direction R.input a = Directions.direction R.input b := by
  have hHalf (e : Edge n) : Directions.half R.input e = if rightward e then 0 else 1 := by
    simp [Directions.half, rightward_eq R e]
  have hSlope (e : Edge n) := ShortWordBridge.baseSlope_ranked P R d hd false e
  have hFormula (e : Edge n) :
      (((Operand.markedSlope false none (R.origin e.1, R.origin e.2)).formula.run d.fraction).out.value) =
        Directions.edgeSlope R.input e := by
    rw [WordArithmetic.Expr.run_out]
    exact hSlope e
  have hHalfEq : rightward a = rightward b ↔ Directions.half R.input a = Directions.half R.input b := by
    rw [hHalf, hHalf]
    cases rightward a <;> cases rightward b <;> decide
  simp only [sameDirection, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, fraction_eq,
    hFormula, Directions.same_direction_iff, hHalfEq, Directions.edgeSlope]

private def prepare (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) : Counted (ScheduleCost.Prepared n) :=
  ScheduleCost.prepareWith
    (fun a b => (OrdinaryWordCoverage.wordEdgeLE d false (R.origin a.1, R.origin a.2)
      (R.origin b.1, R.origin b.2)).out)
    (fun a b => (sameDirection d R a b).out) 5898216 1179648

private theorem prepare_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) :
    (prepare d R).out = (ScheduleCost.prepare R.input).out :=
  ScheduleCost.prepareWith_out R.input _ _ _ _
    (OrdinaryWordCoverage.wordEdgeLE_spec P R d hd false) (sameDirection_spec P d hd R)

def run (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) : Counted Nat :=
  Estimate.estimateWith (prepare d R) rightward

theorem run_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) :
    (run d R).out = (Estimate.estimate R.input).out :=
  (Estimate.estimateWith_ref R.input (prepare d R) rightward (prepare_out P d hd R) (rightward_eq R)).1

theorem run_steps (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) :
    (run d R).steps ≤ 24773500 * ((n + 1)^2 * wordBits n) := by
  let b := wordBits n
  let cap := (n + 1)^2 * b
  have hPrep : (prepare d R).steps ≤ 24772984 * cap := by
    exact ScheduleCost.prepareWith_steps _ _ 5898216 1179648 b (wordBits_pos n) (wordBits_bound n)
  have hScan : 116 * (n * n) + 64 * n + 64 ≤ 116 * cap := by
    calc
      _ ≤ 116 * (n + 1)^2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left 116 (Nat.le_mul_of_pos_right _ (wordBits_pos n))
  have hBase := Estimate.estimate_steps R.input
  have hRef := (Estimate.estimateWith_ref R.input (prepare d R) rightward (prepare_out P d hd R) (rightward_eq R)).2
  change (run d R).steps + (ScheduleCost.prepare R.input).steps = _ at hRef
  change (run d R).steps ≤ 24773500 * cap
  omega

end ConvexLean.OrdinaryIntegerEstimate
