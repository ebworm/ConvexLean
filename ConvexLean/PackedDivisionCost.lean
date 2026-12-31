import ConvexLean.PackedDivision
import ConvexLean.Cost

/-! Count the exact-real instructions used to build powers and decode a
packed word. Every iteration charges its comparisons, arithmetic and
register accesses and carries the result of that same iteration. -/

noncomputable section

namespace ConvexLean.PackedCounts

open Cost (Counted)

def fieldPower (base : ℝ) : Nat → Counted ℝ
  | 0 => ⟨1, 4⟩
  | exponent + 1 =>
    let shorter := fieldPower base exponent
    ⟨shorter.out * base, shorter.steps + 8⟩

theorem fieldPower_out (base : ℝ) (exponent : Nat) :
    (fieldPower base exponent).out = base ^ exponent := by
  induction exponent with
  | zero => simp [fieldPower]
  | succ exponent ih => simp [fieldPower, ih, pow_succ]

theorem fieldPower_steps (base : ℝ) (exponent : Nat) :
    (fieldPower base exponent).steps = 8 * exponent + 4 := by
  induction exponent with
  | zero => rfl
  | succ exponent ih => simp [fieldPower, ih, Nat.mul_succ]

private def doubleRun (dividend : ℝ) : Nat → ℝ → Counted (Nat × ℝ)
  | 0, multiple => ⟨(0, multiple), 4⟩
  | fuel + 1, multiple =>
    if dividend < multiple then ⟨(0, multiple), 8⟩
    else
      let next := doubleRun dividend fuel (multiple + multiple)
      ⟨(next.out.1 + 1, next.out.2), next.steps + 12⟩

@[simp] private theorem doubleRun_out (dividend multiple : ℝ) (fuel : Nat) :
    (doubleRun dividend fuel multiple).out = doubleUntil dividend fuel multiple := by
  induction fuel generalizing multiple with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : dividend < multiple <;> simp [doubleRun, doubleUntil, h, ih]

private theorem doubleRun_steps (dividend multiple : ℝ) (fuel : Nat) :
    (doubleRun dividend fuel multiple).steps ≤ 12 * fuel + 8 := by
  induction fuel generalizing multiple with
  | zero => change 4 ≤ 8; decide
  | succ fuel ih =>
    by_cases h : dividend < multiple
    · simp only [doubleRun, ite_eq_left h]
      omega
    · have hi := ih (multiple + multiple)
      simp only [doubleRun, ite_eq_right h]
      omega

theorem doubleUntil_count_le (dividend multiple : ℝ) (fuel : Nat) :
    (doubleUntil dividend fuel multiple).1 ≤ fuel := by
  induction fuel generalizing multiple with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    by_cases h : dividend < multiple
    · simp [doubleUntil, h]
    · simpa [doubleUntil, h] using Nat.succ_le_succ (ih (multiple + multiple))

private def descendRun : Nat → ℝ → ℝ → ℝ → Counted (ℝ × ℝ)
  | 0, _, quotient, remainder => ⟨(quotient, remainder), 4⟩
  | fuel + 1, multiple, quotient, remainder =>
    let half := multiple / 2
    let next := if half ≤ remainder then
        descendRun fuel half (quotient + quotient + 1) (remainder - half)
      else descendRun fuel half (quotient + quotient) remainder
    ⟨next.out, next.steps + 20⟩

@[simp] private theorem descendRun_out (fuel : Nat) (multiple quotient remainder : ℝ) :
    (descendRun fuel multiple quotient remainder).out = binaryDescend fuel multiple quotient remainder := by
  induction fuel generalizing multiple quotient remainder with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : multiple / 2 ≤ remainder <;> simp [descendRun, binaryDescend, h, ih]

private theorem descendRun_steps (fuel : Nat) (multiple quotient remainder : ℝ) :
    (descendRun fuel multiple quotient remainder).steps ≤ 20 * fuel + 4 := by
  induction fuel generalizing multiple quotient remainder with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    by_cases h : multiple / 2 ≤ remainder
    · have hi := ih (multiple / 2) (quotient + quotient + 1) (remainder - multiple / 2)
      simp only [descendRun, ite_eq_left h]
      omega
    · have hi := ih (multiple / 2) (quotient + quotient) remainder
      simp only [descendRun, ite_eq_right h]
      omega

def fieldDivideRun (fuel : Nat) (dividend divisor : ℝ) : Counted (ℝ × ℝ) :=
  let peak := doubleRun dividend fuel divisor
  let answer := descendRun peak.out.1 peak.out.2 0 dividend
  ⟨answer.out, peak.steps + answer.steps + 8⟩

theorem fieldDivideRun_out (fuel : Nat) (dividend divisor : ℝ) :
    (fieldDivideRun fuel dividend divisor).out = fieldDivide fuel dividend divisor := by
  simp [fieldDivideRun, fieldDivide]

theorem fieldDivideRun_steps (fuel : Nat) (dividend divisor : ℝ) :
    (fieldDivideRun fuel dividend divisor).steps ≤ 32 * fuel + 20 := by
  let peak := doubleRun dividend fuel divisor
  have hpeak : peak.out.1 ≤ fuel := by simpa [peak] using doubleUntil_count_le dividend divisor fuel
  have hdouble := doubleRun_steps dividend divisor fuel
  have hdescend := descendRun_steps peak.out.1 peak.out.2 0 dividend
  change peak.steps + (descendRun peak.out.1 peak.out.2 0 dividend).steps + 8 ≤ _
  change peak.steps ≤ _ at hdouble
  omega

def fieldMiddleRun (fuel : Nat) (packed high low : ℝ) : Counted ℝ :=
  let reduced := fieldDivideRun fuel packed high
  let middle := fieldDivideRun fuel reduced.out.2 low
  ⟨middle.out.1, reduced.steps + middle.steps + 8⟩

theorem fieldMiddleRun_out (fuel : Nat) (packed high low : ℝ) :
    (fieldMiddleRun fuel packed high low).out = fieldMiddle fuel packed high low := by
  simp [fieldMiddleRun, fieldMiddle, fieldDivideRun_out]

theorem fieldMiddleRun_steps (fuel : Nat) (packed high low : ℝ) :
    (fieldMiddleRun fuel packed high low).steps ≤ 64 * fuel + 48 := by
  have h := fieldDivideRun_steps fuel packed high
  have hl := fieldDivideRun_steps fuel (fieldDivideRun fuel packed high).out.2 low
  simp only [fieldMiddleRun]
  omega

end ConvexLean.PackedCounts
