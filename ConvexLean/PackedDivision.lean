import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Division of nonnegative integer-valued real registers by positive
integer-valued real registers. The program doubles, halves, compares and
subtracts. Natural division appears only in its specification. -/

noncomputable section

namespace ConvexLean.PackedCounts

/-- Stop as soon as the current multiple exceeds the dividend. The counter
    provides a finite safety bound for the loop. -/
def doubleUntil (dividend : ℝ) : Nat → ℝ → Nat × ℝ
  | 0, multiple => (0, multiple)
  | fuel + 1, multiple =>
    if dividend < multiple then (0, multiple)
    else
      let next := doubleUntil dividend fuel (multiple + multiple)
      (next.1 + 1, next.2)

theorem doubleUntil_spec (dividend multiple : ℝ) (fuel : Nat)
    (h : dividend < multiple * 2 ^ fuel) :
    let result := doubleUntil dividend fuel multiple
    result.1 ≤ fuel ∧ result.2 = multiple * 2 ^ result.1 ∧ dividend < result.2 := by
  induction fuel generalizing multiple with
  | zero => simpa [doubleUntil] using h
  | succ fuel ih =>
    by_cases hstop : dividend < multiple
    · simp [doubleUntil, hstop]
    · have hn : dividend < (multiple + multiple) * 2 ^ fuel := by
        rw [pow_succ] at h
        linarith only [h, show multiple * (2 ^ fuel * 2) = (multiple + multiple) * 2 ^ fuel by ring]
      have hnext := ih (multiple + multiple) hn
      simp only [doubleUntil, ite_eq_right hstop]
      refine ⟨Nat.succ_le_succ hnext.1, ?_, hnext.2.2⟩
      rw [hnext.2.1, pow_succ]
      ring

/-- Read the quotient in reverse doubling order. The second component is
    the remainder after the last subtraction. -/
def binaryDescend : Nat → ℝ → ℝ → ℝ → ℝ × ℝ
  | 0, _, quotient, remainder => (quotient, remainder)
  | fuel + 1, multiple, quotient, remainder =>
    let half := multiple / 2
    if half ≤ remainder then
      binaryDescend fuel half (quotient + quotient + 1) (remainder - half)
    else
      binaryDescend fuel half (quotient + quotient) remainder

/-- The descent preserves the accumulated dividend while reducing the
    remainder to the interval `[0, divisor)`. Its quotient is an integer. -/
theorem binaryDescend_spec (fuel : Nat) (divisor remainder : ℝ) (quotient : Nat)
    (hr : 0 ≤ remainder) (hlt : remainder < divisor * 2 ^ fuel) :
    let result := binaryDescend fuel (divisor * 2 ^ fuel) quotient remainder
    ∃ q : Nat, result.1 = q ∧ 0 ≤ result.2 ∧ result.2 < divisor ∧
      divisor * result.1 + result.2 = divisor * (quotient : ℝ) * 2 ^ fuel + remainder := by
  induction fuel generalizing remainder quotient with
  | zero => simpa [binaryDescend] using
      (show ∃ q : Nat, (quotient : ℝ) = q ∧ 0 ≤ remainder ∧ remainder < divisor by
        exact ⟨quotient, rfl, hr, by simpa using hlt⟩)
  | succ fuel ih =>
    have hhalf : divisor * (2 : ℝ) ^ (fuel + 1) / 2 = divisor * 2 ^ fuel := by
      rw [pow_succ]
      ring
    have ht := show remainder < (divisor * 2 ^ fuel) * 2 by
      simpa only [pow_succ, mul_assoc] using hlt
    simp only [binaryDescend, hhalf]
    by_cases htaking : divisor * 2 ^ fuel ≤ remainder
    · rw [ite_eq_left htaking]
      have hsub : 0 ≤ remainder - divisor * 2 ^ fuel := sub_nonneg.mpr htaking
      have hsmall : remainder - divisor * 2 ^ fuel < divisor * 2 ^ fuel := by linarith
      obtain ⟨q, hq, hn, hb, hsum⟩ := ih _ (quotient + quotient + 1) hsub hsmall
      push_cast at hq hn hb hsum
      refine ⟨q, hq, hn, hb, ?_⟩
      rw [hsum, pow_succ]
      ring
    · rw [ite_eq_right htaking]
      obtain ⟨q, hq, hn, hb, hsum⟩ := ih _ (quotient + quotient) hr (lt_of_not_ge htaking)
      push_cast at hq hn hb hsum
      refine ⟨q, hq, hn, hb, ?_⟩
      rw [hsum, pow_succ]
      ring

/-- Divide using only the field operations in the paper's decoding loop. -/
def fieldDivide (fuel : Nat) (dividend divisor : ℝ) : ℝ × ℝ :=
  let peak := doubleUntil dividend fuel divisor
  binaryDescend peak.1 peak.2 0 dividend

private theorem quotient_unique {divisor r r' : ℝ} {q q' : Nat}
    (hd : 0 < divisor) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hsmall : r < divisor) (hsmall' : r' < divisor)
    (he : divisor * (q : ℝ) + r = divisor * (q' : ℝ) + r') : q = q' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hn : (q : ℝ) + 1 ≤ q' := by exact_mod_cast Nat.succ_le_of_lt h
    have hm := mul_le_mul_of_nonneg_left hn hd.le
    nlinarith only [hm, hr', hsmall, he]
  · have hn : (q' : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt h
    have hm := mul_le_mul_of_nonneg_left hn hd.le
    nlinarith only [hm, hr, hsmall', he]

theorem fieldDivide_nat_spec (fuel dividend divisor : Nat) (hd : 0 < divisor)
    (hbound : dividend < divisor * 2 ^ fuel) :
    fieldDivide fuel dividend divisor =
      (((dividend / divisor : Nat) : ℝ), ((dividend % divisor : Nat) : ℝ)) := by
  have hd' : (0 : ℝ) < divisor := by exact_mod_cast hd
  have hbound' : (dividend : ℝ) < divisor * 2 ^ fuel := by exact_mod_cast hbound
  let peak := doubleUntil dividend fuel divisor
  have hpeak := doubleUntil_spec dividend divisor fuel hbound'
  change peak.1 ≤ fuel ∧ peak.2 = (divisor : ℝ) * 2 ^ peak.1 ∧ (dividend : ℝ) < peak.2 at hpeak
  have hlt : (dividend : ℝ) < divisor * 2 ^ peak.1 := by
    simpa only [← hpeak.2.1] using hpeak.2.2
  change binaryDescend peak.1 peak.2 0 dividend = _
  rw [hpeak.2.1]
  let result := binaryDescend peak.1 ((divisor : ℝ) * 2 ^ peak.1) 0 dividend
  have hresult := binaryDescend_spec peak.1 divisor dividend 0 (by positivity) hlt
  obtain ⟨q, hq, hr, hsmall, hsum⟩ := hresult
  change result.1 = q at hq
  change 0 ≤ result.2 at hr
  change result.2 < (divisor : ℝ) at hsmall
  change divisor * result.1 + result.2 = divisor * (0 : ℝ) * 2 ^ peak.1 + dividend at hsum
  rw [hq, mul_zero, zero_mul, zero_add] at hsum
  have hdivmod : (divisor : ℝ) * ((dividend / divisor : Nat) : ℝ) +
      ((dividend % divisor : Nat) : ℝ) = dividend := by
    exact_mod_cast Nat.div_add_mod dividend divisor
  have hrem : ((dividend % divisor : Nat) : ℝ) < divisor := by
    exact_mod_cast Nat.mod_lt dividend hd
  have he := hsum.trans hdivmod.symm
  have hqe := quotient_unique hd' hr (by positivity) hsmall hrem he
  change result = _
  apply Prod.ext
  · simpa [hqe] using hq
  · rw [hqe] at he
    linarith only [he]

/-- First discard the blocks above the diagonal, then discard those below it. -/
def fieldMiddle (fuel : Nat) (packed high low : ℝ) : ℝ :=
  (fieldDivide fuel (fieldDivide fuel packed high).2 low).1

theorem fieldMiddle_nat_spec (fuel packed high low : Nat) (hh : 0 < high) (hl : 0 < low)
    (hbound : packed < 2 ^ fuel) :
    fieldMiddle fuel packed high low = (((packed % high) / low : Nat) : ℝ) := by
  have hhigh := Nat.lt_of_lt_of_le hbound (Nat.le_mul_of_pos_left (2 ^ fuel) hh)
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le packed high) hbound
  have hlow := Nat.lt_of_lt_of_le hmod (Nat.le_mul_of_pos_left (2 ^ fuel) hl)
  rw [fieldMiddle, fieldDivide_nat_spec fuel packed high hh hhigh]
  rw [fieldDivide_nat_spec fuel (packed % high) low hl hlow]

end ConvexLean.PackedCounts
