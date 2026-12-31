import ConvexLean.PackedThreshold
import ConvexLean.Cost

/-! Find the highest occupied length slot by consecutive real power
comparisons. Lengths below three are excluded. -/

noncomputable section

namespace ConvexLean.PackedCounts

open Cost (Counted)

def advanceLength (base word : ℝ) : Nat → ℝ → Counted Nat
  | 0, _ => ⟨0, 4⟩
  | fuel + 1, power =>
    let next := power * base
    if next ≤ word then
      let result := advanceLength base word fuel next
      ⟨result.out + 1, result.steps + 12⟩
    else ⟨0, 8⟩

theorem advanceLength_spec (base word : ℝ) (fuel exponent : Nat)
    (hb : 1 ≤ base) (hstart : base ^ exponent ≤ word) :
    let result := advanceLength base word fuel (base ^ exponent)
    result.out ≤ fuel ∧ base ^ (exponent + result.out) ≤ word ∧
      ∀ extra ≤ fuel, base ^ (exponent + extra) ≤ word → extra ≤ result.out := by
  induction fuel generalizing exponent with
  | zero => simp [advanceLength, hstart]
  | succ fuel ih =>
    by_cases h : base ^ exponent * base ≤ word
    · have hpow : base ^ (exponent + 1) = base ^ exponent * base := pow_succ _ _
      have hnext : base ^ (exponent + 1) ≤ word := hpow.symm ▸ h
      have hrec := ih (exponent + 1) hnext
      simp only [advanceLength, ← hpow, ite_eq_left hnext]
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · simpa only [Nat.add_assoc, Nat.add_left_comm 1, Nat.add_comm 1] using hrec.2.1
      · intro extra he hpow'
        cases extra with
        | zero => exact Nat.zero_le _
        | succ extra =>
          have hp' : base ^ (exponent + 1 + extra) ≤ word := by
            simpa only [Nat.succ_eq_add_one, Nat.add_right_comm exponent, Nat.add_assoc] using hpow'
          exact Nat.succ_le_succ (hrec.2.2 extra (by omega) hp')
    · simp only [advanceLength, ite_eq_right h, Nat.zero_le, Nat.add_zero, true_and]
      refine ⟨hstart, ?_⟩
      intro extra _ hp
      by_contra! hpos
      have he : exponent + 1 ≤ exponent + extra := by omega
      exact h ((pow_succ base exponent).symm ▸ (pow_le_pow_right₀ hb he).trans hp)

theorem advanceLength_steps (base word power : ℝ) (fuel : Nat) :
    (advanceLength base word fuel power).steps ≤ 12 * fuel + 8 := by
  induction fuel generalizing power with
  | zero => simp [advanceLength]
  | succ fuel ih =>
    by_cases h : power * base ≤ word
    · have hrec := ih (power * base)
      simp only [advanceLength, ite_eq_left h]
      omega
    · simp only [advanceLength, ite_eq_right h]
      omega

def polygonLength (base word : ℝ) (top : Nat) : Counted (Option Nat) :=
  let cube := base ^ 3
  if cube ≤ word then
    let result := advanceLength base word (top - 3) cube
    ⟨some (3 + result.out), result.steps + 12⟩
  else ⟨none, 8⟩

theorem polygonLength_spec (base word : ℝ) (top : Nat) (hb : 1 ≤ base) (htop : 3 ≤ top) :
    match (polygonLength base word top).out with
    | none => word < base ^ 3
    | some length => 3 ≤ length ∧ length ≤ top ∧ base ^ length ≤ word ∧
        ∀ k, 3 ≤ k → k ≤ top → base ^ k ≤ word → k ≤ length := by
  by_cases h : base ^ 3 ≤ word
  · have hr := advanceLength_spec base word (top - 3) 3 hb h
    simp only [polygonLength, ite_eq_left h]
    refine ⟨by omega, by have := hr.1; omega, hr.2.1, ?_⟩
    intro k hk hlo hpow
    have hp : base ^ (3 + (k - 3)) ≤ word := by simpa only [Nat.add_sub_of_le hk] using hpow
    have hm := hr.2.2 (k - 3) (by omega) hp
    omega
  · simp [polygonLength, h, lt_of_not_ge h]

theorem polygonLength_steps (base word : ℝ) (top : Nat) :
    (polygonLength base word top).steps ≤ 12 * top + 20 := by
  by_cases h : base ^ 3 ≤ word
  · have hr := advanceLength_steps base word (base ^ 3) (top - 3)
    simp only [polygonLength, ite_eq_left h]
    omega
  · simp only [polygonLength, ite_eq_right h]
    omega

end ConvexLean.PackedCounts
