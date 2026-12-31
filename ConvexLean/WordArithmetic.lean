import ConvexLean.Cost
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed numerators and positive denominators using integer arithmetic.
The evaluator retains the fraction produced by the formula, so it performs
no reduction by a greatest common divisor. -/

noncomputable section

namespace ConvexLean.WordArithmetic

structure Fraction where
  num : ℤ
  den : ℤ
  den_pos : 0 < den

namespace Fraction

def value (a : Fraction) : ℝ := (a.num : ℝ) / a.den

def Fits (bound : ℤ) (a : Fraction) : Prop := |a.num| ≤ bound ∧ a.den ≤ bound

def ofInt (z : ℤ) : Fraction := ⟨z, 1, by decide⟩

def add (a b : Fraction) : Fraction :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, mul_pos a.den_pos b.den_pos⟩

def sub (a b : Fraction) : Fraction :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, mul_pos a.den_pos b.den_pos⟩

def mul (a b : Fraction) : Fraction :=
  ⟨a.num * b.num, a.den * b.den, mul_pos a.den_pos b.den_pos⟩

def inv (a : Fraction) : Fraction :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, neg_pos.mpr h'⟩
  else ofInt 0

def div (a b : Fraction) : Fraction := a.mul b.inv

theorem value_den_pos (a : Fraction) : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos

@[simp] theorem value_ofInt (z : ℤ) : (ofInt z).value = z := by simp [value, ofInt]

@[simp] theorem value_add (a b : Fraction) : (a.add b).value = a.value + b.value := by
  simp only [add, value, Int.cast_add, Int.cast_mul]
  field_simp [a.value_den_pos.ne', b.value_den_pos.ne']

@[simp] theorem value_sub (a b : Fraction) : (a.sub b).value = a.value - b.value := by
  simp only [sub, value, Int.cast_sub, Int.cast_mul]
  field_simp [a.value_den_pos.ne', b.value_den_pos.ne']

@[simp] theorem value_mul (a b : Fraction) : (a.mul b).value = a.value * b.value := by
  simp only [mul, value, Int.cast_mul]
  ring

@[simp] theorem value_inv (a : Fraction) : a.inv.value = a.value⁻¹ := by
  rcases lt_trichotomy a.num 0 with hn | hz | hp
  · have hp' : ¬ 0 < a.num := by omega
    simp [inv, hp', hn, value, inv_div]
  · simp [inv, hz, value, ofInt]
  · simp [inv, hp, value, inv_div]

@[simp] theorem value_div (a b : Fraction) : (a.div b).value = a.value / b.value := by
  simp [div, div_eq_mul_inv]

theorem Fits.mono {a : Fraction} {B C : ℤ} (h : a.Fits B) (hle : B ≤ C) :
    a.Fits C := ⟨h.1.trans hle, h.2.trans hle⟩

theorem fits_ofInt {z B : ℤ} (hB : 1 ≤ B) (hz : |z| ≤ B) : (ofInt z).Fits B :=
  ⟨hz, hB⟩

private theorem cross_bounds {a b : Fraction} {B : ℤ} (ha : a.Fits B) (hb : b.Fits B) :
    |a.num * b.den| ≤ B ^ 2 ∧ |b.num * a.den| ≤ B ^ 2 ∧ a.den * b.den ≤ B ^ 2 := by
  rw [abs_mul, abs_mul, abs_of_pos b.den_pos, abs_of_pos a.den_pos, pow_two]
  exact ⟨mul_le_mul ha.1 hb.2 b.den_pos.le (le_trans (abs_nonneg _) ha.1),
    mul_le_mul hb.1 ha.2 a.den_pos.le (le_trans (abs_nonneg _) hb.1),
    mul_le_mul ha.2 hb.2 b.den_pos.le (b.den_pos.le.trans hb.2)⟩

theorem sideProducts_fit {a b : Fraction} {B : ℤ} (ha : a.Fits B) (hb : b.Fits B) :
    |a.num * b.den| ≤ B ^ 2 ∧ |b.num * a.den| ≤ B ^ 2 :=
  ⟨(cross_bounds ha hb).1, (cross_bounds ha hb).2.1⟩

theorem fits_add {a b : Fraction} {B : ℤ} (ha : a.Fits B) (hb : b.Fits B) :
    (a.add b).Fits (2 * B ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := cross_bounds ha hb
  exact ⟨(abs_add_le _ _).trans (by linarith), h3.trans (by linarith [sq_nonneg B])⟩

theorem fits_sub {a b : Fraction} {B : ℤ} (ha : a.Fits B) (hb : b.Fits B) :
    (a.sub b).Fits (2 * B ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := cross_bounds ha hb
  exact ⟨(abs_sub _ _).trans (by linarith), h3.trans (by linarith [sq_nonneg B])⟩

theorem fits_mul {a b : Fraction} {B : ℤ} (ha : a.Fits B) (hb : b.Fits B) :
    (a.mul b).Fits (2 * B ^ 2) := by
  have hnum : |a.num * b.num| ≤ B ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul ha.1 hb.1 (abs_nonneg _) ((abs_nonneg _).trans ha.1)
  have hlead : B ^ 2 ≤ 2 * B ^ 2 := by linarith [sq_nonneg B]
  exact ⟨hnum.trans hlead, (cross_bounds ha hb).2.2.trans hlead⟩

theorem fits_inv {a : Fraction} {B : ℤ} (ha : a.Fits B) : a.inv.Fits B := by
  rcases lt_trichotomy a.num 0 with hn | hz | hp
  · have hp' : ¬ 0 < a.num := by omega
    have h := ha.1
    rw [abs_of_neg hn] at h
    simpa [inv, hp', hn, Fits, abs_of_pos a.den_pos] using And.intro ha.2 h
  · have hB : 1 ≤ B := a.den_pos.trans_le ha.2
    simp [inv, hz, ofInt, Fits]
    omega
  · have h := ha.1
    rw [abs_of_pos hp] at h
    simpa [inv, hp, Fits, abs_of_pos a.den_pos] using And.intro ha.2 h

theorem fits_div {a b : Fraction} {B : ℤ} (ha : a.Fits B) (hb : b.Fits B) :
    (a.div b).Fits (2 * B ^ 2) := fits_mul ha (fits_inv hb)

theorem lt_iff_cross (a b : Fraction) :
    a.value < b.value ↔ a.num * b.den < b.num * a.den := by
  rw [value, value, div_lt_div_iff₀ a.value_den_pos b.value_den_pos]
  norm_cast

end Fraction

/-- Worst numerator or denominator magnitude for a formula of the given
    depth with input numerators and denominators bounded by B. -/
def heightBound (B : ℤ) : Nat → ℤ
  | 0 => B
  | d + 1 => 2 * heightBound B d ^ 2

theorem one_le_heightBound {B : ℤ} (hB : 1 ≤ B) (d : Nat) : 1 ≤ heightBound B d := by
  induction d with
  | zero => exact hB
  | succ d ih =>
    rw [heightBound]
    nlinarith only [ih, sq_nonneg (heightBound B d - 1)]

theorem heightBound_mono {B : ℤ} (hB : 1 ≤ B) {d e : Nat} (hde : d ≤ e) :
    heightBound B d ≤ heightBound B e := by
  induction e with
  | zero => rw [Nat.eq_zero_of_le_zero hde]
  | succ e ih =>
    rcases Nat.eq_or_lt_of_le hde with he | he
    · rw [he]
    · have hprev := ih (Nat.le_of_lt_succ he)
      have hpos := one_le_heightBound hB e
      rw [heightBound]
      exact hprev.trans (by nlinarith only [hpos, sq_nonneg (heightBound B e - 1)])

theorem heightBound_closed (B : ℤ) (d : Nat) :
    heightBound B d = 2 ^ (2 ^ d - 1 : Nat) * B ^ (2 ^ d : Nat) := by
  induction d with
  | zero => simp [heightBound]
  | succ d ih =>
    have hp : 0 < (2 : Nat) ^ d := Nat.two_pow_pos _
    have he : (2 : Nat) ^ (d + 1) - 1 = 1 + ((2 ^ d - 1) + (2 ^ d - 1)) := by
      rw [Nat.pow_succ]
      omega
    rw [heightBound, ih, he, Nat.pow_succ, pow_add, pow_add, pow_mul]
    ring

inductive Expr (I : Type)
  | input (i : I)
  | literal (z : ℤ)
  | add (a b : Expr I)
  | sub (a b : Expr I)
  | mul (a b : Expr I)
  | div (a b : Expr I)

namespace Expr

variable {I : Type}

open Cost (Counted)

def eval (input : I → Fraction) : Expr I → Fraction
  | .input i => input i
  | .literal z => Fraction.ofInt z
  | .add a b => (a.eval input).add (b.eval input)
  | .sub a b => (a.eval input).sub (b.eval input)
  | .mul a b => (a.eval input).mul (b.eval input)
  | .div a b => (a.eval input).div (b.eval input)

def depth : Expr I → Nat
  | .input _ | .literal _ => 0
  | .add a b | .sub a b | .mul a b | .div a b => max a.depth b.depth + 1

def operations : Expr I → Nat
  | .input _ | .literal _ => 1
  | .add a b | .sub a b | .mul a b | .div a b => a.operations + b.operations + 8

def run (input : I → Fraction) : Expr I → Counted Fraction
  | .input i => ⟨input i, 1⟩
  | .literal z => ⟨Fraction.ofInt z, 1⟩
  | .add a b =>
    let x := a.run input
    let y := b.run input
    ⟨x.out.add y.out, x.steps + y.steps + 8⟩
  | .sub a b =>
    let x := a.run input
    let y := b.run input
    ⟨x.out.sub y.out, x.steps + y.steps + 8⟩
  | .mul a b =>
    let x := a.run input
    let y := b.run input
    ⟨x.out.mul y.out, x.steps + y.steps + 8⟩
  | .div a b =>
    let x := a.run input
    let y := b.run input
    ⟨x.out.div y.out, x.steps + y.steps + 8⟩

theorem run_out (input : I → Fraction) (e : Expr I) : (e.run input).out = e.eval input := by
  induction e <;> simp [run, eval, *]

theorem run_steps (input : I → Fraction) (e : Expr I) : (e.run input).steps = e.operations := by
  induction e <;> simp [run, operations, *]

def LiteralsFit (B : ℤ) : Expr I → Prop
  | .input _ => True
  | .literal z => |z| ≤ B
  | .add a b | .sub a b | .mul a b | .div a b => a.LiteralsFit B ∧ b.LiteralsFit B

theorem eval_fits {B : ℤ} (hB : 1 ≤ B) (input : I → Fraction)
    (hin : ∀ i, (input i).Fits B) (e : Expr I) (he : e.LiteralsFit B) :
    (e.eval input).Fits (heightBound B e.depth) := by
  induction e with
  | input i => exact hin i
  | literal z => exact Fraction.fits_ofInt hB he
  | add a b ihA ihB =>
    exact Fraction.fits_add
      ((ihA he.1).mono (heightBound_mono hB (le_max_left a.depth b.depth)))
      ((ihB he.2).mono (heightBound_mono hB (le_max_right a.depth b.depth)))
  | sub a b ihA ihB =>
    exact Fraction.fits_sub
      ((ihA he.1).mono (heightBound_mono hB (le_max_left a.depth b.depth)))
      ((ihB he.2).mono (heightBound_mono hB (le_max_right a.depth b.depth)))
  | mul a b ihA ihB =>
    exact Fraction.fits_mul
      ((ihA he.1).mono (heightBound_mono hB (le_max_left a.depth b.depth)))
      ((ihB he.2).mono (heightBound_mono hB (le_max_right a.depth b.depth)))
  | div a b ihA ihB =>
    exact Fraction.fits_div
      ((ihA he.1).mono (heightBound_mono hB (le_max_left a.depth b.depth)))
      ((ihB he.2).mono (heightBound_mono hB (le_max_right a.depth b.depth)))

theorem operations_le (e : Expr I) : e.operations ≤ 9 * 2 ^ e.depth - 8 := by
  induction e with
  | input _ | literal _ => change 1 ≤ 1; decide
  | add a b ihA ihB | sub a b ihA ihB | mul a b ihA ihB | div a b ihA ihB =>
    have ha : 2 ^ a.depth ≤ (2 : Nat) ^ max a.depth b.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left ..)
    have hb : 2 ^ b.depth ≤ (2 : Nat) ^ max a.depth b.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right ..)
    have hposA := Nat.two_pow_pos a.depth
    have hposB := Nat.two_pow_pos b.depth
    dsimp [operations, depth]
    rw [Nat.pow_succ]
    omega

end Expr

end ConvexLean.WordArithmetic
