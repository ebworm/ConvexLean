import ConvexLean.OrdinaryWindowWidths

/-! Register widths for comparisons and signed values in the dynamic marked layer. -/
namespace ConvexLean.OrdinaryEventWidths

open GeometricWordSize
open WordArithmetic (Fraction)
open OrdinaryWordCoverage (envelope registers fractionFields)
open OrdinaryWindowWidths (Fits comparisonRegisters comparisonRegisters_word)

variable {n : ℕ}

private theorem append_fits {bits : ℕ} {a b : List ℤ} (ha : Fits bits a) (hb : Fits bits b) :
    Fits bits (a ++ b) := fun z hz => (List.mem_append.mp hz).elim (ha z) (hb z)

/-- The reflected height tests evaluate the same formulae in reverse order. -/
def signedRegisters (d : Coordinates n) (upper : Bool) (a b : Operand n) : List ℤ :=
  if upper then comparisonRegisters d b a else comparisonRegisters d a b

/-- The status rank test evaluates strict height in both directions and tests x for a tie. -/
def statusRegisters (d : Coordinates n) (upper after : Bool) (a b ax bx : Operand n) : List ℤ :=
  (signedRegisters d upper a b ++ signedRegisters d upper b a) ++
    (if after then comparisonRegisters d bx ax else comparisonRegisters d ax bx)

theorem signedRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (upper : Bool) (a b : Operand n) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    Fits (envelope n degree) (signedRegisters d upper a b) := by
  cases upper
  · exact comparisonRegisters_word P x y degree hn hxy hx hy a b
  · exact comparisonRegisters_word P x y degree hn hxy hx hy b a

theorem statusRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (upper after : Bool) (a b ax bx : Operand n) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    Fits (envelope n degree) (statusRegisters d upper after a b ax bx) := by
  change Fits _ (statusRegisters _ upper after a b ax bx)
  unfold statusRegisters
  refine append_fits (append_fits
    (signedRegisters_word P x y degree hn hxy hx hy upper a b)
    (signedRegisters_word P x y degree hn hxy hx hy upper b a)) ?_
  cases after
  · exact comparisonRegisters_word P x y degree hn hxy hx hy ax bx
  · exact comparisonRegisters_word P x y degree hn hxy hx hy bx ax

private theorem result_registers {I : Type} (input : I → Fraction) (e : WordArithmetic.Expr I) :
    fractionFields (e.eval input) ⊆ registers input e := by
  intro z hz
  cases e <;> simp only [registers, WordArithmetic.Expr.eval, List.mem_append] at *
  · exact hz
  · exact hz
  · exact Or.inr hz
  · exact Or.inr hz
  · exact Or.inr hz
  · exact Or.inr hz

/-- Reflection negates the stored numerator without changing the denominator. -/
def signedValueRegisters (d : Coordinates n) (upper : Bool) (a : Operand n) : List ℤ :=
  let value := (a.formula.run d.fraction).out
  registers d.fraction a.formula ++ [if upper then -value.num else value.num, value.den]

theorem signedValueRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (upper : Bool) (a : Operand n) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    Fits (envelope n degree) (signedValueRegisters d upper a) := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  let value := a.formula.eval d.fraction
  obtain ⟨hRegs, _⟩ := OrdinaryIntegerDriver.runInteger_operands P x y degree hn hxy hx hy a a
  have hEval (z : ℤ) (hz : z ∈ fractionFields value) : |z| < (2 : ℤ)^envelope n degree :=
    hRegs z (List.mem_append_left _ (result_registers d.fraction a.formula hz))
  change Fits (envelope n degree) (signedValueRegisters d upper a)
  intro z hz
  simp only [signedValueRegisters, WordArithmetic.Expr.run_out, List.mem_append] at hz
  rcases hz with h | h
  · exact hRegs z (List.mem_append_left _ h)
  · change z ∈ [if upper then -value.num else value.num, value.den] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have hNum := hEval value.num (by simp [fractionFields])
      cases upper <;> simpa [abs_neg] using hNum
    · exact hEval value.den (by simp [fractionFields])

end ConvexLean.OrdinaryEventWidths
