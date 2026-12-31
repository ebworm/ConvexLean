import ConvexLean.OrdinaryWindowWords

/-! Bound the natural addresses and signed geometry registers used by the
    integer window agenda over the ordinary driver's actual coordinates. -/
namespace ConvexLean.OrdinaryWindowWidths

open GeometricWordSize
open WordArithmetic (Fraction)
open StartWindows (wordBits wordBits_pos wordBits_bound)
open OrdinaryWordCoverage (envelope registers fractionFields mulFields)

variable {m n : ℕ}

abbrev Fits (bits : ℕ) (fields : List ℤ) : Prop := ∀ z ∈ fields, |z| < (2 : ℤ)^bits

/-- Both expression evaluations and the two integer products of `compareRun`. -/
def comparisonRegisters (d : Coordinates n) (a b : Operand n) : List ℤ :=
  let left := (a.formula.run d.fraction).out
  let right := (b.formula.run d.fraction).out
  (registers d.fraction a.formula ++ registers d.fraction b.formula) ++
    [left.num * right.den, right.num * left.den]

theorem comparisonRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree) (a b : Operand n) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    Fits (envelope n degree) (comparisonRegisters d a b) := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  obtain ⟨hRegs, hProducts⟩ := OrdinaryIntegerDriver.runInteger_operands P x y degree hn hxy hx hy a b
  change Fits (envelope n degree) (comparisonRegisters d a b)
  intro z hz
  simp only [comparisonRegisters, WordArithmetic.Expr.run_out] at hz
  rcases List.mem_append.mp hz with h | h
  · exact hRegs z h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hProducts.1
    · exact hProducts.2

def slopeRegisters (d : Coordinates n) (tag : Bool) (left right : Endpoints n) : List ℤ :=
  comparisonRegisters d (.markedSlope tag none left) (.markedSlope tag none right)

/-- The window compares endpoint slopes in both directions to identify equal keys. -/
def eventRegisters (d : Coordinates n) (tag : Bool) (a b : OrdinaryWordAgenda.Event m n) : List ℤ :=
  slopeRegisters d tag a.edge b.edge ++ slopeRegisters d tag b.edge a.edge

theorem eventRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (tag : Bool) (a b : OrdinaryWordAgenda.Event m n) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    Fits (envelope n degree) (eventRegisters d tag a b) := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  change Fits (envelope n degree) (eventRegisters d tag a b)
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact comparisonRegisters_word P x y degree hn hxy hx hy
      (.markedSlope tag none a.edge) (.markedSlope tag none b.edge) z h
  · exact comparisonRegisters_word P x y degree hn hxy hx hy
      (.markedSlope tag none b.edge) (.markedSlope tag none a.edge) z h

def midpointRegisters (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) : List ℤ :=
  match (OrdinaryAgendaProbe.firstCut d tag query table).out with
  | none => []
  | some (left, right) => registers d.fraction (midpointExpr tag left right)

theorem midpointRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    Fits (envelope n degree) (midpointRegisters d tag query table) := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  change Fits (envelope n degree) (midpointRegisters d tag query table)
  intro z hz
  cases he : (OrdinaryAgendaProbe.firstCut d tag query table).out with
  | none => exact (List.not_mem_nil (by simpa only [midpointRegisters, he] using hz)).elim
  | some cut =>
    obtain ⟨left, right⟩ := cut
    exact OrdinaryInitialWords.runInteger_midpoint_registers P x y degree hn hxy hx hy tag left right z
      (by simpa only [midpointRegisters, he] using hz)

private theorem midpoint_fields (d : Coordinates n) (tag : Bool) (a b : Endpoints n) :
    fractionFields ((midpointExpr tag a b).run d.fraction).out ⊆ registers d.fraction (midpointExpr tag a b) := by
  intro z hz
  rw [WordArithmetic.Expr.run_out] at hz
  unfold midpointExpr
  simp only [registers, List.mem_append]
  exact Or.inr (by
    simpa only [midpointExpr, WordArithmetic.Expr.eval, Fraction.div, fractionFields, Fraction.mul, mulFields] using hz)

theorem gap_fields (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) (f : Fraction)
    (h : (OrdinaryAgendaProbe.gap d tag query table).out = some f) :
    fractionFields f ⊆ midpointRegisters d tag query table := by
  cases he : (OrdinaryAgendaProbe.firstCut d tag query table).out with
  | none => simp [OrdinaryAgendaProbe.gap, he] at h
  | some cut =>
    obtain ⟨left, right⟩ := cut
    simp only [OrdinaryAgendaProbe.gap, he, Option.some.injEq] at h
    rw [← h]
    simpa only [midpointRegisters, he] using midpoint_fields d tag left right

theorem gap_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) (f : Fraction) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    (OrdinaryAgendaProbe.gap d tag query table).out = some f →
      |f.num| < (2 : ℤ)^envelope n degree ∧ f.den < (2 : ℤ)^envelope n degree := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  change (OrdinaryAgendaProbe.gap d tag query table).out = some f → _
  intro hGap
  have hFields := gap_fields d tag query table f hGap
  have hWords := midpointRegisters_word P x y degree hn hxy hx hy tag query table
  change Fits (envelope n degree) (midpointRegisters d tag query table) at hWords
  have hNum := hWords f.num (hFields (by simp [fractionFields]))
  have hDen := hWords f.den (hFields (by simp [fractionFields]))
  exact ⟨hNum, by simpa only [abs_of_pos f.den_pos] using hDen⟩

private theorem address_bound (n degree : ℕ) : n^2 < 2^envelope n degree := by
  let b := wordBits n
  have hN : n ≤ 2^b := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hPow : n^2 ≤ 2^(b*2) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hN _
  have hWide : b*2 < envelope n degree := by
    change b*2 < FastOrdinary.comparisonBits n degree + 5*b + 128
    omega
  exact hPow.trans_lt (Nat.pow_lt_pow_right (by decide) hWide)

/-- Bound the table addresses for the two endpoint arrays built by the actual driver. -/
theorem probe_words (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (tag : Bool) (query : Endpoints n) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    let hd := EmptySparseWords.integerCoordinates_realizes P x y hxy
    let setup := (OrdinaryPairTable.prepare P d hd).out
    let table := if tag then setup.down else setup.up
    let trace := OrdinaryAgendaProbe.trace d tag query table
    (OrdinaryAgendaProbe.probe d tag query table).out < 2^envelope n degree ∧
      (∀ i ∈ trace.addresses, i < 2^envelope n degree) ∧
      (∀ i ∈ trace.reads, ∃ next, table[i]? = some next ∧ Fits (envelope n degree) (slopeRegisters d tag query next)) := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  let hd := EmptySparseWords.integerCoordinates_realizes P x y hxy
  let setup := (OrdinaryPairTable.prepare P d hd).out
  let table := if tag then setup.down else setup.up
  let trace := OrdinaryAgendaProbe.trace d tag query table
  have hTable : table = (OrdinaryPairTable.originals d setup.rank tag).out := by cases tag <;> rfl
  have hSize : table.size ≤ n^2 := by
    rw [hTable, OrdinaryPairTable.originals_size d hd]
    exact CrossingBound.pairSlopes_card_le _
  have hWide := hSize.trans_lt (address_bound n degree)
  have hTrace : trace.result = (OrdinaryAgendaProbe.probe d tag query table).out ∧ trace.result ≤ table.size ∧
      (∀ i ∈ trace.reads, i < table.size) ∧ (∀ i ∈ trace.addresses, i ≤ table.size) :=
    OrdinaryAgendaProbe.trace_spec d tag query table
  change (OrdinaryAgendaProbe.probe d tag query table).out < 2^envelope n degree ∧
      (∀ i ∈ trace.addresses, i < 2^envelope n degree) ∧
      (∀ i ∈ trace.reads, ∃ next, table[i]? = some next ∧ Fits (envelope n degree) (slopeRegisters d tag query next))
  rw [← hTrace.1]
  refine ⟨hTrace.2.1.trans_lt hWide, fun i hi => (hTrace.2.2.2 i hi).trans_lt hWide, ?_⟩
  intro i hi
  have hIndex := hTrace.2.2.1 i hi
  exact ⟨table[i]'hIndex, Array.getElem?_eq_getElem hIndex,
    comparisonRegisters_word P x y degree hn hxy hx hy (.markedSlope tag none query) (.markedSlope tag none table[i])⟩

/-- All fractions and products visited during one midpoint lookup. -/
def lookupRegisters (d : Coordinates n) (tag : Bool) (query : Endpoints n) (table : Array (Endpoints n)) : List ℤ :=
  ((OrdinaryAgendaProbe.trace d tag query table).reads.flatMap fun i =>
    match table[i]? with
    | none => []
    | some next => slopeRegisters d tag query next) ++ midpointRegisters d tag query table

theorem lookupRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (tag : Bool) (query : Endpoints n) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    let hd := EmptySparseWords.integerCoordinates_realizes P x y hxy
    let setup := (OrdinaryPairTable.prepare P d hd).out
    let table := if tag then setup.down else setup.up
    Fits (envelope n degree) (lookupRegisters d tag query table) := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  let hd := EmptySparseWords.integerCoordinates_realizes P x y hxy
  let setup := (OrdinaryPairTable.prepare P d hd).out
  let table := if tag then setup.down else setup.up
  change Fits (envelope n degree) (lookupRegisters d tag query table)
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · obtain ⟨i, hi, hz⟩ := List.mem_flatMap.mp h
    have hProbes := (probe_words P x y degree hn hxy hx hy tag query).2.2
    change ∀ i ∈ (OrdinaryAgendaProbe.trace d tag query table).reads,
      ∃ next, table[i]? = some next ∧ Fits (envelope n degree) (slopeRegisters d tag query next) at hProbes
    obtain ⟨next, hRead, hWords⟩ := hProbes i hi
    rw [hRead] at hz
    exact hWords z hz
  · exact midpointRegisters_word P x y degree hn hxy hx hy tag query table z h

theorem output_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    let result := OrdinaryWindowWords.runInteger P x y hxy
    result.out.length ≤ n ∧ result.out.length < 2^envelope n degree := by
  change (OrdinaryWindowWords.runInteger P x y hxy).out.length ≤ _ ∧
    (OrdinaryWindowWords.runInteger P x y hxy).out.length < _
  rw [OrdinaryWindowWords.runInteger_out]
  exact OrdinaryWordCoverage.score_word P .shortWords degree

private theorem warmup_bound (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (OrdinaryInitialWords.runInteger P x y hxy).steps ≤ 2^(5 * wordBits n + 105) := by
  let b := wordBits n
  let cap := (n + 1)^2 * b
  have hCapN : (n + 1)^2 ≤ cap := Nat.le_mul_of_pos_right _ (wordBits_pos n)
  have hN : n ≤ cap := calc
    _ ≤ (n + 1)^2 := by rw [pow_two]; exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    _ ≤ _ := hCapN
  have hOne : 1 ≤ cap := (Nat.succ_le_iff.mpr (Nat.pow_pos (Nat.succ_pos _))).trans hCapN
  have hPow : 2*n ≤ 2^b := wordBits_bound n
  have hn : n + 1 ≤ 2^(b+1) := by
    have hp : 0 < 2^b := Nat.two_pow_pos _
    rw [Nat.pow_succ]
    omega
  have hb : b ≤ 2^b := Nat.lt_two_pow_self.le
  have hCap : cap ≤ 2^(3*b+2) := calc
    _ ≤ (2^(b+1))^2 * 2^b := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hb
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  have hExtra : 63174464 * cap ≤ 2^(5*b+103) := calc
    _ ≤ 2^26 * 2^(3*b+2) := Nat.mul_le_mul (by decide) hCap
    _ = 2^(26+(3*b+2)) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hBase := OrdinaryIntegerDriver.runInteger_steps P x y hxy
  have hInit := OrdinaryInitialWords.runInteger_steps P x y hxy
  have hMain := FastOrdinary.short_operation_counter P
  change (OrdinaryIntegerDriver.runInteger P x y hxy).steps ≤ (FastOrdinary.run P .shortWords).steps + 15600200 * cap at hBase
  change (OrdinaryInitialWords.runInteger P x y hxy).steps ≤ 2 * (OrdinaryIntegerDriver.runInteger P x y hxy).steps +
    536*n+28+31973500*cap at hInit
  change (FastOrdinary.run P .shortWords).steps ≤ 2^(5*b+103) at hMain
  change _ ≤ 2^(5*b+105)
  rw [show 5*b+105 = (5*b+103)+2 by omega, Nat.pow_add]
  omega

/-- The extra comparisons fit within the headroom of the existing word envelope. -/
theorem counter_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (OrdinaryWindowWords.runInteger P x y hxy).steps < 2^envelope n degree := by
  let b := wordBits n
  have hWidth : 17 + (5*b+105) < envelope n degree := by
    change 17 + (5*b+105) < FastOrdinary.comparisonBits n degree + 5*b+128
    omega
  calc
    _ ≤ 100000 * (OrdinaryInitialWords.runInteger P x y hxy).steps := (OrdinaryWindowWords.runInteger_ref P x y hxy).2
    _ ≤ 2^17 * 2^(5*b+105) := Nat.mul_le_mul (by decide) (warmup_bound P x y hxy)
    _ = 2^(17+(5*b+105)) := (Nat.pow_add ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) hWidth

end ConvexLean.OrdinaryWindowWidths
