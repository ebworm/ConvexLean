import ConvexLean.OrdinaryCutSolver
import ConvexLean.OrdinaryEventWidths

/-! Word widths for the finite local threshold check and a common budget for
    the short-word solver's comparisons, retained values, and allocation indices. -/
noncomputable section
namespace ConvexLean.OrdinaryCompleteComplexity

open GeometricWordSize
open WordArithmetic (Fraction Expr heightBound heightBound_closed heightBound_mono)
open OrdinaryWordCoverage (envelope registers)
open OrdinaryWindowWidths (Fits comparisonRegisters comparisonRegisters_word)
open OrdinaryEventWidths (signedRegisters signedRegisters_word statusRegisters statusRegisters_word
  signedValueRegisters signedValueRegisters_word)
open StartWindows (wordBits wordBits_bound)

variable {n : ℕ}

private theorem midpoint_depth (tag : Bool) (left right : Endpoints n) : (midpointExpr tag left right).depth ≤ 16 := by
  cases tag <;> simp [midpointExpr, slopeExpr, basePoint, fixedPoint, shearFactor, Expr.depth]

private theorem midpoint_literals (tag : Bool) (left right : Endpoints n) {B : ℤ} (hB : 2 ≤ B) :
    (midpointExpr tag left right).LiteralsFit B := by
  cases tag <;> simp [midpointExpr, slopeExpr, basePoint, fixedPoint, shearFactor, Expr.LiteralsFit] <;> omega

private def formulaPairRegisters (d : Coordinates n) (a b : Formula n) : List ℤ :=
  let left := (a.run d.fraction).out
  let right := (b.run d.fraction).out
  (registers d.fraction a ++ registers d.fraction b) ++ [left.num*right.den, right.num*left.den]

private theorem formulaPairRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (a b : Formula n) (ha : a.depth ≤ 16) (hb : b.depth ≤ 16)
    (hLitA : a.LiteralsFit (2*(n : ℤ)^degree)) (hLitB : b.LiteralsFit (2*(n : ℤ)^degree)) :
    Fits (envelope n degree) (formulaPairRegisters (EmptySparseWords.integerCoordinatesRun x y).out a b) := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  let B : ℤ := (n : ℤ)^degree
  let m := wordBits n*degree+1
  have hB : 1 ≤ B := one_le_pow₀ (by exact_mod_cast hn)
  have hInputs : ∀ s, (d.fraction s).Fits (2*B) := EmptySparseWords.integerCoordinates_fits P x y B hB hxy hx hy
  have hNat : n ≤ 2^wordBits n := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hCast : (n : ℤ) ≤ 2^wordBits n := by exact_mod_cast hNat
  have hPow : B ≤ (2 : ℤ)^(wordBits n*degree) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hCast degree
  have hSource : 2*B ≤ (2 : ℤ)^m := by
    rw [show m = wordBits n*degree+1 from rfl, pow_succ, mul_comm]
    gcongr
  have hCap : heightBound (2*B) 16 ≤ (2 : ℤ)^((m+1)*2^16) := by
    rw [heightBound_closed]
    calc
      _ ≤ 2^(2^16-1) * ((2 : ℤ)^m)^(2^16) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) hSource _) (by positivity)
      _ = 2^(2^16-1 + m*2^16) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := by apply pow_le_pow_right₀ (by norm_num); rw [Nat.add_mul, Nat.one_mul]; omega
  have hFirst : (a.eval d.fraction).Fits ((2 : ℤ)^((m+1)*2^16)) :=
    (Expr.eval_fits (by omega) _ hInputs _ hLitA).mono ((heightBound_mono (by omega) ha).trans hCap)
  have hSecond : (b.eval d.fraction).Fits ((2 : ℤ)^((m+1)*2^16)) :=
    (Expr.eval_fits (by omega) _ hInputs _ hLitB).mono ((heightBound_mono (by omega) hb).trans hCap)
  obtain ⟨hAB, hBA⟩ := Fraction.sideProducts_fit hFirst hSecond
  rw [← pow_mul, Nat.mul_comm _ 2] at hAB hBA
  have hWidth : 2*((m+1)*2^16) < envelope n degree := by
    change FastOrdinary.comparisonBits n degree < _
    unfold envelope
    omega
  have hWiden := pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) hWidth
  have hRead (e : Formula n) (he : e.depth ≤ 16) (hL : e.LiteralsFit (2*B)) (z : ℤ)
      (hz : z ∈ registers d.fraction e) : |z| < (2 : ℤ)^envelope n degree := by
    have hRaw := OrdinaryWordCoverage.registers_fit (by omega) d.fraction hInputs e hL z hz
    exact (hRaw.trans ((heightBound_mono (by omega) he).trans hCap)).trans_lt
      (pow_lt_pow_right₀ (by norm_num) (by omega : (m+1)*2^16 < envelope n degree))
  intro z hz
  simp only [formulaPairRegisters, Expr.run_out, List.mem_append] at hz
  rcases hz with (h | h) | h
  · exact hRead a ha hLitA z h
  · exact hRead b hb hLitB z h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hAB.trans_lt hWiden
    · exact hBA.trans_lt hWiden

/-- The finite threshold and edge slope compared in the sliced first layer. -/
def localCutRegisters (d : Coordinates n) (tag : Bool) (left right edge : Endpoints n) : List ℤ :=
  formulaPairRegisters d (midpointExpr tag left right) (Operand.markedSlope tag none edge).formula

theorem localCutRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (tag : Bool) (left right edge : Endpoints n) :
    Fits (envelope n degree) (localCutRegisters (EmptySparseWords.integerCoordinatesRun x y).out tag left right edge) := by
  let b := Operand.markedSlope tag none edge
  have hB : 1 ≤ (n : ℤ)^degree := one_le_pow₀ (by exact_mod_cast hn)
  exact formulaPairRegisters_word P x y degree hn hxy hx hy _ _ (midpoint_depth tag left right) b.depth_le
    (midpoint_literals tag left right (by omega)) (b.literalsFit (by omega))

/-- Both cut midpoints and cross products used in the selected-mark sort and deduplication. -/
def cutMarkRegisters (d : Coordinates n) (tag : Bool) (a b : OrdinaryWordAgenda.CutMark n) : List ℤ :=
  formulaPairRegisters d (midpointExpr tag a.left a.right) (midpointExpr tag b.left b.right)

theorem cutMarkRegisters_word (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (tag : Bool) (a b : OrdinaryWordAgenda.CutMark n) :
    Fits (envelope n degree) (cutMarkRegisters (EmptySparseWords.integerCoordinatesRun x y).out tag a b) := by
  have hB : 1 ≤ (n : ℤ)^degree := one_le_pow₀ (by exact_mod_cast hn)
  exact formulaPairRegisters_word P x y degree hn hxy hx hy _ _ (midpoint_depth tag a.left a.right)
    (midpoint_depth tag b.left b.right) (midpoint_literals tag a.left a.right (by omega))
    (midpoint_literals tag b.left b.right (by omega))

inductive Access (n : ℕ)
  | compare (a b : Operand n)
  | signedCompare (upper : Bool) (a b : Operand n)
  | status (upper after : Bool) (a b ax bx : Operand n)
  | readValue (upper : Bool) (a : Operand n)
  | finiteLocal (tag : Bool) (left right edge : Endpoints n)
  | selectedMarks (tag : Bool) (a b : OrdinaryWordAgenda.CutMark n)

def Access.fields (d : Coordinates n) : Access n → List ℤ
  | .compare a b => comparisonRegisters d a b
  | .signedCompare upper a b => signedRegisters d upper a b
  | .status upper after a b ax bx => statusRegisters d upper after a b ax bx
  | .readValue upper a => signedValueRegisters d upper a
  | .finiteLocal tag left right edge => localCutRegisters d tag left right edge
  | .selectedMarks tag a b => cutMarkRegisters d tag a b

def Access.steps (d : Coordinates n) : Access n → ℕ
  | .compare a b => (compareRun d a b).steps
  | .signedCompare upper a b => (ShortWordBridge.signedLess upper d a b).steps
  | .status upper after a b ax bx => (ShortWordBridge.statusCompare upper after d a b ax bx).steps
  | .readValue _ a => (a.formula.run d.fraction).steps + 8
  | .finiteLocal tag left right edge =>
    let cut := (midpointExpr tag left right).run d.fraction
    let slope := ((Operand.markedSlope tag none edge).formula.run d.fraction)
    cut.steps + slope.steps + 8
  | .selectedMarks tag a b =>
    ((midpointExpr tag a.left a.right).run d.fraction).steps +
      ((midpointExpr tag b.left b.right).run d.fraction).steps + 24

theorem Access.constant_steps (d : Coordinates n) (a : Access n) : Access.steps d a ≤ 3538932 := by
  cases a with
  | compare a b => exact (compareRun_steps _ _ _).trans (by decide)
  | signedCompare upper a b => exact (ShortWordBridge.signedLess_steps _ _ _ _).trans (by decide)
  | status upper after a b ax bx => exact ShortWordBridge.statusCompare_steps _ _ _ _ _ _ _
  | readValue upper a =>
    have h := a.operationsBound
    change (a.formula.run d.fraction).steps + 8 ≤ _
    simp only [Expr.run_steps]
    omega
  | finiteLocal tag left right edge =>
    let slope := Operand.markedSlope tag none edge
    have hSlope := slope.operationsBound
    have hCut : ((midpointExpr tag left right).run d.fraction).steps ≤ 1008 := by
      rw [Expr.run_steps]
      cases tag <;> simp [midpointExpr, slopeExpr, basePoint, fixedPoint, shearFactor, Expr.operations]
    change ((midpointExpr tag left right).run d.fraction).steps + (slope.formula.run d.fraction).steps + 8 ≤ _
    simp only [Expr.run_steps] at hCut ⊢
    omega

  | selectedMarks tag a b =>
    cases tag <;> simp [Access.steps, midpointExpr, slopeExpr, basePoint, fixedPoint, shearFactor,
      Expr.run_steps, Expr.operations]

theorem Access.fits_all (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (a : Access n) : Fits (envelope n degree) (Access.fields (EmptySparseWords.integerCoordinatesRun x y).out a) := by
  cases a with
  | compare a b => exact comparisonRegisters_word P x y degree hn hxy hx hy a b
  | signedCompare upper a b => exact signedRegisters_word P x y degree hn hxy hx hy upper a b
  | status upper after a b ax bx => exact statusRegisters_word P x y degree hn hxy hx hy upper after a b ax bx
  | readValue upper a => exact signedValueRegisters_word P x y degree hn hxy hx hy upper a
  | finiteLocal tag left right edge => exact localCutRegisters_word P x y degree hn hxy hx hy tag left right edge
  | selectedMarks tag a b => exact cutMarkRegisters_word P x y degree hn hxy hx hy tag a b

/-- This allocation envelope is conservative. It keeps every charged cell
    associated with the run, including transient cells. -/
def reservedWords (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : ℕ :=
  EmptySparseSpace.regionWords (OrdinaryCutSolver.runInteger P x y hxy).steps

theorem allocation_bound (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) (allocated : List ℕ)
    (hCharged : allocated.length ≤ (OrdinaryCutSolver.runInteger P x y hxy).steps)
    (hSize : ∀ words ∈ allocated, words ≤ 64) : allocated.sum ≤ reservedWords P x y hxy :=
  EmptySparseSpace.regionWords_bounds_allocations allocated hCharged hSize

def unifiedBits (n degree : ℕ) : ℕ := 25 + envelope n degree

theorem unifiedBits_log (n degree : ℕ) :
    unifiedBits n degree ≤ (131072*degree+262430)*(n.log2+2) := by
  let k := n.log2+2
  have h := OrdinaryWordCoverage.envelope_log n degree
  have hK : 1 ≤ k := by dsimp [k]; omega
  have h25 := Nat.mul_le_mul_left 25 hK
  change 25+envelope n degree ≤ (131072*degree+262405+25)*k
  rw [Nat.add_mul]
  change _ ≤ (131072*degree+262405)*k + 25*k
  have h' : envelope n degree ≤ (131072*degree+262405)*k := h
  omega

theorem reservedWords_fit (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    reservedWords P x y hxy < 2^unifiedBits n degree := by
  have h := OrdinaryCutSolver.runInteger_counter P x y degree hxy
  change 64*(OrdinaryCutSolver.runInteger P x y hxy).steps < 2^unifiedBits n degree
  calc
    _ < 2^6 * 2^(19+envelope n degree) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := by simp only [unifiedBits, ← Nat.pow_add, ← Nat.add_assoc]

theorem address_word (P : Input n) (x y : Fin n → ℤ) (degree address : ℕ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hAddress : address ≤ reservedWords P x y hxy) : address < 2^unifiedBits n degree :=
  hAddress.trans_lt (reservedWords_fit P x y degree hxy)

theorem peak_allocation_bound (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (snapshots : List (List ℕ))
    (hCharged : ∀ live ∈ snapshots, live.length ≤ (OrdinaryCutSolver.runInteger P x y hxy).steps)
    (hSize : ∀ live ∈ snapshots, ∀ words ∈ live, words ≤ 64) :
    (snapshots.map List.sum).foldr max 0 ≤ reservedWords P x y hxy := by
  induction snapshots with
  | nil => exact Nat.zero_le _
  | cons live snapshots ih =>
    change max live.sum ((snapshots.map List.sum).foldr max 0) ≤ _
    exact max_le (allocation_bound P x y hxy live (hCharged live List.mem_cons_self) (hSize live List.mem_cons_self))
      (ih (fun list h => hCharged list (List.mem_cons_of_mem _ h)) (fun list h => hSize list (List.mem_cons_of_mem _ h)))

theorem reservedWords_paper (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (reservedWords P x y hxy : ℝ) ≤
      64 * ((500000 * (100000 * (44215200 * FastOrdinary.selectionFactor + 63181464))) *
        ShortStarts.paperRate (n+1) (wordBits n)) := by
  change ((64*(OrdinaryCutSolver.runInteger P x y hxy).steps : ℕ) : ℝ) ≤ _
  push_cast
  exact mul_le_mul_of_nonneg_left (OrdinaryCutSolver.runInteger_paper P x y hxy) (by norm_num)

theorem output_length (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (OrdinaryCutSolver.runInteger P x y hxy).out.length ≤ n ∧
      (OrdinaryCutSolver.runInteger P x y hxy).out.length < 2^unifiedBits n degree := by
  let out := (OrdinaryCutSolver.runInteger P x y hxy).out
  have hUnique := (OrdinaryCutSolver.runInteger_optimal P x y hxy).nodup
  have hN : out.length ≤ n := by
    simpa [out, List.toFinset_card_of_nodup hUnique] using out.toFinset.card_le_univ
  have hBits : wordBits n < unifiedBits n degree := by unfold unifiedBits envelope; omega
  have hWidth : n ≤ 2^wordBits n := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  exact ⟨hN, hN.trans_lt (hWidth.trans_lt (Nat.pow_lt_pow_right (by decide) hBits))⟩

theorem estimate_control (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (R : ShortWordBridge.PreparedRank P) (degree : ℕ) {triangle : List (Fin n)}
    (hTriangle : (OrdinaryIntegerPrecheck.run d R).out = .hasTriangle triangle) :
    let U := (OrdinaryIntegerEstimate.run d R).out
    let b := (OrdinaryWordCoverage.buildBits n).out
    let load := (OrdinaryWordCoverage.buildLoad n U b).out
    3 ≤ U ∧ U ≤ n ∧
      (∀ x ∈ [U^3,1024*n*b^2,U^2,1024*n*b,b,2*n,n+U-1,load], x < 2^unifiedBits n degree) ∧
      (¬ StartWindows.directCase .shortWords n b U →
        ∃ last, (StartWindows.stoppingScale .shortWords load U).out = some last ∧ ∀ k ≤ last+1,
          ∀ x ∈ [StartWindows.scale k,8*StartWindows.scale k,64*load*(StartWindows.scale k)^2,U^2,
            StartWindows.scaleWidth load k,2*StartWindows.scaleWidth load k], x < 2^unifiedBits n degree) := by
  let U := (OrdinaryIntegerEstimate.run d R).out
  rw [OrdinaryIntegerPrecheck.run_out d hd R] at hTriangle
  obtain ⟨s, hSize, hPos, hBest⟩ := OrdinaryPrecheck.triangle_outcome_maximum R.input hTriangle
  have hEstimate := Estimate.estimate_bounds R.input R.input_x_injective hSize hPos hBest
  have hU : U = (Estimate.estimate R.input).out := OrdinaryIntegerEstimate.run_out P d hd R
  have hLower : 3 ≤ U := by rw [hU]; exact hEstimate.1
  have hUCard : U ≤ s.card := by rw [hU]; exact hEstimate.2.2
  have hUpper : U ≤ n := hUCard.trans (by simpa using s.card_le_univ)
  have hBits := (OrdinaryWordCoverage.buildBits_verified n).1
  have hLoad := (OrdinaryWordCoverage.buildLoad_for_bits n U).1
  have hPower : 2^envelope n degree ≤ (2 : ℕ)^unifiedBits n degree :=
    Nat.pow_le_pow_right (by decide) (by unfold unifiedBits; omega)
  change 3 ≤ U ∧ U ≤ n ∧ _ ∧ _
  rw [hLoad, hBits]
  refine ⟨hLower, hUpper, fun x h => (OrdinaryWordCoverage.direct_operand_words n U degree hUpper x h).trans_le hPower, ?_⟩
  intro hIndirect
  obtain ⟨last, hLast, hControl⟩ := OrdinaryWordCoverage.actual_stop_words n U degree (by omega) hUpper hIndirect
  exact ⟨last, hLast, fun k hk x hx => (hControl k hk x hx).trans_le hPower⟩

theorem words_and_complexity (P : Input n) (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree) :
    let run := OrdinaryCutSolver.runInteger P x y hxy
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    Optimal P run.out ∧
      (run.steps : ℝ) ≤ (500000 * (100000 * (44215200 * FastOrdinary.selectionFactor + 63181464))) *
        ShortStarts.paperRate (n+1) (wordBits n) ∧
      (∀ a : Access n, Fits (unifiedBits n degree) (Access.fields d a) ∧ Access.steps d a ≤ 3538932) ∧
      run.steps < 2^unifiedBits n degree ∧ reservedWords P x y hxy < 2^unifiedBits n degree := by
  refine ⟨OrdinaryCutSolver.runInteger_optimal P x y hxy, OrdinaryCutSolver.runInteger_paper P x y hxy, ?_, ?_,
    reservedWords_fit P x y degree hxy⟩
  · intro a
    refine ⟨?_, Access.constant_steps _ a⟩
    intro z hz
    have h := Access.fits_all P x y degree hn hxy hx hy a z hz
    exact h.trans_le (pow_le_pow_right₀ (by norm_num) (show envelope n degree ≤ unifiedBits n degree by unfold unifiedBits; omega))
  · exact (OrdinaryCutSolver.runInteger_counter P x y degree hxy).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold unifiedBits; omega))

end ConvexLean.OrdinaryCompleteComplexity
