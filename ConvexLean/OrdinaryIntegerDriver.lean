import ConvexLean.OrdinaryPairTable
import ConvexLean.EmptySparseWords

/-! Integer preprocessing for the ordinary short driver. The slope table
    retains original endpoint indices up to the real-facing selector. -/

noncomputable section

namespace ConvexLean.OrdinaryIntegerDriver

open Cost (Counted)
open GeometricWordSize
open OrdinaryWordCoverage (actualRank actualTables completeWithIntegerControls)
open ShortWordBridge (PreparedRank)
open StartWindows (inRun wordBits wordBits_pos)

variable {n : ℕ}

def handoff (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n)) : Counted (Array ℝ) :=
  let slopes := table.map fun e => ((Operand.markedSlope tag none e).formula.run d.fraction).out.value
  ⟨slopes,589840*table.size+8⟩

theorem handoff_out (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n)) :
    (handoff d tag table).out = table.map (OrdinaryPairTable.decode d tag) := by
  simp only [handoff,WordArithmetic.Expr.run_out]
  rfl

def handoffInput (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (R : PreparedRank P) : Counted (Input n) := by
  let row := Vector.ofFn fun i : Fin n =>
    let p := fixedPoint (R.origin i)
    ((p.1.run d.fraction).out.value,(p.2.run d.fraction).out.value)
  have hRow (i : Fin n) : row[i.val]'i.isLt = R.input.pt i := by
    simpa only [row,Vector.getElem_ofFn,WordArithmetic.Expr.run_out,FormulaPoint.value,Formula.value]
      using ShortWordBridge.fixedPoint_ranked P R d hd i
  exact ⟨⟨fun i => row[i.val]'i.isLt,fun i j he => R.input.distinct (by simpa only [hRow] using he)⟩,320*n+8⟩

theorem handoffInput_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) :
    (handoffInput P d hd R).out = R.input := by
  have hPoint : (handoffInput P d hd R).out.pt = R.input.pt := by
    funext i
    simpa only [handoffInput,Vector.getElem_ofFn,WordArithmetic.Expr.run_out,FormulaPoint.value,Formula.value]
      using ShortWordBridge.fixedPoint_ranked P R d hd i
  generalize (handoffInput P d hd R).out = A at hPoint ⊢
  generalize R.input = B at hPoint ⊢
  cases A
  cases B
  cases hPoint
  rfl

def finish (Q : Input n) (sorted : Bool → Array ℝ) : Counted (List (Fin n)) :=
  completeWithIntegerControls Q (fun tag => IntervalEndpoints.fastWindowSelector (inRun Q tag) (sorted tag)) sorted

private theorem reference_tables (Q : Input n) :
    (fun tag : Bool => if tag then (SlopeTable.run (inRun Q true)).out else
      (SlopeTable.run (inRun Q false)).out) = actualTables Q := by
  funext tag
  cases tag <;> rfl

private theorem reference_out (P : Input n) :
    (OrdinaryWordCoverage.runWithIntegerControls P).out =
      (finish (actualRank P).input (actualTables (actualRank P).input)).out.map (actualRank P).origin := by
  unfold OrdinaryWordCoverage.runWithIntegerControls OrdinaryWordCoverage.solveRankedWithIntegerControls
  dsimp only
  change (finish (actualRank P).input _).out.map _ = _
  rw [reference_tables]
  rfl

private theorem reference_fee (P : Input n) :
    let ref := finish (actualRank P).input (actualTables (actualRank P).input)
    ref.steps+6*ref.out.length+16 ≤ (OrdinaryWordCoverage.runWithIntegerControls P).steps := by
  let R := actualRank P
  let sorted := fun tag : Bool => if tag then (SlopeTable.run (inRun R.input true)).out
    else (SlopeTable.run (inRun R.input false)).out
  let polygon := finish R.input sorted
  rw [← reference_tables R.input]
  change polygon.steps+6*polygon.out.length+16 ≤ (CoordinateCost.run P).steps +
    (RankInput.run (CoordinateCost.run P).out (FastOrdinary.prepared_x_injective P)).steps +
    ((SlopeTable.run (inRun R.input false)).steps+(SlopeTable.run (inRun R.input true)).steps+
      polygon.steps+20)+6*polygon.out.length+16
  omega

def run (P : Input n) (d : Coordinates n) (hd : d.Realizes P) : Counted (List (Fin n)) :=
  let setup := OrdinaryPairTable.prepare P d hd
  let R := setup.out.rank
  let Q := handoffInput P d hd R
  let up := handoff d false setup.out.up
  let down := handoff d true setup.out.down
  let polygon := finish Q.out (fun tag => if tag then down.out else up.out)
  ⟨polygon.out.map R.origin,setup.steps+Q.steps+up.steps+down.steps+polygon.steps+6*polygon.out.length+16⟩

private theorem setup_handoff (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    let T := (OrdinaryPairTable.prepare P d hd).out
    let slopes := fun tag : Bool => if tag then (handoff d true T.down).out else (handoff d false T.up).out
    T.rank = actualRank P ∧ slopes = actualTables (actualRank P).input := by
  obtain ⟨hR,hUp,hDown⟩ := OrdinaryPairTable.prepare_decodes P d hd
  refine ⟨hR,?_⟩
  funext tag
  cases tag
  · simpa only [Bool.false_eq_true,ite_false,handoff_out] using hUp
  · simpa only [ite_true,handoff_out] using hDown

theorem run_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    (run P d hd).out = (OrdinaryWordCoverage.runWithIntegerControls P).out := by
  obtain ⟨hR,hSorted⟩ := setup_handoff P d hd
  simp only [run,handoffInput_out,hR,hSorted,reference_out]

theorem run_steps (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    (run P d hd).steps ≤ (OrdinaryWordCoverage.runWithIntegerControls P).steps +
      15600000*((n+1)^2*wordBits n) := by
  let cap := (n+1)^2*wordBits n
  let T := (OrdinaryPairTable.prepare P d hd).out
  have hSetup := OrdinaryPairTable.prepare_steps P d hd
  have hSize (tag : Bool) : (OrdinaryPairTable.originals d T.rank tag).out.size ≤ cap := by
    rw [OrdinaryPairTable.originals_size d hd]
    exact (CrossingBound.pairSlopes_card_le _).trans
      ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans (Nat.le_mul_of_pos_right _ (wordBits_pos n)))
  have hOne : 1 ≤ cap := Nat.succ_le_iff.mpr (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (wordBits_pos n))
  have hnSq : n ≤ (n+1)^2 := by
    rw [pow_two]
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have hnCap : n ≤ cap := hnSq.trans (Nat.le_mul_of_pos_right _ (wordBits_pos n))
  have hUp : T.up.size ≤ cap := hSize false
  have hDown : T.down.size ≤ cap := hSize true
  obtain ⟨hR,hSorted⟩ := setup_handoff P d hd
  have hFee := reference_fee P
  simp only [run,handoffInput_out,hR,hSorted]
  change (OrdinaryPairTable.prepare P d hd).steps+(320*n+8)+(589840*T.up.size+8)+(589840*T.down.size+8)+_+_+16 ≤ _
  omega

def runInteger (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Counted (List (Fin n)) :=
  let coords := EmptySparseWords.integerCoordinatesRun x y
  let chosen := run P coords.out (EmptySparseWords.integerCoordinates_realizes P x y hxy)
  ⟨chosen.out,coords.steps+chosen.steps+4⟩

theorem runInteger_out (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (runInteger P x y hxy).out = (FastOrdinary.run P .shortWords).out :=
  (run_out P _ _).trans (OrdinaryWordCoverage.runWithIntegerControls_out P)

theorem runInteger_optimal (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    Optimal P (runInteger P x y hxy).out :=
  (runInteger_out P x y hxy).symm ▸ FastOrdinary.run_optimal P .shortWords

theorem runInteger_steps (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (runInteger P x y hxy).steps ≤ (FastOrdinary.run P .shortWords).steps+
      15600200*((n+1)^2*wordBits n) := by
  let d := EmptySparseWords.integerCoordinates x y
  let hd := EmptySparseWords.integerCoordinates_realizes P x y hxy
  let cap := (n+1)^2*wordBits n
  have hRun := run_steps P d hd
  have hBase := OrdinaryWordCoverage.runWithIntegerControls_steps P
  have hb := wordBits_pos n
  have hCap : (n+1)^2 ≤ cap := Nat.le_mul_of_pos_right _ hb
  have hbCap : wordBits n ≤ cap := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
  have hOne : 1 ≤ cap := (Nat.succ_le_iff.mpr (Nat.pow_pos (Nat.succ_pos _))).trans hCap
  have hCoord : 64*n*n+16*n+32 ≤ 100*cap := by
    have h : 64*n*n+16*n+32 ≤ 100*(n+1)^2 := by nlinarith
    exact h.trans (Nat.mul_le_mul_left 100 hCap)
  change 64*n*n+16*n+32+(run P d hd).steps+4 ≤ _
  omega

theorem runInteger_paper (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    ((runInteger P x y hxy).steps : ℝ) ≤ (22107600*FastOrdinary.selectionFactor+15603700)*
      ShortStarts.paperRate (n+1) (wordBits n) := by
  let b := wordBits n
  have hN := runInteger_steps P x y hxy
  have hRun : ((runInteger P x y hxy).steps : ℝ) ≤ (FastOrdinary.run P .shortWords).steps+
      15600200*(((n : ℝ)+1)^2*b) := by exact_mod_cast hN
  have hBase := FastOrdinary.run_short_steps P
  have hnR : (1 : ℝ) ≤ (n : ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast wordBits_pos n
  have hnPow := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (2 : ℝ) ≤ 7/3)
  have hbPow := Real.rpow_le_rpow_of_exponent_le hbR (by norm_num : (1 : ℝ) ≤ 5/3)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,Real.rpow_natCast] at hnPow
  rw [Real.rpow_one] at hbPow
  have hCap : ((n : ℝ)+1)^2*b ≤ ShortStarts.paperRate (n+1) b := by
    simpa [ShortStarts.paperRate] using mul_le_mul hnPow hbPow (by positivity : 0 ≤ (b : ℝ))
      (Real.rpow_nonneg (by positivity) _)
  linarith only [hRun,hBase,hCap]

theorem realizes_unique {P : Input n} {d e : Coordinates n} (hd : d.Realizes P) (he : e.Realizes P) : d = e := by
  have hx : d.x = e.x := funext fun i => by
    exact_mod_cast (hd.1 i).1.trans (he.1 i).1.symm
  have hy : d.y = e.y := funext fun i => by
    exact_mod_cast (hd.1 i).2.trans (he.1 i).2.symm
  have hg : d.gap = e.gap := by exact_mod_cast hd.2.1.trans he.2.1.symm
  have hs : d.spread = e.spread := by exact_mod_cast hd.2.2.trans he.2.2.symm
  cases d
  cases e
  simp_all

theorem runInteger_operands (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hn : 0 < n) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    ∀ a b : Operand n,
      (∀ z ∈ OrdinaryWordCoverage.registers d.fraction a.formula ++
        OrdinaryWordCoverage.registers d.fraction b.formula, |z| < (2 : ℤ)^OrdinaryWordCoverage.envelope n degree) ∧
      let A := a.formula.eval d.fraction
      let B := b.formula.eval d.fraction
      |A.num*B.den| < (2 : ℤ)^OrdinaryWordCoverage.envelope n degree ∧
      |B.num*A.den| < (2 : ℤ)^OrdinaryWordCoverage.envelope n degree := by
  obtain ⟨e,he,hWords⟩ := OrdinaryWordCoverage.geometric_registers_word P x y degree hn hxy hx hy
  dsimp only [EmptySparseWords.integerCoordinatesRun]
  rw [realizes_unique (EmptySparseWords.integerCoordinates_realizes P x y hxy) he]
  exact hWords

theorem runInteger_counter (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) (degree : ℕ) :
    (runInteger P x y hxy).steps < 2^OrdinaryWordCoverage.envelope n degree := by
  let b := wordBits n
  have hPow : 2*n ≤ 2^b := StartWindows.wordBits_bound n
  have hn : n+1 ≤ 2^(b+1) := by
    have hp : 0 < 2^b := Nat.two_pow_pos _
    rw [Nat.pow_succ]
    omega
  have hb : b ≤ 2^b := Nat.le_of_lt Nat.lt_two_pow_self
  have hCap : (n+1)^2*b ≤ 2^(3*b+2) := by
    calc
      _ ≤ (2^(b+1))^2*2^b := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hb
      _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add]; congr 1 <;> omega
  have hSetup : 15600200*((n+1)^2*b) ≤ 2^(5*b+103) := by
    calc
      _ ≤ 2^24*2^(3*b+2) := Nat.mul_le_mul (by decide) hCap
      _ = 2^(24+(3*b+2)) := (Nat.pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hCost := runInteger_steps P x y hxy
  have hMain := FastOrdinary.short_operation_counter P
  change (runInteger P x y hxy).steps ≤ (FastOrdinary.run P .shortWords).steps+15600200*((n+1)^2*b) at hCost
  change (FastOrdinary.run P .shortWords).steps ≤ 2^(5*b+103) at hMain
  have hTotal : (runInteger P x y hxy).steps ≤ 2^(5*b+104) := by
    rw [show 5*b+104 = (5*b+103)+1 by omega,Nat.pow_succ]
    omega
  have hWidth : 5*b+104 < OrdinaryWordCoverage.envelope n degree := by
    change 5*b+104 < FastOrdinary.comparisonBits n degree+5*b+128
    omega
  exact hTotal.trans_lt (Nat.pow_lt_pow_right (by decide) hWidth)

end ConvexLean.OrdinaryIntegerDriver
