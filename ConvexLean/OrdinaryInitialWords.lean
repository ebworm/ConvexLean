import ConvexLean.WindowSelectorRefinement
import ConvexLean.OrdinaryIntegerDriver
import ConvexLean.OrdinaryEndpointProbe
import ConvexLean.OrdinaryIntegerPrecheck
import ConvexLean.OrdinaryIntegerEstimate

/-! The short driver's initial marks use integer endpoint probes and its
    preliminary collinearity scan and size estimate use integer arithmetic. -/
namespace ConvexLean.OrdinaryInitialWords

open Cost (Counted)
open GeometricWordSize
open ShortWordBridge (PreparedRank originEdge)
open StartWindows
open OrdinaryWordCoverage (buildBits buildLoad chooseShort completeWithIntegerControls chooseTargetsWords
  startDriverWords)

noncomputable section

variable {n : ℕ}

private def gap (d : Coordinates n) {P : Input n} (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (e : ChainReplacement.Edge n) : Counted (Option ℝ) :=
  let cut := OrdinaryEndpointProbe.firstGap d tag (originEdge R e) table
  ⟨cut.out.map WordArithmetic.Fraction.value, cut.steps + 8⟩

private theorem gap_out (d : Coordinates n) {P : Input n} (hd : d.Realizes P) (R : PreparedRank P) (tag : Bool)
    (table : Array (Endpoints n)) (e : ChainReplacement.Edge n) :
    (gap d R tag table e).out = (firstGap (table.map (OrdinaryPairTable.decode d tag))
      (Directions.edgeSlope (inRun R.input tag) e)).out := by
  simp only [gap, OrdinaryEndpointProbe.firstGap_out]
  change (firstGap _ ((slopeExpr (basePoint tag (R.origin e.1)) (basePoint tag (R.origin e.2))).value d)).out = _
  rw [ShortWordBridge.baseSlope_ranked P R d hd]

private theorem initial_steps (d : Coordinates n) {P : Input n} (hd : d.Realizes P) (R : PreparedRank P)
    (tag : Bool) (width : ℕ) :
    (initialMarksWith (gap d R tag (OrdinaryPairTable.originals d R tag).out) width).steps ≤
      3600000 * ((n + 1) ^ 2 * wordBits n) := by
  let b := wordBits n
  let bound := 1179692 * (2 * b + 1) + 1048
  let table := (OrdinaryPairTable.originals d R tag).out
  have hGap (e : ChainReplacement.Edge n) : (gap d R tag table e).steps ≤ bound :=
    Nat.add_le_add_right (OrdinaryEndpointProbe.firstGap_originals_steps d hd R tag e) 8
  have h := initialMarksWith_steps (gap d R tag table) width bound hGap
  have hb : 1 ≤ b := wordBits_pos n
  have hBound : bound + 40 ≤ 3550000 * b := by dsimp only [bound]; omega
  have hTimes : (bound + 40) * min width n ≤ (3550000 * b) * n := Nat.mul_le_mul hBound (Nat.min_le_right _ _)
  have hProduct := Nat.mul_le_mul_right n (Nat.add_le_add_right hTimes 28)
  let cap := (n + 1) ^ 2 * wordBits n
  have hSquare : n * n ≤ (n + 1)^2 := by rw [pow_two]; exact Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  have hCap : (n + 1)^2 ≤ cap := Nat.le_mul_of_pos_right _ hb
  have hMain : ((3550000 * b) * n) * n ≤ 3550000 * cap := by
    calc
      _ = 3550000 * ((n * n) * b) := by ring
      _ ≤ 3550000 * cap := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSquare)
  have hN : n ≤ cap := by
    have hnSq : n ≤ (n + 1)^2 := by
      rw [pow_two]
      exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    exact hnSq.trans hCap
  have hOne : 1 ≤ cap := (Nat.succ_le_iff.mpr (Nat.pow_pos (Nat.succ_pos _))).trans hCap
  have hExpanded : (((bound + 40) * min width n) + 28) * n ≤ ((3550000 * b) * n) * n + 28 * n := by
    calc
      _ ≤ (((3550000 * b) * n) + 28) * n := hProduct
      _ = _ := Nat.add_mul ..
  change (initialMarksWith (gap d R tag table) width).steps ≤ 3600000 * cap
  omega

def selectOne (Q : Input n) (select : WindowSelector n) (initial : ℕ → Counted (List (Mark n)))
    (d last : ℕ) (hd : 0 < d) : Counted (List (Mark n)) :=
  let first := initial (scaleWidth d 0)
  let result := iteratePasses Q select d hd first.out last
  ⟨result.out, first.steps + result.steps + 12⟩

def selectBoth (Q : Input n) (select : Bool → WindowSelector n)
    (initial : Bool → ℕ → Counted (List (Mark n))) (d last : ℕ) (hd : 0 < d) : Counted (List (RunMark n)) :=
  let up := selectOne (inRun Q false) (select false) (initial false) d last hd
  let down := selectOne (inRun Q true) (select true) (initial true) d last hd
  ⟨up.out.map (RunMark.mk false) ++ down.out.map (RunMark.mk true),
    up.steps + down.steps + 16 * up.out.length + 12 * down.out.length + 16⟩

private theorem selectBoth_ref (Q : Input n) (select : Bool → WindowSelector n)
    (initial : Bool → ℕ → Counted (List (Mark n))) (sorted : Bool → Array ℝ) (d last : ℕ) (hd : 0 < d)
    (hOut : ∀ tag w, (initial tag w).out = (initialMarks (inRun Q tag) (sorted tag) w).out)
    (cap : ℕ) (hCap : ∀ tag, (initial tag (scaleWidth d 0)).steps ≤ cap) :
    (selectBoth Q select initial d last hd).out = (selectBothRuns Q select sorted d last hd).out ∧
      (selectBoth Q select initial d last hd).steps ≤ (selectBothRuns Q select sorted d last hd).steps +
        2 * cap + 4 * (selectBothRuns Q select sorted d last hd).out.length := by
  constructor
  · simp only [selectBoth, selectOne, selectBothRuns_out, selectStarts, hOut]
  · have hu := hCap false
    have hd' := hCap true
    simp only [selectBoth, selectOne, selectBothRuns_steps, selectBothRuns_length, selectStarts, hOut, Nat.mul_add]
    omega

def chooseWith (both : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n)))
    (U : ℕ) : Counted (StartTargets n) :=
  let bits := buildBits n
  if directCase .shortWords n bits.out U then ⟨.initial (List.finRange n), bits.steps + 16 * n + 48⟩
  else
    let load := buildLoad n U bits.out
    let fee := bits.steps + load.steps
    if hd : 0 < load.out then
      let rounds := stoppingScale .shortWords load.out U
      match rounds.out with
      | none => ⟨.initial (List.finRange n), fee + rounds.steps + 16 * n + 64⟩
      | some last =>
        let result := both load.out last hd
        ⟨.finite result.out, fee + rounds.steps + result.steps + 64⟩
    else ⟨.initial (List.finRange n), fee + 16 * n + 64⟩

private theorem chooseWith_ref (Q : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (both : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) (cap : ℕ) (U : ℕ)
    (hBoth : ∀ d last hd, (both d last hd).out = (selectBothRuns Q select sorted d last hd).out ∧
      (both d last hd).steps ≤ 2 * (selectBothRuns Q select sorted d last hd).steps + cap) :
    (chooseWith both U).out = (chooseTargetsWords Q .shortWords select sorted U).out ∧
      (chooseWith both U).steps ≤ 2 * (chooseTargetsWords Q .shortWords select sorted U).steps + cap := by
  unfold chooseWith chooseTargetsWords
  dsimp only
  by_cases hCase : directCase .shortWords n (buildBits n).out U
  · simp only [ite_eq_left hCase, true_and]
    omega
  · simp only [ite_eq_right hCase]
    by_cases hd : 0 < (buildLoad n U (buildBits n).out).out
    · simp only [dite_eq_left hd]
      cases hs : (stoppingScale .shortWords (buildLoad n U (buildBits n).out).out U).out with
      | none =>
        constructor
        · rfl
        · dsimp only
          omega
      | some last =>
        obtain ⟨hOut, hSteps⟩ := hBoth _ last hd
        refine ⟨congrArg StartTargets.finite hOut, ?_⟩
        dsimp only
        omega
    · simp only [dite_eq_right hd, true_and]
      omega

private def choiceWith (Q : Input n) (size : Counted ℕ) (both : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) :
    Counted (Option (List (Fin n))) :=
  let plan := chooseWith both size.out
  let result := ShortStarts.testTargets Q size.out plan.out
  ⟨result.out, size.steps + plan.steps + result.steps + 24⟩

private theorem choiceWith_ref (Q : Input n) (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (size : Counted ℕ) (hSize : size.out = (Estimate.estimate Q).out)
    (both : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) (cap : ℕ)
    (hBoth : ∀ d last hd, (both d last hd).out = (selectBothRuns Q select sorted d last hd).out ∧
      (both d last hd).steps ≤ 2 * (selectBothRuns Q select sorted d last hd).steps + cap) :
    (choiceWith Q size both).out = (chooseShort Q select sorted).out ∧
      (choiceWith Q size both).steps ≤ 2 * (chooseShort Q select sorted).steps + size.steps + cap := by
  let ref := Estimate.estimate Q
  obtain ⟨hOut, hSteps⟩ := chooseWith_ref Q select sorted both cap size.out hBoth
  constructor
  · change (ShortStarts.testTargets Q size.out (chooseWith both size.out).out).out =
      (ShortStarts.testTargets Q ref.out (chooseTargetsWords Q .shortWords select sorted ref.out).out).out
    rw [hOut, hSize]
  · let alt := chooseWith both size.out
    let base := chooseTargetsWords Q .shortWords select sorted ref.out
    have hAlt : alt.out = base.out := by
      change (chooseWith both size.out).out = (chooseTargetsWords Q .shortWords select sorted ref.out).out
      rw [hOut, hSize]
    have hCost : alt.steps ≤ 2 * base.steps + cap := by
      change (chooseWith both size.out).steps ≤ 2 * (chooseTargetsWords Q .shortWords select sorted ref.out).steps + cap
      rw [← hSize]
      exact hSteps
    change size.steps + alt.steps + (ShortStarts.testTargets Q size.out alt.out).steps + 24 ≤
      2 * (ref.steps + base.steps + 12 + (ShortStarts.testTargets Q ref.out base.out).steps + 12) + size.steps + cap
    have hs : size.out = ref.out := hSize
    rw [hAlt, hs]
    omega

def finishWith (Q : Input n) (pre : Counted (OrdinaryPrecheck.Result n))
    (estimate : Unit → Counted ℕ)
    (both : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) : Counted (List (Fin n)) :=
  match pre.out with
  | .solved vs => ⟨vs, pre.steps + 4⟩
  | .hasTriangle _ =>
    let result := choiceWith Q (estimate ()) both
    ⟨result.out.getD [], pre.steps + result.steps + 4⟩

private theorem finishWith_ref (Q : Input n) (pre : Counted (OrdinaryPrecheck.Result n))
    (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (estimate : Unit → Counted ℕ) (hEstimate : (estimate ()).out = (Estimate.estimate Q).out)
    (both : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) (cap : ℕ)
    (hPre : pre.out = (OrdinaryPrecheck.run Q).out)
    (hBoth : ∀ d last hd, (both d last hd).out = (selectBothRuns Q select sorted d last hd).out ∧
      (both d last hd).steps ≤ 2 * (selectBothRuns Q select sorted d last hd).steps + cap) :
    (finishWith Q pre estimate both).out = (completeWithIntegerControls Q select sorted).out ∧
      (finishWith Q pre estimate both).steps ≤ 2 * (completeWithIntegerControls Q select sorted).steps +
        pre.steps + (estimate ()).steps + cap := by
  obtain ⟨hOut, hStep⟩ := choiceWith_ref Q select sorted (estimate ()) hEstimate both cap hBoth
  cases he : (OrdinaryPrecheck.run Q).out <;>
    simp only [finishWith, completeWithIntegerControls, hPre, he, hOut, true_and] <;> omega

def wordTable {P : Input n} (T : OrdinaryPairTable.Prepared P) (tag : Bool) : Array (Endpoints n) :=
  if tag then T.down else T.up

private theorem wordTable_eq {P : Input n} (d : Coordinates n) (hd : d.Realizes P) (tag : Bool) :
    let T := (OrdinaryPairTable.prepare P d hd).out
    wordTable T tag = (OrdinaryPairTable.originals d T.rank tag).out := by
  cases tag <;> rfl

def prepareMarks {P : Input n} (d : Coordinates n) (T : OrdinaryPairTable.Prepared P)
    (tag : Bool) (width : ℕ) : Counted (List (Mark n)) :=
  initialMarksWith (gap d T.rank tag (wordTable T tag)) width

private theorem prepareMarks_out {P : Input n} (d : Coordinates n) (hd : d.Realizes P)
    (T : OrdinaryPairTable.Prepared P) (tag : Bool) (width : ℕ) :
    (prepareMarks d T tag width).out = (initialMarks (inRun T.rank.input tag)
      ((wordTable T tag).map (OrdinaryPairTable.decode d tag)) width).out :=
  initialMarksWith_out _ _ _ _ (gap_out d hd T.rank tag (wordTable T tag))

private def sortedTables {P : Input n} (d : Coordinates n) (T : OrdinaryPairTable.Prepared P)
    (tag : Bool) : Array ℝ := (OrdinaryIntegerDriver.handoff d tag (wordTable T tag)).out

private def selectWindow (Q : Input n) (sorted : Bool → Array ℝ) (tag : Bool) : WindowSelector n :=
  IntervalEndpoints.fastWindowSelector (inRun Q tag) (sorted tag)

private theorem selectFor_ref {P : Input n} (d : Coordinates n) (hd : d.Realizes P) (Q : Input n)
    (hQ : Q = (OrdinaryPairTable.prepare P d hd).out.rank.input) (load last : ℕ) (hLoad : 0 < load) :
    let T := (OrdinaryPairTable.prepare P d hd).out
    let sorted := sortedTables d T
    let selector := selectWindow Q sorted
    let base := selectBothRuns Q selector sorted load last hLoad
    let alt := selectBoth Q selector (prepareMarks d T) load last hLoad
    alt.out = base.out ∧ alt.steps ≤ 2 * base.steps + 7200000 * ((n + 1) ^ 2 * wordBits n) := by
  subst Q
  let T := (OrdinaryPairTable.prepare P d hd).out
  let sorted := sortedTables d T
  let selector := selectWindow T.rank.input sorted
  let α := 3600000 * ((n + 1) ^ 2 * wordBits n)
  have hm (tag : Bool) (w : ℕ) :
      (prepareMarks d T tag w).out = (initialMarks (inRun T.rank.input tag) (sorted tag) w).out := by
    simpa only [sorted, sortedTables, OrdinaryIntegerDriver.handoff_out] using prepareMarks_out d hd T tag w
  have hs (tag : Bool) : (prepareMarks d T tag (scaleWidth load 0)).steps ≤ α := by
    change (initialMarksWith (gap d T.rank tag (wordTable T tag)) (scaleWidth load 0)).steps ≤ α
    rw [wordTable_eq d hd tag]
    exact initial_steps d hd T.rank tag _
  obtain ⟨hOut, hStep⟩ := selectBoth_ref T.rank.input selector (prepareMarks d T) sorted load last hLoad hm α hs
  refine ⟨hOut, ?_⟩
  have hSize := selectBothRuns_steps T.rank.input selector sorted load last hLoad
  have hLen := selectBothRuns_length T.rank.input selector sorted load last hLoad
  dsimp only [α] at hStep
  change (selectBoth T.rank.input selector (prepareMarks d T) load last hLoad).steps ≤
    2 * (selectBothRuns T.rank.input selector sorted load last hLoad).steps + 7200000 * ((n + 1)^2 * wordBits n)
  omega

def run (P : Input n) (d : Coordinates n) (hd : d.Realizes P) : Counted (List (Fin n)) :=
  let setup := OrdinaryPairTable.prepare P d hd
  let T := setup.out
  let R := T.rank
  let Q := OrdinaryIntegerDriver.handoffInput P d hd R
  let up := OrdinaryIntegerDriver.handoff d false T.up
  let down := OrdinaryIntegerDriver.handoff d true T.down
  let sorted := sortedTables d T
  let pre := OrdinaryIntegerPrecheck.run d R
  let both := selectBoth Q.out (selectWindow Q.out sorted) (prepareMarks d T)
  let polygon := finishWith Q.out pre (fun _ => OrdinaryIntegerEstimate.run d R) both
  ⟨polygon.out.map R.origin, setup.steps + Q.steps + up.steps + down.steps + polygon.steps + 6 * polygon.out.length + 16⟩

theorem run_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    (run P d hd).out = (OrdinaryIntegerDriver.run P d hd).out ∧
    (run P d hd).steps ≤ 2 * (OrdinaryIntegerDriver.run P d hd).steps + 536 * n + 28 +
      31973500 * ((n + 1) ^ 2 * wordBits n) := by
  let T := (OrdinaryPairTable.prepare P d hd).out
  let Q := (OrdinaryIntegerDriver.handoffInput P d hd T.rank).out
  let sorted := sortedTables d T
  let select := selectWindow Q sorted
  let pre := OrdinaryIntegerPrecheck.run d T.rank
  let size := fun (_ : Unit) => OrdinaryIntegerEstimate.run d T.rank
  let alt := finishWith Q pre size (selectBoth Q select (prepareMarks d T))
  let base := completeWithIntegerControls Q select sorted
  let setup := (OrdinaryPairTable.prepare P d hd).steps + (OrdinaryIntegerDriver.handoffInput P d hd T.rank).steps +
    (OrdinaryIntegerDriver.handoff d false T.up).steps + (OrdinaryIntegerDriver.handoff d true T.down).steps
  have hQ : Q = T.rank.input := OrdinaryIntegerDriver.handoffInput_out P d hd T.rank
  have hPre : (OrdinaryIntegerPrecheck.run d T.rank).out = (OrdinaryPrecheck.run Q).out := by
    rw [hQ]
    exact OrdinaryIntegerPrecheck.run_out d hd T.rank
  have hEstimate : (size ()).out = (Estimate.estimate Q).out := by
    rw [hQ]
    exact OrdinaryIntegerEstimate.run_out P d hd T.rank
  obtain ⟨hOut, hStep⟩ := finishWith_ref Q pre select sorted size hEstimate
    (selectBoth Q select (prepareMarks d T)) (7200000 * ((n + 1)^2 * wordBits n)) hPre
    (selectFor_ref d hd Q hQ)
  have hPreStep := OrdinaryIntegerPrecheck.run_steps d T.rank
  have hSorted : (fun tag : Bool => if tag then (OrdinaryIntegerDriver.handoff d true T.down).out else
      (OrdinaryIntegerDriver.handoff d false T.up).out) = sorted := by
    funext tag
    cases tag <;> rfl
  have hBaseOut : alt.out = base.out := hOut
  have hBaseSteps : alt.steps ≤ 2 * base.steps + pre.steps + (size ()).steps + 7200000 * ((n + 1)^2 * wordBits n) := hStep
  have hSizeBound : (size ()).steps ≤ 24773500 * ((n + 1)^2 * wordBits n) :=
    OrdinaryIntegerEstimate.run_steps P d hd T.rank
  have hPreBound : pre.steps ≤ 536 * n + 28 := hPreStep
  unfold run OrdinaryIntegerDriver.run
  dsimp only
  rw [hSorted]
  change List.map T.rank.origin alt.out = List.map T.rank.origin base.out ∧
    setup + alt.steps + 6 * alt.out.length + 16 ≤
      2 * (setup + base.steps + 6 * base.out.length + 16) + 536 * n + 28 + _
  rw [hBaseOut]
  exact ⟨rfl, by omega⟩

def runInteger (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Counted (List (Fin n)) :=
  let coords := EmptySparseWords.integerCoordinatesRun x y
  let result := run P coords.out (EmptySparseWords.integerCoordinates_realizes P x y hxy)
  ⟨result.out, coords.steps + result.steps + 4⟩

theorem runInteger_out (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (runInteger P x y hxy).out = (FastOrdinary.run P .shortWords).out :=
  (run_ref P _ _).1.trans (OrdinaryIntegerDriver.runInteger_out P x y hxy)

theorem runInteger_optimal (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    Optimal P (runInteger P x y hxy).out :=
  (runInteger_out P x y hxy).symm ▸ FastOrdinary.run_optimal P .shortWords

theorem runInteger_steps (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (runInteger P x y hxy).steps ≤ 2 * (OrdinaryIntegerDriver.runInteger P x y hxy).steps + 536 * n + 28 +
      31973500 * ((n + 1) ^ 2 * wordBits n) := by
  let coords := EmptySparseWords.integerCoordinatesRun x y
  let hd := EmptySparseWords.integerCoordinates_realizes P x y hxy
  have h := (run_ref P coords.out hd).2
  change coords.steps + (run P coords.out hd).steps + 4 ≤
    2 * (coords.steps + (OrdinaryIntegerDriver.run P coords.out hd).steps + 4) + 536 * n + 28 + _
  omega

theorem runInteger_paper (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    ((runInteger P x y hxy).steps : ℝ) ≤ (44215200 * FastOrdinary.selectionFactor + 63181464) *
      ShortStarts.paperRate (n + 1) (wordBits n) := by
  let b := wordBits n
  let cap := ((n : ℝ) + 1)^2 * b
  let rate := ShortStarts.paperRate (n + 1) b
  have hSteps : ((runInteger P x y hxy).steps : ℝ) ≤
      2 * ((OrdinaryIntegerDriver.runInteger P x y hxy).steps : ℝ) + 536 * (n : ℝ) + 28 + 31973500 * cap := by
    dsimp only [cap, b]
    exact_mod_cast runInteger_steps P x y hxy
  have hBase := OrdinaryIntegerDriver.runInteger_paper P x y hxy
  have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  have hB : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast wordBits_pos n
  have hN' := Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (2 : ℝ) ≤ 7 / 3)
  have hB' := Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (1 : ℝ) ≤ 5 / 3)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast] at hN'
  rw [Real.rpow_one] at hB'
  have hCap : cap ≤ rate := by
    simpa [cap, rate, ShortStarts.paperRate] using mul_le_mul hN' hB' (by positivity : 0 ≤ (b : ℝ))
      (Real.rpow_nonneg (by positivity) _)
  have hnCap : (n : ℝ) ≤ cap := by
    have h := mul_le_mul_of_nonneg_left hB (sq_nonneg ((n : ℝ) + 1))
    change _ ≤ cap at h
    nlinarith only [h, sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hOne : (1 : ℝ) ≤ cap := by
    have h := mul_le_mul_of_nonneg_left hB (sq_nonneg ((n : ℝ) + 1))
    change _ ≤ cap at h
    nlinarith only [h, sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
  change ((OrdinaryIntegerDriver.runInteger P x y hxy).steps : ℝ) ≤
    (22107600 * FastOrdinary.selectionFactor + 15603700) * rate at hBase
  change _ ≤ (44215200 * FastOrdinary.selectionFactor + 63181464) * rate
  linarith only [hSteps, hBase, hCap, hnCap, hOne]

theorem runInteger_counter (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) (degree : ℕ) :
    (runInteger P x y hxy).steps < 2 ^ OrdinaryWordCoverage.envelope n degree := by
  let b := wordBits n
  let cap := (n + 1)^2 * b
  have hbPos : 0 < b := wordBits_pos n
  have hnSq : n ≤ (n + 1)^2 := by
    rw [pow_two]
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have hN : n ≤ cap := hnSq.trans (Nat.le_mul_of_pos_right _ hbPos)
  have hOne : 1 ≤ cap := Nat.succ_le_iff.mpr (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hbPos)
  have hInit := runInteger_steps P x y hxy
  have hBase := OrdinaryIntegerDriver.runInteger_steps P x y hxy
  have hCount : (runInteger P x y hxy).steps ≤ 2 * (FastOrdinary.run P .shortWords).steps + 63174464 * cap := by
    change (runInteger P x y hxy).steps ≤ 2 * (OrdinaryIntegerDriver.runInteger P x y hxy).steps +
      536 * n + 28 + 31973500 * cap at hInit
    change (OrdinaryIntegerDriver.runInteger P x y hxy).steps ≤ (FastOrdinary.run P .shortWords).steps +
      15600200 * cap at hBase
    omega
  have hPow : 2 * n ≤ 2^b := wordBits_bound n
  have hn : n + 1 ≤ 2^(b + 1) := by
    have hp : 0 < 2^b := Nat.two_pow_pos _
    rw [Nat.pow_succ]
    omega
  have hb : b ≤ 2^b := Nat.lt_two_pow_self.le
  have hCap : cap ≤ 2^(3 * b + 2) := by
    calc
      _ ≤ (2^(b + 1))^2 * 2^b := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hb
      _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1 <;> omega
  have hCosts : 63174464 * cap ≤ 2^(5 * b + 103) := by
    calc
      _ ≤ 2^26 * 2^(3 * b + 2) := Nat.mul_le_mul (by decide) hCap
      _ = 2^(26 + (3 * b + 2)) := (Nat.pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hMain := FastOrdinary.short_operation_counter P
  change (FastOrdinary.run P .shortWords).steps ≤ 2^(5 * b + 103) at hMain
  have hTotal : (runInteger P x y hxy).steps ≤ 2^(5 * b + 105) := by
    rw [show 5 * b + 105 = (5 * b + 103) + 2 by omega, Nat.pow_add]
    omega
  have hWidth : 5 * b + 105 < OrdinaryWordCoverage.envelope n degree := by
    change 5 * b + 105 < FastOrdinary.comparisonBits n degree + 5 * b + 128
    omega
  exact hTotal.trans_lt (Nat.pow_lt_pow_right (by decide) hWidth)

theorem runInteger_midpoint_registers (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hn : 0 < n) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (tag : Bool) (left right : Endpoints n) :
    let d := (EmptySparseWords.integerCoordinatesRun x y).out
    ∀ z ∈ OrdinaryWordCoverage.registers d.fraction (midpointExpr tag left right),
      |z| < (2 : ℤ)^OrdinaryWordCoverage.envelope n degree := by
  let d := (EmptySparseWords.integerCoordinatesRun x y).out
  let operand : Operand n := .markedX tag (some (left,right)) left.1
  have hRegisters := (OrdinaryIntegerDriver.runInteger_operands P x y degree hn hxy hx hy operand operand).1
  change ∀ z ∈ OrdinaryWordCoverage.registers d.fraction (midpointExpr tag left right),
    |z| < (2 : ℤ)^OrdinaryWordCoverage.envelope n degree
  intro z hz
  exact hRegisters z (List.mem_append.mpr (Or.inl (OrdinaryEndpointProbe.midpoint_registers d tag left right hz)))

end
end ConvexLean.OrdinaryInitialWords

namespace ConvexLean.OrdinaryInitialWords

open Cost (Counted)
open GeometricWordSize
open StartWindows
open OrdinaryWordCoverage (buildBits buildLoad)

noncomputable section

variable {n : ℕ}

private theorem fee_scale (k fee : ℕ) (hk : 1 ≤ k) : fee ≤ k * fee := by
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right fee hk

private theorem selectOne_replace (Q : Input n) (alt ref : WindowSelector n) (k : ℕ) (hk : 1 ≤ k)
    (hSelect : ∀ w t pool, (alt w t pool).out = (ref w t pool).out ∧ (alt w t pool).steps ≤ k * (ref w t pool).steps)
    (initial : ℕ → Counted (List (Mark n))) (d last : ℕ) (hd : 0 < d) :
    (selectOne Q alt initial d last hd).out = (selectOne Q ref initial d last hd).out ∧
      (selectOne Q alt initial d last hd).steps ≤ k * (selectOne Q ref initial d last hd).steps := by
  let first := initial (scaleWidth d 0)
  have h := iteratePasses_ref Q alt ref k hk hSelect d hd first.out last
  refine ⟨h.1, ?_⟩
  have hFee := h.2
  have hFirst := fee_scale k first.steps hk
  have hFixed := fee_scale k 12 hk
  change first.steps + (iteratePasses Q alt d hd first.out last).steps + 12 ≤
    k * (first.steps + (iteratePasses Q ref d hd first.out last).steps + 12)
  simp only [Nat.mul_add]
  omega

private theorem selectBoth_replace (Q : Input n) (alt ref : Bool → WindowSelector n) (k : ℕ) (hk : 1 ≤ k)
    (hSelect : ∀ tag w t pool, (alt tag w t pool).out = (ref tag w t pool).out ∧
      (alt tag w t pool).steps ≤ k * (ref tag w t pool).steps)
    (initial : Bool → ℕ → Counted (List (Mark n))) (d last : ℕ) (hd : 0 < d) :
    (selectBoth Q alt initial d last hd).out = (selectBoth Q ref initial d last hd).out ∧
      (selectBoth Q alt initial d last hd).steps ≤ k * (selectBoth Q ref initial d last hd).steps := by
  let up := selectOne (inRun Q false) (ref false) (initial false) d last hd
  let down := selectOne (inRun Q true) (ref true) (initial true) d last hd
  let newUp := selectOne (inRun Q false) (alt false) (initial false) d last hd
  let newDown := selectOne (inRun Q true) (alt true) (initial true) d last hd
  obtain ⟨hU, hUS⟩ := selectOne_replace (inRun Q false) (alt false) (ref false) k hk (hSelect false) (initial false) d last hd
  obtain ⟨hD, hDS⟩ := selectOne_replace (inRun Q true) (alt true) (ref true) k hk (hSelect true) (initial true) d last hd
  have hUFee := fee_scale k (16 * up.out.length) hk
  have hDFee := fee_scale k (12 * down.out.length) hk
  have hFixed := fee_scale k 16 hk
  change newUp.steps ≤ k * up.steps at hUS
  change newDown.steps ≤ k * down.steps at hDS
  simp only [selectBoth, hU, hD, true_and]
  change newUp.steps + newDown.steps + 16 * up.out.length + 12 * down.out.length + 16 ≤
    k * (up.steps + down.steps + 16 * up.out.length + 12 * down.out.length + 16)
  simp only [Nat.mul_add]
  omega

private theorem chooseWith_replace (alt ref : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ d last hd, (alt d last hd).out = (ref d last hd).out ∧ (alt d last hd).steps ≤ k * (ref d last hd).steps)
    (U : ℕ) : (chooseWith alt U).out = (chooseWith ref U).out ∧ (chooseWith alt U).steps ≤ k * (chooseWith ref U).steps := by
  unfold chooseWith
  dsimp only
  by_cases hCase : directCase .shortWords n (buildBits n).out U
  · simp only [ite_eq_left hCase, true_and]
    exact fee_scale k _ hk
  · simp only [ite_eq_right hCase]
    by_cases hd : 0 < (buildLoad n U (buildBits n).out).out
    · simp only [dite_eq_left hd]
      cases hs : (stoppingScale .shortWords (buildLoad n U (buildBits n).out).out U).out with
      | none => exact ⟨rfl, fee_scale k _ hk⟩
      | some last =>
        obtain ⟨hOut, hSteps⟩ := h _ last hd
        refine ⟨congrArg StartTargets.finite hOut, ?_⟩
        dsimp only
        have hBits := fee_scale k (buildBits n).steps hk
        have hLoad := fee_scale k (buildLoad n U (buildBits n).out).steps hk
        have hStop := fee_scale k (stoppingScale .shortWords (buildLoad n U (buildBits n).out).out U).steps hk
        have hFixed := fee_scale k 64 hk
        simp only [Nat.mul_add]
        omega
    · simp only [dite_eq_right hd, true_and]
      exact fee_scale k _ hk

private theorem choiceWith_replace (Q : Input n) (size : Counted ℕ)
    (alt ref : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ d last hd, (alt d last hd).out = (ref d last hd).out ∧ (alt d last hd).steps ≤ k * (ref d last hd).steps) :
    (choiceWith Q size alt).out = (choiceWith Q size ref).out ∧
      (choiceWith Q size alt).steps ≤ k * (choiceWith Q size ref).steps := by
  let refPlan := chooseWith ref size.out
  let test := ShortStarts.testTargets Q size.out refPlan.out
  obtain ⟨hOut, hSteps⟩ := chooseWith_replace alt ref k hk h size.out
  have hSize := fee_scale k size.steps hk
  have hTest := fee_scale k test.steps hk
  have hFixed := fee_scale k 24 hk
  change _ ≤ k * refPlan.steps at hSteps
  simp only [choiceWith, hOut, true_and]
  change size.steps + (chooseWith alt size.out).steps + test.steps + 24 ≤ k * (size.steps + refPlan.steps + test.steps + 24)
  simp only [Nat.mul_add]
  omega

private theorem finishWith_replace (Q : Input n) (pre : Counted (OrdinaryPrecheck.Result n)) (estimate : Unit → Counted ℕ)
    (alt ref : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ d last hd, (alt d last hd).out = (ref d last hd).out ∧ (alt d last hd).steps ≤ k * (ref d last hd).steps) :
    (finishWith Q pre estimate alt).out = (finishWith Q pre estimate ref).out ∧
      (finishWith Q pre estimate alt).steps ≤ k * (finishWith Q pre estimate ref).steps := by
  obtain ⟨hOut, hSteps⟩ := choiceWith_replace Q (estimate ()) alt ref k hk h
  have hPre := fee_scale k pre.steps hk
  have hFixed := fee_scale k 4 hk
  cases he : pre.out <;> simp only [finishWith, he, hOut, true_and, Nat.mul_add] <;> omega

/-- Run the ordinary integer driver with a supplied selector for each window. -/
def runWithWindows (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (window : ShortWordBridge.PreparedRank P → Bool → Array (Endpoints n) → WindowSelector n) : Counted (List (Fin n)) :=
  let setup := OrdinaryPairTable.prepare P d hd
  let T := setup.out
  let R := T.rank
  let Q := OrdinaryIntegerDriver.handoffInput P d hd R
  let pre := OrdinaryIntegerPrecheck.run d R
  let both := selectBoth Q.out (fun tag => window R tag (wordTable T tag)) (prepareMarks d T)
  let polygon := finishWith Q.out pre (fun _ => OrdinaryIntegerEstimate.run d R) both
  ⟨polygon.out.map R.origin, setup.steps + Q.steps + polygon.steps + 6 * polygon.out.length + 16⟩

theorem runWithWindows_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (window : ShortWordBridge.PreparedRank P → Bool → Array (Endpoints n) → WindowSelector n) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ R tag table w t pool,
      let ref := IntervalEndpoints.fastWindowSelector (inRun R.input tag) (table.map (OrdinaryPairTable.decode d tag)) w t pool
      (window R tag table w t pool).out = ref.out ∧ (window R tag table w t pool).steps ≤ k * ref.steps) :
    (runWithWindows P d hd window).out = (run P d hd).out ∧ (runWithWindows P d hd window).steps ≤ k * (run P d hd).steps := by
  let T := (OrdinaryPairTable.prepare P d hd).out
  let Q := (OrdinaryIntegerDriver.handoffInput P d hd T.rank).out
  let select := selectWindow Q (sortedTables d T)
  let alt := fun tag => window T.rank tag (wordTable T tag)
  let pre := OrdinaryIntegerPrecheck.run d T.rank
  let size := fun (_ : Unit) => OrdinaryIntegerEstimate.run d T.rank
  let new := finishWith Q pre size (selectBoth Q alt (prepareMarks d T))
  let old := finishWith Q pre size (selectBoth Q select (prepareMarks d T))
  let prep := (OrdinaryPairTable.prepare P d hd).steps + (OrdinaryIntegerDriver.handoffInput P d hd T.rank).steps
  let upSteps := (OrdinaryIntegerDriver.handoff d false T.up).steps
  let downSteps := (OrdinaryIntegerDriver.handoff d true T.down).steps
  let refPrep := prep + upSteps + downSteps
  have hQ : Q = T.rank.input := OrdinaryIntegerDriver.handoffInput_out P d hd T.rank
  have hSelect (tag : Bool) (w t : ℕ) (pool : List (RoundChoice n)) :
      (alt tag w t pool).out = (select tag w t pool).out ∧ (alt tag w t pool).steps ≤ k * (select tag w t pool).steps := by
    simpa only [alt, select, selectWindow, hQ, sortedTables, OrdinaryIntegerDriver.handoff_out] using h T.rank tag (wordTable T tag) w t pool
  have hh := finishWith_replace Q pre size _ _ k hk (selectBoth_replace Q alt select k hk hSelect (prepareMarks d T))
  have hOut : new.out = old.out := hh.1
  have hCost : new.steps ≤ k * old.steps := hh.2
  have hPrep : prep ≤ k * refPrep := (by dsimp only [refPrep]; omega : prep ≤ refPrep).trans (fee_scale k refPrep hk)
  have hScore := fee_scale k (6 * old.out.length) hk
  have hFixed := fee_scale k 16 hk
  change new.out.map T.rank.origin = old.out.map T.rank.origin ∧
    prep + new.steps + 6 * new.out.length + 16 ≤ k * (refPrep + old.steps + 6 * old.out.length + 16)
  rw [hOut]
  simp only [true_and, Nat.mul_add]
  omega

end
end ConvexLean.OrdinaryInitialWords
