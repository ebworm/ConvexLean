import ConvexLean.OrdinaryCutSelection
import ConvexLean.OrdinaryWindowWords
import ConvexLean.OrdinaryWindowWidths
import ConvexLean.OrdinaryActivatedTrials

/-! Carry a finite start's endpoint pair from selection to the marked test. -/
namespace ConvexLean.OrdinaryCutSolver

open Cost (Counted)
open GeometricWordSize
open OrdinaryCutTrials (TaggedCutMark Trial)
open OrdinaryWordCoverage (buildBits buildLoad)
open ShortWordBridge (PreparedRank)
open StartWindows

noncomputable section

variable {n : ℕ}

private def oldBoth (d : Coordinates n) {P : Input n} (T : OrdinaryPairTable.Prepared P) (Q : Input n) :=
  OrdinaryInitialWords.selectBoth Q (fun tag => OrdinaryWordAgenda.window d T.rank tag (OrdinaryInitialWords.wordTable T tag))
    (OrdinaryInitialWords.prepareMarks d T)

private theorem selectOne_ref (d : Coordinates n) {P : Input n} (hCoordinates : d.Realizes P) (T : OrdinaryPairTable.Prepared P) (tag : Bool)
    (load last : ℕ) (hLoad : 0 < load) :
    let table := OrdinaryInitialWords.wordTable T tag
    let ref := OrdinaryInitialWords.selectOne (inRun T.rank.input tag) (OrdinaryWordAgenda.window d T.rank tag table)
      (OrdinaryInitialWords.prepareMarks d T tag) load last hLoad
    let result := OrdinaryCutSelection.selectOne d T.rank tag table load last hLoad
    result.out.map (OrdinaryWordAgenda.CutMark.decode d tag) = ref.out ∧ result.steps ≤ 200000 * ref.steps :=
  OrdinaryCutSelection.selectOne_ref d hCoordinates T.rank tag (OrdinaryInitialWords.wordTable T tag) load last hLoad

private theorem selectBoth_ref (d : Coordinates n) {P : Input n} (hCoordinates : d.Realizes P) (T : OrdinaryPairTable.Prepared P) (load last : ℕ) (hLoad : 0 < load) :
    let alt := OrdinaryCutSelection.selectBoth d T.rank (OrdinaryInitialWords.wordTable T) load last hLoad
    let ref := oldBoth d T T.rank.input load last hLoad
    alt.out.map (TaggedCutMark.decode d) = ref.out ∧ alt.steps ≤ 200000 * ref.steps := by
  let table := OrdinaryInitialWords.wordTable T
  let up := OrdinaryCutSelection.selectOne d T.rank false (table false) load last hLoad
  let down := OrdinaryCutSelection.selectOne d T.rank true (table true) load last hLoad
  let refUp := OrdinaryInitialWords.selectOne (inRun T.rank.input false) (OrdinaryWordAgenda.window d T.rank false (table false))
    (OrdinaryInitialWords.prepareMarks d T false) load last hLoad
  let refDown := OrdinaryInitialWords.selectOne (inRun T.rank.input true) (OrdinaryWordAgenda.window d T.rank true (table true))
    (OrdinaryInitialWords.prepareMarks d T true) load last hLoad
  obtain ⟨hu, huSteps⟩ := selectOne_ref d hCoordinates T false load last hLoad
  obtain ⟨hd, hdSteps⟩ := selectOne_ref d hCoordinates T true load last hLoad
  have hU : up.out.map (OrdinaryWordAgenda.CutMark.decode d false) = refUp.out := hu
  have hD : down.out.map (OrdinaryWordAgenda.CutMark.decode d true) = refDown.out := hd
  have hUC : up.steps ≤ 200000 * refUp.steps := huSteps
  have hDC : down.steps ≤ 200000 * refDown.steps := hdSteps
  have hUL : up.out.length = refUp.out.length := by simpa only [List.length_map] using congrArg List.length hU
  have hDL : down.out.length = refDown.out.length := by simpa only [List.length_map] using congrArg List.length hD
  change ((up.out.map (TaggedCutMark.mk false) ++ down.out.map (TaggedCutMark.mk true)).map (TaggedCutMark.decode d)) =
      refUp.out.map (RunMark.mk false) ++ refDown.out.map (RunMark.mk true) ∧
    up.steps + down.steps + 16 * up.out.length + 12 * down.out.length + 16 ≤
      200000 * (refUp.steps + refDown.steps + 16 * refUp.out.length + 12 * refDown.out.length + 16)
  have hMap (tag : Bool) (ms : List (OrdinaryWordAgenda.CutMark n)) :
      (ms.map (TaggedCutMark.mk tag)).map (TaggedCutMark.decode d) =
        (ms.map (OrdinaryWordAgenda.CutMark.decode d tag)).map (RunMark.mk tag) := by
    simp only [List.map_map]; rfl
  rw [List.map_append, hMap, hMap, hU, hD, hUL, hDL]
  exact ⟨rfl, by omega⟩

private inductive Targets (n : ℕ)
  | initial (points : List (Fin n))
  | finite (marks : List (TaggedCutMark n))

private def Targets.decode (d : Coordinates n) : Targets n → StartTargets n
  | .initial ps => .initial ps
  | .finite ms => .finite (ms.map (TaggedCutMark.decode d))

private def targets (both : ∀ d : ℕ, ℕ → 0 < d → Counted (List (TaggedCutMark n)))
    (U : ℕ) : Counted (Targets n) :=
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

private theorem targets_ref (d : Coordinates n) (alt : ∀ d : ℕ, ℕ → 0 < d → Counted (List (TaggedCutMark n)))
    (ref : ∀ d : ℕ, ℕ → 0 < d → Counted (List (RunMark n))) (U : ℕ)
    (hBoth : ∀ load last hd, (alt load last hd).out.map (TaggedCutMark.decode d) = (ref load last hd).out ∧
      (alt load last hd).steps ≤ 200000 * (ref load last hd).steps) :
    (targets alt U).out.decode d = (OrdinaryInitialWords.chooseWith ref U).out ∧
      (targets alt U).steps ≤ 200000 * (OrdinaryInitialWords.chooseWith ref U).steps := by
  unfold targets OrdinaryInitialWords.chooseWith
  dsimp only
  by_cases hCase : directCase .shortWords n (buildBits n).out U
  · simp only [ite_eq_left hCase, Targets.decode, true_and]
    omega
  · simp only [ite_eq_right hCase]
    by_cases hd : 0 < (buildLoad n U (buildBits n).out).out
    · simp only [dite_eq_left hd]
      cases hStop : (stoppingScale .shortWords (buildLoad n U (buildBits n).out).out U).out with
      | none => exact ⟨rfl, by dsimp only; omega⟩
      | some last =>
        obtain ⟨hOut, hCost⟩ := hBoth _ last hd
        refine ⟨congrArg StartTargets.finite hOut, ?_⟩
        dsimp only
        omega
    · simp only [dite_eq_right hd, Targets.decode, true_and]
      omega

private theorem targets_global (d : Coordinates n) (Q : Input n) (U : ℕ)
    (both : ∀ d : ℕ, ℕ → 0 < d → Counted (List (TaggedCutMark n)))
    (hBoth : ∀ load last hLoad, ∀ mark ∈ (both load last hLoad).out,
      mark.mark.decode d mark.tag ∈ globalMarks (inRun Q mark.tag)) :
    ((targets both U).out.decode d).Global Q := by
  unfold targets
  dsimp only
  by_cases hCase : directCase .shortWords n (buildBits n).out U
  · simp only [ite_eq_left hCase, Targets.decode, StartTargets.Global]
  · simp only [ite_eq_right hCase]
    by_cases hLoad : 0 < (buildLoad n U (buildBits n).out).out
    · simp only [dite_eq_left hLoad]
      cases hStop : (stoppingScale .shortWords (buildLoad n U (buildBits n).out).out U).out with
      | none => trivial
      | some last =>
        intro m hm
        obtain ⟨cut, hCut, rfl⟩ := List.mem_map.mp hm
        exact hBoth _ last hLoad cut hCut
    · simp only [dite_eq_right hLoad, Targets.decode, StartTargets.Global]

private def trials : Targets n → List (Trial n)
  | .initial ps => ps.map Trial.initial
  | .finite ms => ms.map Trial.finite

private theorem trials_decode (d : Coordinates n) (ts : Targets n) :
    (trials ts).map (Trial.decode d) = ShortStarts.trials (ts.decode d) := by
  cases ts <;> (simp only [trials, Targets.decode, ShortStarts.trials, List.map_map]; rfl)

private def testTargets (P : Input n) (d : Coordinates n) (R : PreparedRank P) (U : ℕ) (ts : Targets n) :
    Counted (Option (List (Fin n))) :=
  let list := trials ts
  let result := OrdinaryActivatedTrials.scan P d R U list
  ⟨result.out, result.steps + 8 * list.length + 8⟩

private theorem testTargets_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) (U : ℕ)
    (ts : Targets n) (hGlobal : (ts.decode d).Global R.input) :
    (testTargets P d R U ts).out = (ShortStarts.testTargets R.input U (ts.decode d)).out ∧
    (testTargets P d R U ts).steps ≤ 500000 * (ShortStarts.testTargets R.input U (ts.decode d)).steps := by
  have hList := trials_decode d ts
  have hLen : (trials ts).length = (ShortStarts.trials (ts.decode d)).length := by simpa only [List.length_map] using congrArg List.length hList
  have hValid (t : Trial n) (ht : t ∈ trials ts) : (t.decode d).Valid R.input := by
    apply ShortStarts.trials_valid_of_global R.input (ts.decode d) hGlobal
    rw [← hList]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  obtain ⟨hOut, hCost⟩ := OrdinaryActivatedTrials.scan_ref P d hd R U (trials ts) hValid
  rw [hList] at hOut hCost
  simp only [testTargets, ShortStarts.testTargets, hOut, hLen, true_and]
  omega

private def finish (P : Input n) (d : Coordinates n) (T : OrdinaryPairTable.Prepared P) (pre : Counted (OrdinaryPrecheck.Result n)) :
    Counted (List (Fin n)) :=
  match pre.out with
  | .solved vs => ⟨vs, pre.steps + 4⟩
  | .hasTriangle _ =>
    let size := OrdinaryIntegerEstimate.run d T.rank
    let plan := targets (OrdinaryCutSelection.selectBoth d T.rank (OrdinaryInitialWords.wordTable T)) size.out
    let found := testTargets P d T.rank size.out plan.out
    ⟨found.out.getD [], pre.steps + size.steps + plan.steps + found.steps + 28⟩

private theorem finish_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (T : OrdinaryPairTable.Prepared P)
    (hTable : ∀ tag, (OrdinaryInitialWords.wordTable T tag).map (OrdinaryPairTable.decode d tag) = (SlopeTable.run (inRun T.rank.input tag)).out)
    (pre : Counted (OrdinaryPrecheck.Result n)) :
    let ref := OrdinaryInitialWords.finishWith T.rank.input pre (fun _ => OrdinaryIntegerEstimate.run d T.rank) (oldBoth d T T.rank.input)
    (finish P d T pre).out = ref.out ∧ (finish P d T pre).steps ≤ 500000 * ref.steps := by
  let size := OrdinaryIntegerEstimate.run d T.rank
  let ts := targets (OrdinaryCutSelection.selectBoth d T.rank (OrdinaryInitialWords.wordTable T)) size.out
  let refTs := OrdinaryInitialWords.chooseWith (oldBoth d T T.rank.input) size.out
  let found := testTargets P d T.rank size.out ts.out
  let refFound := ShortStarts.testTargets T.rank.input size.out refTs.out
  have hBoth := selectBoth_ref d hd T
  obtain ⟨hPlan, hPlanCost⟩ := targets_ref d _ _ size.out hBoth
  have hPlans : ts.out.decode d = refTs.out := hPlan
  have hCosts : ts.steps ≤ 200000 * refTs.steps := hPlanCost
  have hGlobal : (ts.out.decode d).Global T.rank.input :=
    targets_global d T.rank.input size.out (OrdinaryCutSelection.selectBoth d T.rank (OrdinaryInitialWords.wordTable T))
      (fun load last hLoad mark hMark => OrdinaryCutSelection.selectBoth_global P d hd T.rank
        (OrdinaryInitialWords.wordTable T) hTable load last hLoad hMark)
  obtain ⟨hf, hc⟩ := testTargets_ref P d hd T.rank size.out ts.out hGlobal
  rw [hPlans] at hf hc
  have hFound : found.out = refFound.out := hf
  have hFoundCost : found.steps ≤ 500000 * refFound.steps := hc
  cases hPre : pre.out with
  | solved vs => simp only [finish, OrdinaryInitialWords.finishWith, hPre, true_and]; omega
  | hasTriangle _ =>
    simp only [finish, OrdinaryInitialWords.finishWith, hPre]
    change found.out.getD [] = refFound.out.getD [] ∧
      pre.steps + size.steps + ts.steps + found.steps + 28 ≤
        500000 * (pre.steps + (size.steps + refTs.steps + refFound.steps + 24) + 4)
    exact ⟨congrArg (·.getD []) hFound, by omega⟩

def run (P : Input n) (d : Coordinates n) (hd : d.Realizes P) : Counted (List (Fin n)) :=
  let setup := OrdinaryPairTable.prepare P d hd
  let R := setup.out.rank
  let Q := OrdinaryIntegerDriver.handoffInput P d hd R
  let polygon := finish P d setup.out (OrdinaryIntegerPrecheck.run d R)
  ⟨polygon.out.map R.origin, setup.steps + Q.steps + polygon.steps + 6 * polygon.out.length + 16⟩

theorem run_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) :
    let ref := OrdinaryInitialWords.runWithWindows P d hd (OrdinaryWordAgenda.window d)
    (run P d hd).out = ref.out ∧ (run P d hd).steps ≤ 500000 * ref.steps := by
  let setup := OrdinaryPairTable.prepare P d hd
  let R := setup.out.rank
  let Q := OrdinaryIntegerDriver.handoffInput P d hd R
  let pre := OrdinaryIntegerPrecheck.run d R
  let alt := finish P d setup.out pre
  let ref := OrdinaryInitialWords.finishWith Q.out pre (fun _ => OrdinaryIntegerEstimate.run d R) (oldBoth d setup.out Q.out)
  have hQ : Q.out = R.input := OrdinaryIntegerDriver.handoffInput_out P d hd R
  have hTable (tag : Bool) : (OrdinaryInitialWords.wordTable setup.out tag).map (OrdinaryPairTable.decode d tag) =
      (SlopeTable.run (inRun R.input tag)).out := by
    have hWord : OrdinaryInitialWords.wordTable setup.out tag = (OrdinaryPairTable.originals d R tag).out := by cases tag <;> rfl
    rw [hWord]
    exact OrdinaryPairTable.originals_decodes d hd R tag
  have h := finish_ref P d hd setup.out hTable pre
  have hRef : ref = OrdinaryInitialWords.finishWith R.input pre (fun _ => OrdinaryIntegerEstimate.run d R) (oldBoth d setup.out R.input) := by
    dsimp only [ref]
    rw [hQ]
  have hOut : alt.out = ref.out := by rw [hRef]; exact h.1
  have hCost : alt.steps ≤ 500000 * ref.steps := by rw [hRef]; exact h.2
  change alt.out.map R.origin = ref.out.map R.origin ∧
    setup.steps + Q.steps + alt.steps + 6 * alt.out.length + 16 ≤
      500000 * (setup.steps + Q.steps + ref.steps + 6 * ref.out.length + 16)
  rw [hOut]
  exact ⟨rfl, by omega⟩

def runInteger (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Counted (List (Fin n)) :=
  let d := EmptySparseWords.integerCoordinatesRun x y
  let result := run P d.out (EmptySparseWords.integerCoordinates_realizes P x y hxy)
  ⟨result.out, d.steps + result.steps + 4⟩

theorem runInteger_ref (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (runInteger P x y hxy).out = (OrdinaryWindowWords.runInteger P x y hxy).out ∧
      (runInteger P x y hxy).steps ≤ 500000 * (OrdinaryWindowWords.runInteger P x y hxy).steps := by
  let d := EmptySparseWords.integerCoordinatesRun x y
  let hd := EmptySparseWords.integerCoordinates_realizes P x y hxy
  have h := run_ref P d.out hd
  have hOut : (runInteger P x y hxy).out = (OrdinaryWindowWords.runInteger P x y hxy).out := h.1
  have hStep : (run P d.out hd).steps ≤ 500000 * (OrdinaryInitialWords.runWithWindows P d.out hd (OrdinaryWordAgenda.window d.out)).steps := h.2
  refine ⟨hOut, ?_⟩
  change d.steps + (run P d.out hd).steps + 4 ≤
    500000 * (d.steps + (OrdinaryInitialWords.runWithWindows P d.out hd (OrdinaryWordAgenda.window d.out)).steps + 4)
  omega

theorem runInteger_optimal (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Optimal P (runInteger P x y hxy).out :=
  (runInteger_ref P x y hxy).1.symm ▸ OrdinaryWindowWords.runInteger_optimal P x y hxy

theorem runInteger_paper (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    ((runInteger P x y hxy).steps : ℝ) ≤ (500000 * (100000 * (44215200 * FastOrdinary.selectionFactor + 63181464))) *
      ShortStarts.paperRate (n + 1) (wordBits n) := by
  have hSteps : ((runInteger P x y hxy).steps : ℝ) ≤ 500000 * ((OrdinaryWindowWords.runInteger P x y hxy).steps : ℝ) := by
    exact_mod_cast (runInteger_ref P x y hxy).2
  apply hSteps.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (OrdinaryWindowWords.runInteger_paper P x y hxy)
    (show (0 : ℝ) ≤ 500000 by norm_num)

theorem runInteger_counter (P : Input n) (x y : Fin n → ℤ) (degree : ℕ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (runInteger P x y hxy).steps < 2 ^ (19 + OrdinaryWordCoverage.envelope n degree) := by
  have h := OrdinaryWindowWidths.counter_word P x y degree hxy
  calc
    _ ≤ 500000 * (OrdinaryWindowWords.runInteger P x y hxy).steps := (runInteger_ref P x y hxy).2
    _ ≤ 2^19 * (OrdinaryWindowWords.runInteger P x y hxy).steps := Nat.mul_le_mul_right _ (by decide)
    _ < 2^19 * 2^(OrdinaryWordCoverage.envelope n degree) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := (Nat.pow_add ..).symm

end
end ConvexLean.OrdinaryCutSolver
