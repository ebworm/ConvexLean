import ConvexLean.OrdinaryWindowWords

/-! The first chain layer from a marked start has a single possible
    predecessor. Its frame order and finite threshold are evaluated with integers. -/
namespace ConvexLean.OrdinaryMarkedFirstLayer

open Cost (Counted)
open GeometricWordSize
open WordArithmetic (Fraction)
open ShortWordBridge (Cut CutSpells PreparedRank activeFrame signed)
open ChainReplacement (Layer Entry Threshold)

variable {n : ℕ}

private def signedFraction (upper : Bool) (a : Fraction) : Fraction :=
  if upper then ⟨-a.num, a.den, a.den_pos⟩ else a

private theorem signedFraction_value (upper : Bool) (a : Fraction) :
    (signedFraction upper a).value = signed upper a.value := by
  cases upper <;> simp [signedFraction, signed, Fraction.value, neg_div]

def cell (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool)
    (cut : Cut n) (p q : Fin n) : Counted (Option (Fin n × Fraction)) :=
  let xpos := compareRun d (.markedX tag cut (R.origin p)) (.markedX tag cut (R.origin q))
  if xpos.out then
    let threshold := (Operand.markedSlope tag cut (R.origin p, R.origin q)).formula.run d.fraction
    ⟨some (p, signedFraction upper threshold.out), xpos.steps + threshold.steps + 16⟩
  else ⟨none, xpos.steps + 8⟩

theorem cell_steps (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool)
    (cut : Cut n) (p q : Fin n) : (cell d R tag upper cut p q).steps ≤ 1769472 := by
  have hCmp := compareRun_steps d (.markedX tag cut (R.origin p)) (.markedX tag cut (R.origin q))
  have hSlope := (Operand.markedSlope tag cut (R.origin p, R.origin q)).operationsBound
  unfold cell
  dsimp only
  split <;> simp only [WordArithmetic.Expr.run_steps] <;> omega

noncomputable section

private def decode (entry : Fin n × Fraction) : Entry n := ⟨(entry.2.value : Threshold), some entry.1⟩

def run (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (p : Fin n) : Counted (Layer n) :=
  ⟨Vector.ofFn (fun q => (cell d R tag upper cut p q).out.map decode), 1769500 * n + 16⟩

theorem run_out (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) (tag upper : Bool)
    (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark) :
    (run d R tag upper cut mark.point).out = ChainReplacement.firstLayer (activeFrame R tag mark upper)
      Finset.univ mark.point ⊥ := by
  let Q := activeFrame R tag mark upper
  let p := mark.point
  apply Vector.ext
  intro i hi
  let q : Fin n := ⟨i, hi⟩
  have hCmp : (compareRun d (.markedX tag cut (R.origin p)) (.markedX tag cut (R.origin q))).out = true ↔
      (Q.pt p).1 < (Q.pt q).1 := by
    rw [compareRun_spec, ShortWordBridge.marked_x_reference P R d hd tag upper mark cut hCut p,
      ShortWordBridge.marked_x_reference P R d hd tag upper mark cut hCut q]
  have hOld : ChainReplacement.get (ChainReplacement.initial Finset.univ p ⊥) p =
      some ⟨⊥, none⟩ := by simp [ChainReplacement.get, ChainReplacement.initial]
  have hSlope : (signedFraction upper ((Operand.markedSlope tag cut (R.origin p, R.origin q)).formula.run d.fraction).out).value =
      Directions.edgeSlope Q (p,q) := by
    rw [signedFraction_value, WordArithmetic.Expr.run_out]
    exact (ShortWordBridge.marked_slope_reference P R d hd tag upper mark cut hCut (p,q)).symm
  change ChainReplacement.get (run d R tag upper cut p).out q =
    ChainReplacement.get (ChainReplacement.firstLayer Q Finset.univ p ⊥) q
  simp only [run, ChainReplacement.firstLayer, ChainReplacement.get, Vector.getElem_ofFn]
  by_cases h : (Q.pt p).1 < (Q.pt q).1
  · have hYes := hCmp.mpr h
    simp only [cell, ite_eq_left hYes, Option.map_some, decode, hSlope]
    symm
    apply (ChainReplacement.candidate_iff _ _ _ _ _ _).mpr
    exact ⟨⟨⊥, none⟩, hOld, Finset.mem_univ _, h, WithBot.bot_lt_coe _, rfl⟩
  · have hNo := mt hCmp.mp h
    simp only [cell, ite_eq_right hNo, Option.map_none]
    symm
    cases he : ChainReplacement.candidate Q Finset.univ (ChainReplacement.initial Finset.univ p ⊥) q p with
    | none => rfl
    | some entry =>
      obtain ⟨_, _, _, hDirection, _, _⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp he
      exact (h hDirection).elim

private def tables (Q : Input n) (p : Fin n) (first : Unit → Counted (Layer n)) :
    ℕ → Counted (Layer n × List (Layer n))
  | 0 => ⟨(ChainReplacement.initial Finset.univ p ⊥, []), 20 * n + 16⟩
  | l + 1 =>
    let before := tables Q p first l
    let next := if l = 0 then first () else DynamicSweep.run Q before.out.1
    ⟨(next.out, before.out.1 :: before.out.2), before.steps + next.steps + 12⟩

private theorem tables_ref (Q : Input n) (p : Fin n) (first : Unit → Counted (Layer n))
    (hFirst : (first ()).out = ChainReplacement.firstLayer Q Finset.univ p ⊥) (limit : ℕ) :
    let old := FastChains.tables Q Finset.univ p ⊥ limit
    (tables Q p first limit).out = old.out ∧ (tables Q p first limit).steps ≤ old.steps + (first ()).steps := by
  induction limit with
  | zero => exact ⟨rfl, Nat.le_add_right ..⟩
  | succ l ih =>
    let new := tables Q p first l
    let old := FastChains.tables Q Finset.univ p ⊥ l
    have hPrev : new.out = old.out := ih.1
    have hCost : new.steps ≤ old.steps + (first ()).steps := ih.2
    change (tables Q p first (l + 1)).out = (FastChains.tables Q Finset.univ p ⊥ (l + 1)).out ∧ _
    rw [tables, FastChains.tables]
    change ((if l = 0 then first () else DynamicSweep.run Q new.out.1).out, new.out.1 :: new.out.2) =
        ((DynamicSweep.nextLayer Q Finset.univ p ⊥ l old.out.1).out, old.out.1 :: old.out.2) ∧
      new.steps + (if l = 0 then first () else DynamicSweep.run Q new.out.1).steps + 12 ≤
        old.steps + (DynamicSweep.nextLayer Q Finset.univ p ⊥ l old.out.1).steps + 12 + (first ()).steps
    rw [hPrev]
    cases l with
    | zero =>
      simp only [ite_true, hFirst, DynamicSweep.nextLayer, true_and]
      change 20 * n + 16 + (first ()).steps + 12 ≤ 20 * n + 16 + (64*n+32) + 12 + (first ()).steps
      omega
    | succ l =>
      simp only [Nat.succ_ne_zero, ite_false, DynamicSweep.nextLayer, true_and]
      omega

private def layers (Q : Input n) (p : Fin n) (first : Unit → Counted (Layer n)) (limit : ℕ) : Counted (List (Layer n)) :=
  let t := tables Q p first limit
  ⟨t.out.1 :: t.out.2, t.steps + 4⟩

private theorem layers_ref (Q : Input n) (p : Fin n) (first : Unit → Counted (Layer n))
    (hFirst : (first ()).out = ChainReplacement.firstLayer Q Finset.univ p ⊥) (limit : ℕ) :
    (layers Q p first limit).out = (ShortLayers.layers Q p limit).out ∧
      (layers Q p first limit).steps ≤ (ShortLayers.layers Q p limit).steps + (first ()).steps := by
  have h := tables_ref Q p first hFirst limit
  have hOut : (tables Q p first limit).out = (FastChains.tables Q Finset.univ p ⊥ limit).out := h.1
  have hSteps : (tables Q p first limit).steps ≤ (FastChains.tables Q Finset.univ p ⊥ limit).steps + (first ()).steps := h.2
  simp only [layers, ShortLayers.layers, hOut, true_and]
  omega

def finish (p : Fin n) (limit : ℕ) (lower upper : Counted (List (Layer n))) :
    Counted (Option (List (Fin n))) :=
  let choice := ShortMark.best p limit lower.out upper.out (List.finRange n)
  let setup := lower.steps + upper.steps + choice.steps + 8 * n + 24
  match choice.out with
  | none => ⟨none, setup⟩
  | some c =>
    let l := ShortLayers.recover p c.endpoint limit c.lowerLength lower.out
    let u := ShortLayers.recover p c.endpoint limit c.upperLength upper.out
    match l.out, u.out with
    | some xs, some ys =>
      ⟨some (ShortMark.join p c.endpoint xs ys), setup + l.steps + u.steps + 24 * (xs.length + ys.length) + 16⟩
    | _, _ => ⟨none, setup + l.steps + u.steps + 16⟩

theorem finish_ref (p : Fin n) (limit : ℕ) (lower upper oldLower oldUpper : Counted (List (Layer n)))
    (feeL feeU : ℕ) (hLow : lower.out = oldLower.out) (hUp : upper.out = oldUpper.out)
    (hFeeL : lower.steps ≤ oldLower.steps + feeL) (hFeeU : upper.steps ≤ oldUpper.steps + feeU) :
    (finish p limit lower upper).out = (finish p limit oldLower oldUpper).out ∧
      (finish p limit lower upper).steps ≤ (finish p limit oldLower oldUpper).steps + feeL + feeU := by
  cases hc : (ShortMark.best p limit oldLower.out oldUpper.out (List.finRange n)).out with
  | none => simp only [finish, hLow, hUp, hc, true_and]; omega
  | some c =>
    cases hl : (ShortLayers.recover p c.endpoint limit c.lowerLength oldLower.out).out <;>
      cases hu : (ShortLayers.recover p c.endpoint limit c.upperLength oldUpper.out).out <;>
      simp only [finish, hLow, hUp, hc, hl, hu, true_and] <;> omega

/-- Use the integer first layer for each side of the supplied marked test. -/
def test (P : Input n) (d : Coordinates n) (R : PreparedRank P) (tag : Bool)
    (mark : PackedCounts.Mark n) (cut : Cut n) (U : ℕ) : Counted (Option (List (Fin n))) :=
  let p := mark.point
  let limit := 2 * U
  let lower := layers (activeFrame R tag mark false) p (fun _ => run d R tag false cut p) limit
  let upper := layers (activeFrame R tag mark true) p (fun _ => run d R tag true cut p) limit
  finish p limit lower upper

theorem test_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P) (tag : Bool)
    (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark) (U : ℕ) :
    let ref := ShortMark.run (StartWindows.inRun R.input tag) mark U
    (test P d R tag mark cut U).out = ref.out ∧
      (test P d R tag mark cut U).steps ≤ ref.steps + 3539000 * n + 32 := by
  let p := mark.point
  let limit := 2 * U
  let fee := 1769500 * n + 16
  let lo := activeFrame R tag mark false
  let hi := activeFrame R tag mark true
  let lower := layers lo p (fun _ => run d R tag false cut p) limit
  let upper := layers hi p (fun _ => run d R tag true cut p) limit
  let oldLower := ShortLayers.layers lo p limit
  let oldUpper := ShortLayers.layers hi p limit
  have hl : lower.out = oldLower.out ∧ lower.steps ≤ oldLower.steps + fee :=
    layers_ref lo p (fun _ => run d R tag false cut p) (run_out P d hd R tag false mark cut hCut) limit
  have hu : upper.out = oldUpper.out ∧ upper.steps ≤ oldUpper.steps + fee :=
    layers_ref hi p (fun _ => run d R tag true cut p) (run_out P d hd R tag true mark cut hCut) limit
  obtain ⟨hOut, hSteps⟩ := finish_ref p limit lower upper oldLower oldUpper fee fee hl.1 hu.1 hl.2 hu.2
  change (finish p limit lower upper).out = (finish p limit oldLower oldUpper).out ∧
      (finish p limit lower upper).steps ≤ (finish p limit oldLower oldUpper).steps + 3539000 * n + 32
  exact ⟨hOut, by dsimp only [fee] at hSteps; omega⟩

def testTrial (P : Input n) (d : Coordinates n) (R : PreparedRank P) (trial : ShortStarts.Trial n)
    (cut : Cut n) (U : ℕ) : Counted (Option (List (Fin n))) :=
  match trial with
  | .initial p => test P d R false ⟨p, none⟩ cut U
  | .finite m =>
    let result := test P d R m.tag (ShortMark.finite m.mark) cut U
    ⟨result.out.map (ShortMark.restore m.tag), result.steps + 8 * ((result.out.map List.length).getD 0) + 8⟩

theorem actualTrial_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (trial : ShortStarts.Trial n)
    (h : trial ∈ ShortStarts.trials (OrdinaryWordCoverage.actualPlan P).out.2) (U : ℕ) :
    let R := OrdinaryWordCoverage.actualRank P
    ∃ cut : Cut n, (testTrial P d R trial cut U).out = (trial.run R.input U).out ∧
      (testTrial P d R trial cut U).steps ≤ (trial.run R.input U).steps + 3539000 * n + 32 := by
  let R := OrdinaryWordCoverage.actualRank P
  obtain ⟨cut, hCut⟩ := OrdinaryWordCoverage.actualTrial_references P d hd trial h
  refine ⟨cut, ?_⟩
  cases trial with
  | initial p => exact test_ref P d hd R false ⟨p, none⟩ cut hCut U
  | finite m =>
    let new := test P d R m.tag (ShortMark.finite m.mark) cut U
    let old := ShortMark.run (StartWindows.inRun R.input m.tag) (ShortMark.finite m.mark) U
    obtain ⟨hOut, hSteps⟩ := test_ref P d hd R m.tag (ShortMark.finite m.mark) cut hCut U
    have hh : new.out = old.out := hOut
    have hs : new.steps ≤ old.steps + 3539000 * n + 32 := hSteps
    change new.out.map (ShortMark.restore m.tag) = old.out.map (ShortMark.restore m.tag) ∧
      new.steps + 8 * (new.out.map List.length).getD 0 + 8 ≤
        old.steps + 8 * (old.out.map List.length).getD 0 + 8 + 3539000 * n + 32
    rw [hh]
    exact ⟨rfl, by omega⟩

end
end ConvexLean.OrdinaryMarkedFirstLayer
