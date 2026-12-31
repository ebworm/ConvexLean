import ConvexLean.OrdinaryWindowWords

/-! Sort the positive-layer activation queue by integer comparisons between
    predecessor-edge slopes in the supplied marked frame. -/
namespace ConvexLean.OrdinaryMarkedActivation

open Cost (Counted)
open ChainReplacement (Edge Layer Entry Threshold get)
open GeometricWordSize
open ShortWordBridge (PreparedRank Cut CutSpells activeFrame signed)
open DynamicSweep (Activation)
open WordArithmetic (Fraction)

variable {n : ℕ}

private def incoming (t : Layer n) (q : Fin n) : Option (Edge n) :=
  (get t q).bind fun e => e.prev.map (·, q)

private def emit (t : Layer n) : List (Fin n) → Counted (List (Edge n))
  | [] => ⟨[], 8⟩
  | q :: qs =>
    let rest := emit t qs
    let result := match incoming t q with
      | none => rest.out
      | some e => e :: rest.out
    ⟨result, rest.steps + 20⟩

private theorem emit_spec (t : Layer n) (qs : List (Fin n)) :
    (emit t qs).out = qs.filterMap (incoming t) ∧ (emit t qs).steps = 20 * qs.length + 8 := by
  induction qs with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih => cases h : incoming t q <;>
    simp only [emit, h, List.filterMap_cons, ih.1, ih.2, List.length_cons, Nat.mul_succ, true_and]

private def operand {Q : Input n} (R : RankInput.Ranked Q) (tag : Bool) (cut : Cut n) (e : Edge n) : Operand n :=
  .markedSlope tag cut (R.origin e.1, R.origin e.2)

private def before (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (a b : Edge n) : Counted Bool :=
  let first := if upper then a else b
  let second := if upper then b else a
  let check := compareRun d (operand R tag cut first) (operand R tag cut second)
  ⟨!check.out, check.steps + 8⟩

theorem before_steps (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (a b : Edge n) : (before d R tag upper cut a b).steps ≤ 1179648 :=
  Nat.add_le_add_right (compareRun_steps d _ _) 8

noncomputable section

private def decode (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (e : Edge n) : Activation n :=
  let a := ((operand R tag cut e).formula.run d.fraction).out
  let value : Fraction := if upper then ⟨-a.num, a.den, a.den_pos⟩ else a
  ⟨e.2, value.value⟩

private theorem decode_eq (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q)
    (tag upper : Bool) (cut : Cut n) (e : Edge n) :
    decode d R tag upper cut e = ⟨e.2, signed upper ((operand R tag cut e).formula.value d)⟩ := by
  cases upper <;> simp [decode, signed, Formula.value, Fraction.value, neg_div, WordArithmetic.Expr.run_out]

private theorem before_ref (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (a b : Edge n) : (before d R tag upper cut a b).out =
      decide ((decode d R tag upper cut a).time ≤ (decode d R tag upper cut b).time) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decode_eq, decode_eq]
  cases upper
  · let r := (compareRun d (operand R tag cut b) (operand R tag cut a)).out
    have hr := compareRun_spec d (operand R tag cut b) (operand R tag cut a)
    change r = true ↔ _ at hr
    change ((!r) = true) ↔ (operand R tag cut a).formula.value d ≤ (operand R tag cut b).formula.value d
    rw [← not_lt, ← hr]
    cases r <;> decide
  · let r := (compareRun d (operand R tag cut a) (operand R tag cut b)).out
    have hr := compareRun_spec d (operand R tag cut a) (operand R tag cut b)
    change r = true ↔ _ at hr
    change ((!r) = true) ↔ -(operand R tag cut a).formula.value d ≤ -(operand R tag cut b).formula.value d
    rw [neg_le_neg_iff, ← not_lt, ← hr]
    cases r <;> decide

def Spelled (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (t : Layer n) : Prop :=
  ∀ q entry, get t q = some entry → ∃ u, entry.prev = some u ∧
    entry.last = (signed upper ((operand R tag cut (u,q)).formula.value d) : Threshold)

private theorem incoming_ref (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (t : Layer n) (hSpelled : Spelled d R tag upper cut t) (q : Fin n) :
    (incoming t q).map (decode d R tag upper cut) = (DynamicSweep.threshold t q).map (Activation.mk q) := by
  cases he : get t q with
  | none => simp [incoming, DynamicSweep.threshold, he, Option.bind]
  | some c =>
    obtain ⟨u, hPrev, hLast⟩ := hSpelled q c he
    simp only [incoming, DynamicSweep.threshold, he, hPrev, Option.bind, Option.map_some, decode_eq, hLast]; rfl

private theorem emit_ref (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (t : Layer n) (hSpelled : Spelled d R tag upper cut t) (qs : List (Fin n)) :
    (emit t qs).out.map (decode d R tag upper cut) = qs.filterMap (fun q => (DynamicSweep.threshold t q).map (Activation.mk q)) := by
  rw [(emit_spec t qs).1]
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    have h := incoming_ref d R tag upper cut t hSpelled q
    cases he : incoming t q <;> cases hf : DynamicSweep.threshold t q <;> simp_all

def prepare (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (t : Layer n) : Counted (List (Activation n)) :=
  let raw := emit t (List.finRange n)
  let sorted := Cost.sort (fun a b => (before d R tag upper cut a b).out) 1179648 raw.out
  ⟨sorted.out.map (decode d R tag upper cut), raw.steps + sorted.steps + 600000 * sorted.out.length + 16⟩

theorem prepare_ref (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag upper : Bool) (cut : Cut n)
    (t : Layer n) (hSpelled : Spelled d R tag upper cut t) :
    (prepare d R tag upper cut t).out = (DynamicSweep.prepare t).out ∧
      (prepare d R tag upper cut t).steps ≤ 100000 * (DynamicSweep.prepare t).steps := by
  let raw := emit t (List.finRange n)
  let refRaw := (List.finRange n).filterMap (fun q => (DynamicSweep.threshold t q).map (Activation.mk q))
  let sorted := Cost.sort (fun a b => (before d R tag upper cut a b).out) 1179648 raw.out
  let refSorted := Cost.sort (fun a b : Activation n => decide (a.time ≤ b.time)) 8 refRaw
  have h := Cost.sort_map_ref (decode d R tag upper cut) (fun a b => (before d R tag upper cut a b).out)
    (fun a b : Activation n => decide (a.time ≤ b.time)) (before_ref d R tag upper cut) 1179648 8 100000
    (by decide) (by decide) raw.out
  have hRaw : raw.out.map (decode d R tag upper cut) = refRaw := emit_ref d R tag upper cut t hSpelled _
  have hSort : sorted.out.map (decode d R tag upper cut) = refSorted.out := by simpa only [hRaw, refSorted] using h.1
  have hCost : sorted.steps ≤ 100000 * refSorted.steps := by simpa only [hRaw, refSorted] using h.2
  have hShape := DynamicSweep.prepare_shape t
  have hRef : (DynamicSweep.prepare t).out = refSorted.out := hShape.1
  have hRefFee : (DynamicSweep.prepare t).steps = 36*n + refSorted.steps + 24 := hShape.2
  have hLen : sorted.out.length ≤ n := by
    have hEq := (Cost.sort_perm (fun a b => (before d R tag upper cut a b).out) 1179648 raw.out).length_eq
    change sorted.out.length = raw.out.length at hEq
    rw [hEq, show raw.out = _ from (emit_spec t (List.finRange n)).1]
    simpa only [List.length_finRange] using List.length_filterMap_le (incoming t) (List.finRange n)
  have hEmit : raw.steps = 20*n+8 := by simpa only [raw, List.length_finRange] using (emit_spec t (List.finRange n)).2
  change sorted.out.map (decode d R tag upper cut) = (DynamicSweep.prepare t).out ∧
    raw.steps + sorted.steps + 600000 * sorted.out.length + 16 ≤ 100000 * (DynamicSweep.prepare t).steps
  rw [hRef, hRefFee, hEmit]
  exact ⟨hSort, by omega⟩

/-- Use the integer activation order, followed by the existing event executor. -/
def run (frame : Input n) (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q)
    (tag upper : Bool) (cut : Cut n) (t : Layer n) : Counted (Layer n) :=
  let activation := prepare d R tag upper cut t
  let finish := DynamicSweep.execute frame (2*n+1) (DynamicSweep.initial activation.out)
  ⟨finish.out.status.answers, activation.steps + finish.steps + 4*n + 16⟩

theorem run_ref (frame : Input n) (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q)
    (tag upper : Bool) (cut : Cut n) (t : Layer n) (hSpelled : Spelled d R tag upper cut t) :
    (run frame d R tag upper cut t).out = (DynamicSweep.run frame t).out ∧
      (run frame d R tag upper cut t).steps ≤ 100000 * (DynamicSweep.run frame t).steps := by
  obtain ⟨hOut, hSteps⟩ := prepare_ref d R tag upper cut t hSpelled
  simp only [run, DynamicSweep.run, hOut, true_and, Nat.mul_add]
  omega

theorem actualLayer_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag upper : Bool) (mark : PackedCounts.Mark n) (cut : Cut n) (hCut : CutSpells d tag cut mark)
    (level : ℕ) (hX : Function.Injective fun i => ((activeFrame R tag mark upper).pt i).1) :
    let Q := activeFrame R tag mark upper
    let t := (FastChains.tables Q Finset.univ mark.point ⊥ (level+1)).out.1
    (run Q d R tag upper cut t).out = (DynamicSweep.run Q t).out ∧
      (run Q d R tag upper cut t).steps ≤ 100000 * (DynamicSweep.run Q t).steps := by
  apply run_ref
  intro q e he
  exact ShortWordBridge.actual_layer_last_word P R d hd tag upper mark cut hCut q level hX he

end
end ConvexLean.OrdinaryMarkedActivation
