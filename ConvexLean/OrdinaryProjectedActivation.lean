import ConvexLean.OrdinaryProjectedGeometry

/-! Sort the positive-layer activation queue by integer comparisons between
    predecessor-edge slopes in the supplied marked frame. -/
namespace ConvexLean.OrdinaryProjectedActivation

open Cost (Counted)
open ChainReplacement (Edge Layer Entry Threshold get)
open GeometricWordSize
open ShortWordBridge (signed signedLess)
open DynamicSweep (Activation)
open WordArithmetic (Fraction)

open OrdinaryProjectedGeometry (Operands)

variable {m n : ℕ}

private def incoming (t : Layer m) (q : Fin m) : Option (Edge m) :=
  (get t q).bind fun e => e.prev.map (·, q)

private def emit (t : Layer m) : List (Fin m) → Counted (List (Edge m))
  | [] => ⟨[], 8⟩
  | q :: qs =>
    let rest := emit t qs
    let result := match incoming t q with
      | none => rest.out
      | some e => e :: rest.out
    ⟨result, rest.steps + 20⟩

private theorem emit_spec (t : Layer m) (qs : List (Fin m)) :
    (emit t qs).out = qs.filterMap (incoming t) ∧ (emit t qs).steps = 20 * qs.length + 8 := by
  induction qs with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih => cases h : incoming t q <;>
    simp only [emit, h, List.filterMap_cons, ih.1, ih.2, List.length_cons, Nat.mul_succ, true_and]

private def before (d : Coordinates n) (G : Operands m n) (a b : Edge m) : Counted Bool :=
  let check := signedLess G.upper d (G.slope b) (G.slope a)
  ⟨!check.out, check.steps + 8⟩
noncomputable section

private def decode (d : Coordinates n) (G : Operands m n)
    (e : Edge m) : Activation m :=
  let a := ((G.slope e).formula.run d.fraction).out
  let value : Fraction := if G.upper then ⟨-a.num, a.den, a.den_pos⟩ else a
  ⟨e.2, value.value⟩

private theorem decode_eq (d : Coordinates n) (G : Operands m n) (e : Edge m) :
    decode d G e = ⟨e.2, signed G.upper ((G.slope e).formula.value d)⟩ := by
  cases h : G.upper <;> simp [decode, h, signed, Formula.value, Fraction.value, neg_div, WordArithmetic.Expr.run_out]

private theorem before_ref (d : Coordinates n) (G : Operands m n)
    (a b : Edge m) : (before d G a b).out =
      decide ((decode d G a).time ≤ (decode d G b).time) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decode_eq, decode_eq]
  let cmp := signedLess G.upper d (G.slope b) (G.slope a)
  have hc : cmp.out = true ↔ signed G.upper ((G.slope b).formula.value d) <
      signed G.upper ((G.slope a).formula.value d) := ShortWordBridge.signedLess_spec _ _ _ _
  change (!cmp.out) = true ↔ _
  rw [← not_lt, ← hc]
  cases cmp.out <;> decide
def Spelled (d : Coordinates n) (G : Operands m n)
    (t : Layer m) : Prop :=
  ∀ q entry, get t q = some entry → ∃ u, entry.prev = some u ∧
    entry.last = (signed G.upper ((G.slope (u,q)).formula.value d) : Threshold)

private theorem incoming_ref (d : Coordinates n) (G : Operands m n)
    (t : Layer m) (hSpelled : Spelled d G t) (q : Fin m) :
    (incoming t q).map (decode d G) = (DynamicSweep.threshold t q).map (Activation.mk q) := by
  cases he : get t q with
  | none => simp [incoming, DynamicSweep.threshold, he, Option.bind]
  | some c =>
    obtain ⟨u, hPrev, hLast⟩ := hSpelled q c he
    simp only [incoming, DynamicSweep.threshold, he, hPrev, Option.bind, Option.map_some, decode_eq, hLast]; rfl

private theorem emit_ref (d : Coordinates n) (G : Operands m n)
    (t : Layer m) (hSpelled : Spelled d G t) (qs : List (Fin m)) :
    (emit t qs).out.map (decode d G) = qs.filterMap (fun q => (DynamicSweep.threshold t q).map (Activation.mk q)) := by
  rw [(emit_spec t qs).1]
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    have h := incoming_ref d G t hSpelled q
    cases he : incoming t q <;> cases hf : DynamicSweep.threshold t q <;> simp_all

def prepare (d : Coordinates n) (G : Operands m n)
    (t : Layer m) : Counted (List (Activation m)) :=
  let raw := emit t (List.finRange m)
  let sorted := Cost.sort (fun a b => (before d G a b).out) 1179648 raw.out
  ⟨sorted.out.map (decode d G), raw.steps + sorted.steps + 600000 * sorted.out.length + 16⟩

theorem prepare_ref (d : Coordinates n) (G : Operands m n)
    (t : Layer m) (hSpelled : Spelled d G t) :
    (prepare d G t).out = (DynamicSweep.prepare t).out ∧
      (prepare d G t).steps ≤ 100000 * (DynamicSweep.prepare t).steps := by
  let raw := emit t (List.finRange m)
  let refRaw := (List.finRange m).filterMap (fun q => (DynamicSweep.threshold t q).map (Activation.mk q))
  let sorted := Cost.sort (fun a b => (before d G a b).out) 1179648 raw.out
  let refSorted := Cost.sort (fun a b : Activation m => decide (a.time ≤ b.time)) 8 refRaw
  have h := Cost.sort_map_ref (decode d G) (fun a b => (before d G a b).out)
    (fun a b : Activation m => decide (a.time ≤ b.time)) (before_ref d G) 1179648 8 100000
    (by decide) (by decide) raw.out
  have hRaw : raw.out.map (decode d G) = refRaw := emit_ref d G t hSpelled _
  have hSort : sorted.out.map (decode d G) = refSorted.out := by simpa only [hRaw, refSorted] using h.1
  have hCost : sorted.steps ≤ 100000 * refSorted.steps := by simpa only [hRaw, refSorted] using h.2
  have hShape := DynamicSweep.prepare_shape t
  have hRef : (DynamicSweep.prepare t).out = refSorted.out := hShape.1
  have hRefFee : (DynamicSweep.prepare t).steps = 36*m + refSorted.steps + 24 := hShape.2
  have hLen : sorted.out.length ≤ m := by
    have hEq := (Cost.sort_perm (fun a b => (before d G a b).out) 1179648 raw.out).length_eq
    change sorted.out.length = raw.out.length at hEq
    rw [hEq, show raw.out = _ from (emit_spec t (List.finRange m)).1]
    simpa only [List.length_finRange] using List.length_filterMap_le (incoming t) (List.finRange m)
  have hEmit : raw.steps = 20*m+8 := by simpa only [raw, List.length_finRange] using (emit_spec t (List.finRange m)).2
  change sorted.out.map (decode d G) = (DynamicSweep.prepare t).out ∧
    raw.steps + sorted.steps + 600000 * sorted.out.length + 16 ≤ 100000 * (DynamicSweep.prepare t).steps
  rw [hRef, hRefFee, hEmit]
  exact ⟨hSort, by omega⟩

end
end ConvexLean.OrdinaryProjectedActivation
