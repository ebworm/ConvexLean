import ConvexLean.WordArithmetic
import ConvexLean.Coordinates
import ConvexLean.Projection
import ConvexLean.RaySearch
import ConvexLean.KineticLayer

/-! The fixed coordinate formulas used in the short-word algorithms.
Finite cuts and finite last-slope thresholds carry endpoint indices. -/

noncomputable section

namespace ConvexLean.GeometricWordSize

open WordArithmetic
open Cost (Counted)

variable {n : Nat}

inductive Source (n : Nat)
  | x (i : Fin n)
  | y (i : Fin n)
  | gap
  | spread

abbrev Formula (n : Nat) := Expr (Source n)
abbrev FormulaPoint (n : Nat) := Formula n × Formula n
abbrev Endpoints (n : Nat) := Fin n × Fin n

structure Coordinates (n : Nat) where
  x : Fin n → ℤ
  y : Fin n → ℤ
  gap : ℤ
  spread : ℤ

def Coordinates.fraction (d : Coordinates n) : Source n → Fraction
  | .x i => Fraction.ofInt (d.x i)
  | .y i => Fraction.ofInt (d.y i)
  | .gap => Fraction.ofInt d.gap
  | .spread => Fraction.ofInt d.spread

def Coordinates.Realizes (d : Coordinates n) (P : Input n) : Prop :=
  (∀ i, (d.x i : ℝ) = (P.pt i).1 ∧ (d.y i : ℝ) = (P.pt i).2) ∧
    (d.gap : ℝ) = horizontalGap P ∧ (d.spread : ℝ) = verticalSpread P

def Formula.value (e : Formula n) (d : Coordinates n) : ℝ :=
  (e.eval d.fraction).value

def FormulaPoint.value (p : FormulaPoint n) (d : Coordinates n) : Point :=
  (Formula.value p.1 d, Formula.value p.2 d)

def shearFactor : Formula n :=
  .div (.input .gap) (.mul (.literal 2) (.add (.literal 1) (.input .spread)))

def fixedPoint (i : Fin n) : FormulaPoint n :=
  (.add (.input (.x i)) (.mul shearFactor (.input (.y i))), .input (.y i))

def basePoint (reflected : Bool) (i : Fin n) : FormulaPoint n :=
  let p := fixedPoint i
  if reflected then (p.1, .sub (.literal 0) p.2) else p

def slopeExpr (p q : FormulaPoint n) : Formula n :=
  .div (.sub q.2 p.2) (.sub q.1 p.1)

def midpointExpr (reflected : Bool) (low high : Endpoints n) : Formula n :=
  .div (.add (slopeExpr (basePoint reflected low.1) (basePoint reflected low.2))
    (slopeExpr (basePoint reflected high.1) (basePoint reflected high.2))) (.literal 2)

def projectExpr (p q : FormulaPoint n) : FormulaPoint n :=
  (slopeExpr p q, .div (.literal 1) (.sub q.1 p.1))

def frameExpr (theta : Formula n) (p : FormulaPoint n) : FormulaPoint n :=
  (.sub p.2 (.mul theta p.1), .sub (.literal 0) p.1)

def rayExpr (lambda : Formula n) (q : FormulaPoint n) : Formula n :=
  .sub q.2 (.mul lambda q.1)

def orientExpr (p q r : FormulaPoint n) : Formula n :=
  .sub (.mul (.sub q.1 p.1) (.sub r.2 p.2)) (.mul (.sub q.2 p.2) (.sub r.1 p.1))

def projected (anchor i : Fin n) : FormulaPoint n :=
  projectExpr (fixedPoint anchor) (fixedPoint i)

def marked (reflected : Bool) (mark : Option (Endpoints n × Endpoints n))
    (i : Fin n) : FormulaPoint n :=
  match mark with
  | none => basePoint reflected i
  | some (low, high) => frameExpr (midpointExpr reflected low high) (basePoint reflected i)

@[simp] theorem fixedPoint_value (d : Coordinates n) (P : Input n) (h : d.Realizes P) (i : Fin n) :
    (fixedPoint i).value d = (sheared P).pt i := by
  simp [FormulaPoint.value, Formula.value, fixedPoint, shearFactor, Expr.eval, Coordinates.fraction,
    sheared, shear, shearCoefficient, (h.1 i).1, (h.1 i).2, h.2.1, h.2.2]

@[simp] theorem basePoint_value (d : Coordinates n) (P : Input n) (h : d.Realizes P)
    (r : Bool) (i : Fin n) :
    (basePoint r i).value d = if r then reflect ((sheared P).pt i) else (sheared P).pt i := by
  cases r
  · exact fixedPoint_value d P h i
  · have he : (basePoint true i).value d =
        (((fixedPoint i).value d).1, -((fixedPoint i).value d).2) := by
      simp [basePoint, FormulaPoint.value, Formula.value, Expr.eval]
    simp [he, fixedPoint_value d P h, reflect]

@[simp] theorem slopeExpr_value (d : Coordinates n) (p q : FormulaPoint n) :
    (slopeExpr p q).value d = slope (p.value d) (q.value d) := by
  simp [FormulaPoint.value, Formula.value, slopeExpr, Expr.eval, slope]

theorem midpointExpr_value (d : Coordinates n) (r : Bool) (low high : Endpoints n) :
    (midpointExpr r low high).value d =
      (slope ((basePoint r low.1).value d) ((basePoint r low.2).value d) +
        slope ((basePoint r high.1).value d) ((basePoint r high.2).value d)) / 2 := by
  simp [FormulaPoint.value, Formula.value, midpointExpr, slopeExpr, Expr.eval, slope]

@[simp] theorem projectExpr_value (d : Coordinates n) (p q : FormulaPoint n) :
    (projectExpr p q).value d = Projection.project (p.value d) (q.value d) := by
  simp [FormulaPoint.value, Formula.value, projectExpr, slopeExpr, Expr.eval,
    Projection.project, Projection.dx, slope]

@[simp] theorem frameExpr_value (d : Coordinates n) (theta : Formula n) (p : FormulaPoint n) :
    (frameExpr theta p).value d = frame (theta.value d) (p.value d) := by
  simp [FormulaPoint.value, Formula.value, frameExpr, Expr.eval, frame]

@[simp] theorem rayExpr_value (d : Coordinates n) (lambda : Formula n) (q : FormulaPoint n) :
    (rayExpr lambda q).value d = RaySearch.intercept (lambda.value d) (q.value d) := by
  simp [FormulaPoint.value, Formula.value, rayExpr, Expr.eval, RaySearch.intercept]

@[simp] theorem orientExpr_value (d : Coordinates n) (p q r : FormulaPoint n) :
    (orientExpr p q r).value d = orient (p.value d) (q.value d) (r.value d) := by
  simp [FormulaPoint.value, Formula.value, orientExpr, Expr.eval, orient]

/-- The operands of the geometric comparisons use this finite family.
In particular the slope or ray in a search node keeps its defining pair
while the point being tested changes. -/
inductive Operand (n : Nat)
  | projectedX (anchor i : Fin n)
  | projectedY (anchor i : Fin n)
  | projectedSlope (anchor : Fin n) (edge : Endpoints n)
  | projectedRay (anchor : Fin n) (edge : Endpoints n) (i : Fin n)
  | markedX (reflected : Bool) (mark : Option (Endpoints n × Endpoints n)) (i : Fin n)
  | markedSlope (reflected : Bool) (mark : Option (Endpoints n × Endpoints n)) (edge : Endpoints n)
  | markedRay (reflected : Bool) (mark : Option (Endpoints n × Endpoints n))
      (edge : Endpoints n) (i : Fin n)
  | turn (a b c : Fin n)

def Operand.formula : Operand n → Formula n
  | .projectedX anchor i => (projected anchor i).1
  | .projectedY anchor i => (projected anchor i).2
  | .projectedSlope anchor e => slopeExpr (projected anchor e.1) (projected anchor e.2)
  | .projectedRay anchor e i =>
    rayExpr (slopeExpr (projected anchor e.1) (projected anchor e.2)) (projected anchor i)
  | .markedX r m i => (marked r m i).1
  | .markedSlope r m e => slopeExpr (marked r m e.1) (marked r m e.2)
  | .markedRay r m e i => rayExpr (slopeExpr (marked r m e.1) (marked r m e.2)) (marked r m i)
  | .turn a b c => orientExpr (fixedPoint a) (fixedPoint b) (fixedPoint c)

private theorem basePoint_depth (r : Bool) (i : Fin n) :
    (basePoint r i).1.depth ≤ 5 ∧ (basePoint r i).2.depth ≤ 1 := by
  cases r <;> simp [basePoint, fixedPoint, shearFactor, Expr.depth]

private theorem marked_depth (r : Bool) (m : Option (Endpoints n × Endpoints n)) (i : Fin n) :
    (marked r m i).1.depth ≤ 11 ∧ (marked r m i).2.depth ≤ 6 := by
  cases m with
  | none => have := basePoint_depth r i; exact ⟨this.1.trans (by decide), this.2.trans (by decide)⟩
  | some m =>
    rcases m with ⟨lo, hi⟩
    cases r <;> simp [marked, basePoint, fixedPoint, shearFactor, midpointExpr, frameExpr,
      slopeExpr, Expr.depth]

theorem Operand.depth_le (operand : Operand n) : operand.formula.depth ≤ 16 := by
  cases operand with
  | projectedX a i | projectedY a i | projectedSlope a i | projectedRay a i _ | turn a i _ =>
    simp [Operand.formula, projected, projectExpr, fixedPoint, shearFactor, slopeExpr, rayExpr,
      orientExpr, Expr.depth]
  | markedX r m i => exact (marked_depth r m i).1.trans (by decide)
  | markedSlope r m e =>
    have ha := marked_depth r m e.1
    have hb := marked_depth r m e.2
    dsimp [Operand.formula, slopeExpr, Expr.depth]
    omega
  | markedRay r m e i =>
    have ha := marked_depth r m e.1
    have hb := marked_depth r m e.2
    have hi := marked_depth r m i
    dsimp [Operand.formula, rayExpr, slopeExpr, Expr.depth]
    omega

theorem Operand.literalsFit {B : ℤ} (hB : 2 ≤ B) (operand : Operand n) :
    operand.formula.LiteralsFit B := by
  have step (r : Bool) (m : Option (Endpoints n × Endpoints n)) (i : Fin n) :
      (marked r m i).1.LiteralsFit B ∧ (marked r m i).2.LiteralsFit B := by
    cases r <;> cases m <;>
      simp [marked, basePoint, fixedPoint, shearFactor, midpointExpr, frameExpr, slopeExpr,
        Expr.LiteralsFit] <;> omega
  cases operand <;> simp [Operand.formula, projected, projectExpr, fixedPoint, shearFactor,
    slopeExpr, rayExpr, orientExpr, Expr.LiteralsFit, (step _ _ _).1, (step _ _ _).2] <;> omega

theorem Operand.wordBound {d : Coordinates n} {B : ℤ} (hB : 2 ≤ B)
    (hinput : ∀ s, (d.fraction s).Fits B) (operand : Operand n) :
    (operand.formula.eval d.fraction).Fits (heightBound B 16) :=
  (Expr.eval_fits (by omega) _ hinput _ (operand.literalsFit hB)).mono
    (heightBound_mono (by omega) operand.depth_le)

theorem Operand.operationsBound (operand : Operand n) : operand.formula.operations ≤ 589816 := by
  have he := Expr.operations_le operand.formula
  exact he.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 9
    (Nat.pow_le_pow_right (by decide) operand.depth_le)) 8)

def compare (d : Coordinates n) (left right : Operand n) : Bool :=
  let a := left.formula.eval d.fraction
  let b := right.formula.eval d.fraction
  decide (a.num * b.den < b.num * a.den)

def compareRun (d : Coordinates n) (left right : Operand n) : Counted Bool :=
  let a := left.formula.run d.fraction
  let b := right.formula.run d.fraction
  ⟨decide (a.out.num * b.out.den < b.out.num * a.out.den), a.steps + b.steps + 8⟩

theorem compareRun_out (d : Coordinates n) (left right : Operand n) :
    (compareRun d left right).out = compare d left right := by
  simp [compareRun, compare, Expr.run_out]

theorem compareRun_steps (d : Coordinates n) (left right : Operand n) :
    (compareRun d left right).steps ≤ 1179640 := by
  simp only [compareRun, Expr.run_steps]
  have := left.operationsBound
  have := right.operationsBound
  omega

theorem compare_spec (d : Coordinates n) (a b : Operand n) :
    compare d a b = true ↔ a.formula.value d < b.formula.value d := by
  simp only [compare, decide_eq_true_eq, Formula.value, Fraction.lt_iff_cross]

theorem compareRun_spec (d : Coordinates n) (a b : Operand n) :
    (compareRun d a b).out = true ↔ a.formula.value d < b.formula.value d := by
  rw [compareRun_out, compare_spec]

theorem compare_products_fit {d : Coordinates n} {B : ℤ} (hB : 2 ≤ B)
    (hinput : ∀ s, (d.fraction s).Fits B) (left right : Operand n) :
    let a := left.formula.eval d.fraction
    let b := right.formula.eval d.fraction
    |a.num * b.den| ≤ heightBound B 16 ^ 2 ∧ |b.num * a.den| ≤ heightBound B 16 ^ 2 :=
  Fraction.sideProducts_fit (left.wordBound hB hinput) (right.wordBound hB hinput)

private theorem stored_slope {d : Coordinates n} {P : Input n} {r : Bool}
    {m : Option (Endpoints n × Endpoints n)} (hcoords : ∀ i, P.pt i = (marked r m i).value d)
    {q u : Fin n} :
    ChainReplacement.key P (u, q) =
      ((Operand.markedSlope r m (u, q)).formula.value d : ChainReplacement.Threshold) := by
  simp only [ChainReplacement.key, Directions.edgeSlope, Operand.formula, slopeExpr_value, hcoords]

/-- Any finite entry in a positive layer can store just its predecessor
    index. Its horizontal frame and both slope endpoints are available
    without reading an earlier layer's fraction. -/
theorem layer_finite_word {d : Coordinates n} {P : Input n} {r : Bool}
    {m : Option (Endpoints n × Endpoints n)} (hcoords : ∀ i, P.pt i = (marked r m i).value d)
    (A : Finset (Fin n)) (p q : Fin n) (initial : ChainReplacement.Threshold) (level : Nat)
    {entry : ChainReplacement.Entry n}
    (he : ChainReplacement.get (ChainReplacement.layer P A p initial (level + 1)) q = some entry) :
    ∃ u, entry.prev = some u ∧ entry.last =
      ((Operand.markedSlope r m (u, q)).formula.value d : ChainReplacement.Threshold) := by
  rw [ChainReplacement.layer_succ] at he
  obtain ⟨u, _, _, _, _, _, rfl⟩ := ChainReplacement.step_chosen he
  exact ⟨u, rfl, stored_slope hcoords⟩

theorem kinetic_finite_word {d : Coordinates n} {P : Input n} {r : Bool}
    {m : Option (Endpoints n × Endpoints n)} (hcoords : ∀ i, P.pt i = (marked r m i).value d)
    (A : Finset (Fin n)) (prior : ChainReplacement.Layer n) (q : Fin n)
    {entry : ChainReplacement.Entry n}
    (he : ChainReplacement.get (KineticLayer.run P A prior) q = some entry) :
    ∃ u, entry.prev = some u ∧ entry.last =
      ((Operand.markedSlope r m (u, q)).formula.value d : ChainReplacement.Threshold) := by
  obtain ⟨u, hu⟩ := KineticLayer.run_chosen he
  obtain ⟨_, _, _, _, _, rfl⟩ := (ChainReplacement.candidate_iff P A prior q u entry).mp hu
  exact ⟨u, rfl, stored_slope hcoords⟩

private theorem minPositive_mem {xs : List ℝ} {z : ℝ}
    (hz : minPositive xs = some z) : z ∈ xs := by
  induction xs generalizing z with
  | nil => simp [minPositive] at hz
  | cons x xs ih =>
    by_cases hx : 0 < x
    · cases hm : minPositive xs with
      | none =>
        have he : x = z := by simpa [minPositive, hx, hm] using hz
        exact he ▸ List.mem_cons_self ..
      | some y =>
        have he : min x y = z := by simpa [minPositive, hx, hm] using hz
        by_cases hxy : x ≤ y
        · rw [min_eq_left hxy] at he
          exact he ▸ List.mem_cons_self ..
        · rw [min_eq_right (le_of_not_ge hxy)] at he
          exact he ▸ List.mem_cons_of_mem _ (ih hm)
    · apply List.mem_cons_of_mem
      exact ih (by simpa [minPositive, hx] using hz)

private theorem maxNonneg_zero_or_mem (xs : List ℝ) : maxNonneg xs = 0 ∨ maxNonneg xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    by_cases hx : maxNonneg xs ≤ x
    · exact Or.inr (by rw [maxNonneg, max_eq_left hx]; exact List.mem_cons_self ..)
    · rw [maxNonneg, max_eq_right (le_of_not_ge hx)]
      exact ih.imp_right (List.mem_cons_of_mem _)

private theorem pairValue_source (P : Input n) (f : Point → Point → ℝ) {v : ℝ}
    (h : v ∈ pairValues P f) : ∃ i j, f (P.pt i) (P.pt j) = v := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
  exact ⟨i, j, hj⟩

private theorem difference_fit {x y B : ℤ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x - y| ≤ 2 * B := (abs_sub ..).trans (by omega)

/-- Select the shear parameters directly from the original integer coordinates
    or their differences. None of the inputs to a formula depends on a
    previous search step. -/
theorem integer_sources (P : Input n) (x y : Fin n → ℤ) (B : ℤ) (hB : 1 ≤ B)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B) :
    ∃ d : Coordinates n, d.Realizes P ∧ ∀ s, (d.fraction s).Fits (2 * B) := by
  obtain ⟨gap, hgap, hgapBound⟩ : ∃ z : ℤ, (z : ℝ) = horizontalGap P ∧ |z| ≤ 2 * B := by
    unfold horizontalGap
    cases hm : minPositive (pairValues P fun a b => b.1 - a.1) with
    | none => exact ⟨1, by norm_num, by rw [abs_one]; omega⟩
    | some value =>
      obtain ⟨i, j, h⟩ := pairValue_source P _ (minPositive_mem hm)
      refine ⟨x j - x i, ?_, difference_fit (hx j) (hx i)⟩
      simpa [(hxy j).1, (hxy i).1] using h
  obtain ⟨spread, hspread, hspreadBound⟩ :
      ∃ z : ℤ, (z : ℝ) = verticalSpread P ∧ |z| ≤ 2 * B := by
    unfold verticalSpread
    rcases maxNonneg_zero_or_mem (pairValues P fun a b => a.2 - b.2) with hz | hm
    · exact ⟨0, by simpa using hz.symm, by rw [abs_zero]; omega⟩
    · obtain ⟨i, j, h⟩ := pairValue_source P _ hm
      refine ⟨y i - y j, ?_, difference_fit (hy i) (hy j)⟩
      simpa [(hxy i).2, (hxy j).2] using h
  refine ⟨⟨x, y, gap, spread⟩, ⟨hxy, hgap, hspread⟩, ?_⟩
  intro s
  cases s with
  | x i => exact Fraction.fits_ofInt (by omega) ((hx i).trans (by omega))
  | y i => exact Fraction.fits_ofInt (by omega) ((hy i).trans (by omega))
  | gap => exact Fraction.fits_ofInt (by omega) hgapBound
  | spread => exact Fraction.fits_ofInt (by omega) hspreadBound

private theorem heightBound_power_two {B : ℤ} {m : Nat} (hB : 1 ≤ B)
    (hm : B ≤ (2 : ℤ) ^ m) (depth : Nat) :
    heightBound B depth ≤ 2 ^ ((m + 1) * 2 ^ depth) := by
  rw [heightBound_closed]
  calc
    _ ≤ 2 ^ (2 ^ depth - 1 : Nat) * ((2 : ℤ) ^ m) ^ (2 ^ depth : Nat) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) hm _) (by positivity)
    _ = 2 ^ (2 ^ depth - 1 + m * 2 ^ depth : Nat) := by rw [← pow_mul, pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      rw [Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add_right (Nat.sub_le _ _) _).trans (Nat.le_of_eq (Nat.add_comm ..))

/-- Explicit logarithmic bounds for the magnitudes in the geometric
    comparisons when each input coordinate is bounded by n to a fixed power. -/
theorem polynomial_coordinate_words (P : Input n) (x y : Fin n → ℤ)
    (degree bits : Nat) (hn : 0 < n) (hbits : n ≤ 2 ^ bits)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ) ^ degree) (hy : ∀ i, |y i| ≤ (n : ℤ) ^ degree) :
    ∃ d : Coordinates n, d.Realizes P ∧ ∀ a b : Operand n,
      let budget := (bits * degree + 2) * 2 ^ 16
      let ra := a.formula.eval d.fraction
      let rb := b.formula.eval d.fraction
      ra.Fits (2 ^ budget) ∧ rb.Fits (2 ^ budget) ∧
        |ra.num * rb.den| ≤ 2 ^ (2 * budget) ∧ |rb.num * ra.den| ≤ 2 ^ (2 * budget) := by
  let B : ℤ := (n : ℤ) ^ degree
  have hB : 1 ≤ B := one_le_pow₀ (by exact_mod_cast hn)
  obtain ⟨d, hd, hinputs⟩ := integer_sources P x y B hB hxy hx hy
  have hcast : (n : ℤ) ≤ (2 : ℤ) ^ bits := by exact_mod_cast hbits
  have hpow : B ≤ (2 : ℤ) ^ (bits * degree) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hcast _
  have hsource : 2 * B ≤ (2 : ℤ) ^ (bits * degree + 1) := by
    rw [pow_succ, mul_comm]
    gcongr
  refine ⟨d, hd, ?_⟩
  intro a b
  have hcap := heightBound_power_two (B := 2 * B) (by omega) hsource 16
  have ha := (a.wordBound (by omega) hinputs).mono hcap
  have hb := (b.wordBound (by omega) hinputs).mono hcap
  obtain ⟨hcross1, hcross2⟩ := Fraction.sideProducts_fit ha hb
  refine ⟨ha, hb, ?_, ?_⟩
  · simpa only [← pow_mul, Nat.mul_comm _ 2] using hcross1
  · simpa only [← pow_mul, Nat.mul_comm _ 2] using hcross2

end ConvexLean.GeometricWordSize
