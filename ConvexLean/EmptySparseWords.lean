import ConvexLean.GeometricWordSize
import ConvexLean.EmptySparseSpace

/-! Word-RAM operands for the empty polygon algorithm. Terrain and ray
    expressions retain an original anchor, one or two defining vertices,
    and the vertex tested. -/
noncomputable section
namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open WordArithmetic GeometricWordSize Projection
open RaySearch

variable {n : ℕ}

private def integerGap (xs : List ℤ) : Option ℤ :=
  xs.foldl (fun acc z => if 0 < z then some (acc.elim z (min z)) else acc) none

private def integerSpread (xs : List ℤ) : ℤ := xs.foldl max 0

private def pairFold {α : Type*} (indices : List (Fin n)) (step : α → Fin n → Fin n → α)
    (init : α) : α :=
  indices.foldl (fun acc i => indices.foldl (fun s j => step s i j) acc) init

private theorem pairFold_eq {α β : Type*} (indices : List (Fin n))
    (step : α → β → α) (term : Fin n → Fin n → β) (a : α) :
    pairFold indices (fun s i j => step s (term i j)) a =
      (indices.flatMap fun i => indices.map (term i)).foldl step a := by
  simp only [pairFold,List.foldl_flatMap,List.foldl_map]

def integerCoordinates (x y : Fin n → ℤ) : Coordinates n :=
  let indices := List.finRange n
  let gap : Option ℤ := pairFold indices (fun s i j =>
    let dx := x j-x i
    if 0 < dx then some (s.elim dx (min dx)) else s) none
  let spread : ℤ := pairFold indices (fun s i j => max s (y i-y j)) 0
  ⟨x,y,gap.getD 1,spread⟩

def integerCoordinatesRun (x y : Fin n → ℤ) : Counted (Coordinates n) :=
  ⟨integerCoordinates x y,64*n*n+16*n+32⟩

theorem integerCoordinatesRun_steps (x y : Fin n → ℤ) :
    (integerCoordinatesRun x y).steps = 64*n*n+16*n+32 := rfl

private theorem foldr_commutes {α β : Type*} (f : α → β → β)
    (h : ∀ x y z, f x (f y z) = f y (f x z)) (xs : List α) (a : α) (s : β) :
    xs.foldr f (f a s) = f a (xs.foldr f s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,ih,h x a]

private theorem same_fold {α β : Type*} (f : α → β → β)
    (h : ∀ x y z, f x (f y z) = f y (f x z)) (xs : List α) (s : β) :
    xs.foldl (fun acc a => f a acc) s = xs.foldr f s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons,List.foldr_cons,ih]
    exact foldr_commutes f h xs a s

private def gapStep (z : ℤ) (a : Option ℤ) : Option ℤ :=
  if 0 < z then some (a.elim z (min z)) else a

private theorem gapStep_comm (x y : ℤ) (s : Option ℤ) :
    gapStep x (gapStep y s) = gapStep y (gapStep x s) := by
  by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> cases s <;>
    simp [gapStep,hx,hy,min_comm,min_left_comm]

private theorem cast_minPositive (xs : List ℤ) :
    ((integerGap xs).map fun z : ℤ => (z : ℝ)) = minPositive (xs.map fun z : ℤ => (z : ℝ)) := by
  unfold integerGap
  change ((xs.foldl (fun acc z => gapStep z acc) none).map fun z : ℤ => (z : ℝ)) = _
  rw [same_fold gapStep gapStep_comm]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : 0 < a
    · have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      cases hs : xs.foldr gapStep none with
      | none => simp [List.foldr_cons,minPositive,gapStep,ha,ha',hs,← ih]
      | some z => simp [List.foldr_cons,minPositive,gapStep,ha,ha',hs,← ih,Int.cast_min]
    · have ha' : ¬ (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      simpa only [List.foldr_cons,List.map_cons,minPositive,gapStep,ite_eq_right ha,ite_eq_right ha'] using ih

private theorem cast_maxNonneg (xs : List ℤ) :
    (integerSpread xs : ℝ) = maxNonneg (xs.map fun z : ℤ => (z : ℝ)) := by
  unfold integerSpread
  have hEq : xs.foldl max 0 = xs.foldl (fun s z => max z s) 0 := by
    congr 1
    funext a b
    exact max_comm a b
  rw [hEq,same_fold max max_left_comm]
  clear hEq
  induction xs with
  | nil => simp [maxNonneg]
  | cons a xs ih => simp [List.foldr_cons,maxNonneg,Int.cast_max,ih]

private theorem pair_cast (P : Input n) (coords : Fin n → ℤ) (read : Point → ℝ)
    (h : ∀ i, (coords i : ℝ) = read (P.pt i)) (rev : Bool) :
    ((List.finRange n).flatMap (fun i => (List.finRange n).map fun j =>
      if rev then coords i-coords j else coords j-coords i)).map (fun z : ℤ => (z : ℝ)) =
      pairValues P (fun a b => if rev then read a-read b else read b-read a) := by
  rw [List.map_flatMap,pairValues]
  apply List.flatMap_congr
  intro i _
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  cases rev <;> simp [Function.comp_apply,Int.cast_sub,h]

theorem integerCoordinates_realizes (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (integerCoordinates x y).Realizes P := by
  let xs := (List.finRange n).flatMap (fun i => (List.finRange n).map fun j => x j-x i)
  let ys := (List.finRange n).flatMap (fun i => (List.finRange n).map fun j => y i-y j)
  have hx : xs.map (fun z : ℤ => (z : ℝ)) = pairValues P (fun a b => b.1-a.1) :=
    pair_cast P x Prod.fst (fun i => (hxy i).1) false
  have hy : ys.map (fun z : ℤ => (z : ℝ)) = pairValues P (fun a b => a.2-b.2) :=
    pair_cast P y Prod.snd (fun i => (hxy i).2) true
  refine ⟨hxy,?_,?_⟩
  · unfold integerCoordinates
    dsimp only
    change ((pairFold (List.finRange n) (fun (acc : Option ℤ) i j => gapStep (x j-x i) acc) none).getD 1 : ℝ) = _
    rw [pairFold_eq (List.finRange n) (fun (acc : Option ℤ) z => gapStep z acc) (fun i j => x j-x i) none]
    change ((integerGap xs).getD 1 : ℝ) = horizontalGap P
    have hg := cast_minPositive xs
    rw [hx] at hg
    unfold horizontalGap
    rw [← hg]
    cases integerGap xs <;> simp
  · unfold integerCoordinates
    dsimp only
    rw [pairFold_eq (List.finRange n) max (fun i j => y i-y j) (0 : ℤ)]
    change (integerSpread ys : ℝ) = verticalSpread P
    rw [cast_maxNonneg,hy]
    rfl

theorem integerCoordinates_fits (P : Input n) (x y : Fin n → ℤ) (B : ℤ) (hB : 1 ≤ B)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B) :
    ∀ s, ((integerCoordinates x y).fraction s).Fits (2*B) := by
  obtain ⟨d,hd,hFit⟩ := integer_sources P x y B hB hxy hx hy
  have hi := integerCoordinates_realizes P x y hxy
  intro s
  have he : (integerCoordinates x y).fraction s = d.fraction s := by
    cases s with
    | x i =>
      change Fraction.ofInt ((integerCoordinates x y).x i) = Fraction.ofInt (d.x i)
      congr 1
      exact_mod_cast ((hi.1 i).1.trans (hd.1 i).1.symm)
    | y i =>
      change Fraction.ofInt ((integerCoordinates x y).y i) = Fraction.ofInt (d.y i)
      congr 1
      exact_mod_cast ((hi.1 i).2.trans (hd.1 i).2.symm)
    | gap =>
      change Fraction.ofInt (integerCoordinates x y).gap = Fraction.ofInt d.gap
      congr 1
      exact_mod_cast (hi.2.1.trans hd.2.1.symm)
    | spread =>
      change Fraction.ofInt (integerCoordinates x y).spread = Fraction.ofInt d.spread
      congr 1
      exact_mod_cast (hi.2.2.trans hd.2.2.symm)
  rw [he]
  exact hFit s

theorem integerCoordinates_stream (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    let d := integerCoordinates x y
    ((d.gap : ℝ),(d.spread : ℝ)) = ShearStream.extrema P := by
  rw [ShearStream.extrema_eq]
  exact Prod.ext (integerCoordinates_realizes P x y hxy).2.1 (integerCoordinates_realizes P x y hxy).2.2

theorem pair_difference_fits {x y B : ℤ} (hx : |x| ≤ B) (hy : |y| ≤ B) : |x-y| ≤ 2*B :=
  (abs_sub x y).trans (by omega)

private theorem gap_update_fits {B x : ℤ} {acc : Option ℤ} (hx : |x| ≤ B)
    (hAcc : ∀ z, acc = some z → |z| ≤ B) {z : ℤ} (hz : gapStep x acc = some z) : |z| ≤ B := by
  by_cases hX : 0 < x
  · cases acc with
    | none =>
      simp only [gapStep,ite_eq_left hX,Option.elim_none,Option.some.injEq] at hz
      exact hz ▸ hx
    | some u =>
      simp only [gapStep,ite_eq_left hX,Option.elim_some,Option.some.injEq] at hz
      rcases le_total x u with h | h
      · rw [min_eq_left h] at hz
        exact hz ▸ hx
      · rw [min_eq_right h] at hz
        exact hz ▸ hAcc u rfl
  · rw [gapStep,ite_eq_right hX] at hz
    exact hAcc z hz

theorem integer_gap_fold_fits {B : ℤ} (xs : List ℤ) (h : ∀ x ∈ xs, |x| ≤ B)
    {z : ℤ} (hz : integerGap xs = some z) : |z| ≤ B := by
  have inv (xs : List ℤ) (h : ∀ x ∈ xs, |x| ≤ B) (acc : Option ℤ)
      (hAcc : ∀ z, acc = some z → |z| ≤ B) (z : ℤ)
      (hz : xs.foldl (fun a x => gapStep x a) acc = some z) : |z| ≤ B := by
    induction xs generalizing acc with
    | nil => exact hAcc z hz
    | cons x xs ih =>
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (gapStep x acc)
        (fun u hu => gap_update_fits (h x List.mem_cons_self) hAcc hu) hz
  exact inv xs h none (by simp) z hz

def shearDenominator : Formula n := .mul (.literal 2) (.add (.literal 1) (.input .spread))

theorem shearDenominator_value (d : Coordinates n) (P : Input n) (hd : d.Realizes P) :
    (shearDenominator : Formula n).value d = 2*(1+verticalSpread P) := by
  simp [shearDenominator,Formula.value,Expr.eval,Coordinates.fraction,hd.2.2]

theorem shearDenominator_pos (d : Coordinates n) (P : Input n) (hd : d.Realizes P) :
    0 < (shearDenominator : Formula n).value d := by
  rw [shearDenominator_value d P hd]
  linarith [verticalSpread_nonneg P]

theorem shear_factor_stream (d : Coordinates n) (P : Input n) (hd : d.Realizes P) :
    (shearFactor : Formula n).value d = ShearStream.coefficient P := by
  rw [ShearStream.coefficient_eq]
  simp [shearFactor,Formula.value,Expr.eval,Coordinates.fraction,shearCoefficient,hd.2.1,hd.2.2]

/-- Reverse visibility negates the projected horizontal coordinate and
    retains the unreflected original indices of all defining points. -/
def terrainFormula (rev : Bool) (anchor i : Fin n) : FormulaPoint n :=
  let pt := projected anchor i
  if rev then (.sub (.literal 0) pt.1,pt.2) else pt

def terrainSlope (rev : Bool) (anchor : Fin n) (e : Endpoints n) : Formula n :=
  slopeExpr (terrainFormula rev anchor e.1) (terrainFormula rev anchor e.2)

/-- The comparison can use this chord expression directly when the
    test is written as a height rather than as an intercept. -/
def heightFormula (rev : Bool) (anchor : Fin n) (e : Endpoints n) (i : Fin n) : Formula n :=
  let p := terrainFormula rev anchor e.1
  let q := terrainFormula rev anchor i
  .add p.2 (.mul (terrainSlope rev anchor e) (.sub q.1 p.1))

inductive Operand (n : ℕ)
  | coefficient
  | denominator
  | shearedX (i : Fin n)
  | shearedY (i : Fin n)
  | x (rev : Bool) (anchor i : Fin n)
  | y (rev : Bool) (anchor i : Fin n)
  | secant (rev : Bool) (anchor : Fin n) (edge : Endpoints n)
  | belowBridge (rev : Bool) (anchor : Fin n) (edge : Endpoints n)
  | intercept (rev : Bool) (anchor : Fin n) (edge : Endpoints n) (i : Fin n)
  | height (rev : Bool) (anchor : Fin n) (edge : Endpoints n) (i : Fin n)

def Operand.formula : Operand n → Formula n
  | .coefficient => shearFactor
  | .denominator => shearDenominator
  | .shearedX i => (fixedPoint i).1
  | .shearedY i => (fixedPoint i).2
  | .x rev a i => (terrainFormula rev a i).1
  | .y rev a i => (terrainFormula rev a i).2
  | .secant rev a e => terrainSlope rev a e
  | .belowBridge rev a e => .sub (terrainSlope rev a e) (.literal 1)
  | .intercept rev a e i => rayExpr (terrainSlope rev a e) (terrainFormula rev a i)
  | .height rev a e i => heightFormula rev a e i

theorem Operand.depth_le (o : Operand n) : o.formula.depth ≤ 16 := by
  cases o with
  | x rev _ _ | y rev _ _ | secant rev _ _ | belowBridge rev _ _ | intercept rev _ _ _ | height rev _ _ _ =>
    cases rev <;> simp [Operand.formula,terrainFormula,terrainSlope,heightFormula,projected,projectExpr,
      fixedPoint,shearFactor,slopeExpr,rayExpr,Expr.depth]
  | coefficient | denominator | shearedX _ | shearedY _ =>
    simp [Operand.formula,fixedPoint,shearFactor,shearDenominator,Expr.depth]

theorem Operand.literalsFit (o : Operand n) {B : ℤ} (hB : 2 ≤ B) : o.formula.LiteralsFit B := by
  cases o with
  | x rev _ _ | y rev _ _ | secant rev _ _ | belowBridge rev _ _ | intercept rev _ _ _ | height rev _ _ _ =>
    cases rev <;> simp [Operand.formula,terrainFormula,terrainSlope,heightFormula,projected,projectExpr,
      fixedPoint,shearFactor,slopeExpr,rayExpr,Expr.LiteralsFit] <;> omega
  | coefficient | denominator | shearedX _ | shearedY _ =>
    simp [Operand.formula,fixedPoint,shearFactor,shearDenominator,Expr.LiteralsFit] <;> omega

theorem Operand.eval_fits (o : Operand n) (d : Coordinates n) {B : ℤ} (hB : 2 ≤ B)
    (hInput : ∀ s, (d.fraction s).Fits B) :
    (o.formula.eval d.fraction).Fits (heightBound B 16) :=
  (Expr.eval_fits (by omega) _ hInput _ (o.literalsFit hB)).mono
    (heightBound_mono (by omega) o.depth_le)

def compareRun (d : Coordinates n) (l r : Operand n) : Counted Bool :=
  let a := l.formula.run d.fraction
  let b := r.formula.run d.fraction
  ⟨decide (a.out.num*b.out.den < b.out.num*a.out.den),a.steps+b.steps+8⟩

theorem compareRun_spec (d : Coordinates n) (l r : Operand n) :
    (compareRun d l r).out = true ↔ l.formula.value d < r.formula.value d := by
  simp only [compareRun,Expr.run_out,Formula.value,decide_eq_true_eq,Fraction.lt_iff_cross]

private theorem Operand.ops (o : Operand n) : o.formula.operations ≤ 589816 :=
  (Expr.operations_le o.formula).trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 9
    (Nat.pow_le_pow_right (by decide) o.depth_le)) 8)

theorem compareRun_steps (d : Coordinates n) (l r : Operand n) :
    (compareRun d l r).steps ≤ 1179640 := by
  simp only [compareRun,Expr.run_steps]
  have := l.ops
  have := r.ops
  omega

def compareLERun (d : Coordinates n) (l r : Operand n) : Counted Bool :=
  let c := compareRun d r l
  ⟨!c.out,c.steps+1⟩

theorem compareLERun_spec (d : Coordinates n) (l r : Operand n) :
    (compareLERun d l r).out = true ↔ l.formula.value d ≤ r.formula.value d := by
  have h := compareRun_spec d r l
  unfold compareLERun
  cases hc : (compareRun d r l).out <;> simp [hc] at h ⊢ <;> exact h

theorem compareLERun_steps (d : Coordinates n) (l r : Operand n) :
    (compareLERun d l r).steps ≤ 1179641 :=
  Nat.add_le_add_right (compareRun_steps d r l) 1

theorem compareRun_products (d : Coordinates n) {B : ℤ} (hB : 2 ≤ B)
    (hInput : ∀ s, (d.fraction s).Fits B) (l r : Operand n) :
    let a := l.formula.eval d.fraction
    let b := r.formula.eval d.fraction
    |a.num*b.den| ≤ heightBound B 16 ^ 2 ∧ |b.num*a.den| ≤ heightBound B 16 ^ 2 :=
  Fraction.sideProducts_fit (l.eval_fits d hB hInput) (r.eval_fits d hB hInput)

theorem polynomial_coordinate_words (P : Input n) (x y : Fin n → ℤ)
    (degree bits : ℕ) (hn : 0 < n) (hBits : n ≤ 2^bits)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree)
    (l r : Operand n) :
    let d := integerCoordinates x y
    let budget := (bits*degree+2)*2^16
    let a := l.formula.eval d.fraction
    let b := r.formula.eval d.fraction
    a.Fits (2^budget) ∧ b.Fits (2^budget) ∧
      |a.num*b.den| ≤ 2^(2*budget) ∧ |b.num*a.den| ≤ 2^(2*budget) := by
  let B : ℤ := (n : ℤ)^degree
  let d := integerCoordinates x y
  let budget := (bits*degree+2)*2^16
  have hB : 1 ≤ B := one_le_pow₀ (by exact_mod_cast hn)
  have hCast : (n : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hBits
  have hP : B ≤ (2 : ℤ)^(bits*degree) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hCast _
  have hSource : 2*B ≤ (2 : ℤ)^(bits*degree+1) := by
    rw [pow_succ,mul_comm]
    gcongr
  have hBound : heightBound (2*B) 16 ≤ (2 : ℤ)^budget := by
    rw [heightBound_closed]
    calc
      _ ≤ 2^(2^16-1 : ℕ)*((2 : ℤ)^(bits*degree+1))^(2^16 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) hSource _) (by positivity)
      _ = 2^(2^16-1+(bits*degree+1)*2^16 : ℕ) := by rw [← pow_mul,pow_add]
      _ ≤ 2^budget := by
        apply pow_le_pow_right₀ (by norm_num)
        change (2 : ℕ)^16-1+(bits*degree+1)*2^16 ≤ (bits*degree+2)*2^16
        omega
  have hFit := integerCoordinates_fits P x y B hB hxy hx hy
  have ha := (l.eval_fits d (by omega) hFit).mono hBound
  have hb := (r.eval_fits d (by omega) hFit).mono hBound
  obtain ⟨hL,hR⟩ := Fraction.sideProducts_fit ha hb
  exact ⟨ha,hb,by simpa only [← pow_mul,Nat.mul_comm _ 2] using hL,
    by simpa only [← pow_mul,Nat.mul_comm _ 2] using hR⟩

@[simp] theorem projected_value (d : Coordinates n) (P : Input n) (hd : d.Realizes P)
    (anchor i : Fin n) :
    (projected anchor i).value d = project ((sheared P).pt anchor) ((sheared P).pt i) := by
  rw [projected,projectExpr_value,fixedPoint_value d P hd,fixedPoint_value d P hd]

theorem reverse_formula_value (d : Coordinates n) (anchor i : Fin n) :
    (terrainFormula true anchor i).value d =
      (-((terrainFormula false anchor i).value d).1, ((terrainFormula false anchor i).value d).2) := by
  simp [terrainFormula,FormulaPoint.value,Formula.value,Expr.eval]

theorem sizedTerrain_point (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (i : Fin (prepareSizedRayTerrain Q p hGP).out.size) :
    (prepareSizedRayTerrain Q p hGP).out.terrain.pt i =
      terrainPoint Q p ((prepareSizedRayTerrain Q p hGP).out.vertices i) := by
  let a := (EmptyDenseSolve.sortTerrain Q p).out
  change Fin a.toArray.size at i
  have hi : i.val < (a.map (terrainPoint Q p)).toArray.size := by
    simpa using i.isLt
  change (a.map (terrainPoint Q p)).toArray.getD i.val (0,0) = terrainPoint Q p a.toArray[i.val]
  rw [← Array.getElem_eq_getD (h := hi),List.getElem_toArray,List.getElem_map,List.getElem_toArray]

section Terrain

variable {V : Type*} [LinearOrder V]

def TerrainRealizes (T : Terrain V) (d : Coordinates n) (rev : Bool)
    (p : Fin n) (id : V → Fin n) : Prop :=
  ∀ i, T.pt i = (terrainFormula rev p (id i)).value d

theorem setup_realizes (P : Input n) (p : Fin n) (d : Coordinates n) (hd : d.Realizes P)
    (memo : {Q : Input n // Q = sheared P}) (hGP : GeneralPosition memo.val) :
    let s := (prepareSizedRayTerrain memo.val p hGP).out
    TerrainRealizes s.terrain d false p (fun i => (s.vertices i).val) := by
  rcases memo with ⟨Q,hQ⟩
  subst Q
  intro s i
  rw [sizedTerrain_point]
  change terrainPoint (sheared P) p (s.vertices i) = (projected p (s.vertices i).val).value d
  rw [projected_value d P hd]
  rfl

theorem reverse_realizes {T : Terrain V} {d : Coordinates n} {p : Fin n} {id : V → Fin n}
    (h : TerrainRealizes T d false p id) :
    TerrainRealizes T.reverse d true p (fun i => id (OrderDual.ofDual i)) := by
  intro i
  change (-(T.pt (OrderDual.ofDual i)).1,(T.pt (OrderDual.ofDual i)).2) = _
  rw [h,reverse_formula_value]

variable {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

theorem secant_value (h : TerrainRealizes T d rev p id) (i j : V) :
    ((Operand.secant rev p (id i,id j)).formula).value d = slope (T.pt i) (T.pt j) := by
  change (slopeExpr (terrainFormula rev p (id i)) (terrainFormula rev p (id j))).value d = _
  rw [slopeExpr_value,← h i,← h j]

theorem secant_divisor_pos (h : TerrainRealizes T d rev p id) {i j : V} (hij : i < j) :
    0 < Formula.value (Expr.sub (terrainFormula rev p (id j)).1 (terrainFormula rev p (id i)).1) d := by
  have he : Formula.value (Expr.sub (terrainFormula rev p (id j)).1 (terrainFormula rev p (id i)).1) d =
      ((terrainFormula rev p (id j)).value d).1-((terrainFormula rev p (id i)).value d).1 := by
    simp [Formula.value,FormulaPoint.value,Expr.eval]
  rw [he,← h j,← h i]
  exact sub_pos.mpr (T.x_strict hij)

theorem intercept_value (h : TerrainRealizes T d rev p id) (i j k : V) :
    ((Operand.intercept rev p (id i,id j) (id k)).formula).value d =
      RaySearch.intercept (slope (T.pt i) (T.pt j)) (T.pt k) := by
  change (rayExpr ((Operand.secant rev p (id i,id j)).formula) (terrainFormula rev p (id k))).value d = _
  rw [rayExpr_value,secant_value h,← h k]

theorem height_value (h : TerrainRealizes T d rev p id) (i j k : V) :
    ((Operand.height rev p (id i,id j) (id k)).formula).value d = height (T.pt i) (T.pt j) (T.pt k).1 := by
  have hl := secant_value h i j
  change (terrainSlope rev p (id i,id j)).value d = _ at hl
  change (heightFormula rev p (id i,id j) (id k)).value d = _
  have hExpand : (heightFormula rev p (id i,id j) (id k)).value d =
      ((terrainFormula rev p (id i)).value d).2 +
      (terrainSlope rev p (id i,id j)).value d *
        (((terrainFormula rev p (id k)).value d).1-((terrainFormula rev p (id i)).value d).1) := by
    simp [heightFormula,Formula.value,FormulaPoint.value,Expr.eval]
  rw [hExpand,← h i,← h k,hl]
  rfl

theorem compare_slopes (h : TerrainRealizes T d rev p id) (i j u v : V) :
    (compareRun d (.secant rev p (id i,id j)) (.secant rev p (id u,id v))).out = true ↔
      slope (T.pt i) (T.pt j) < slope (T.pt u) (T.pt v) := by
  rw [compareRun_spec,secant_value h,secant_value h]

theorem compare_ray (h : TerrainRealizes T d rev p id) (i j k : V) :
    (compareRun d (.intercept rev p (id i,id j) (id i)) (.intercept rev p (id i,id j) (id k))).out = true ↔
      (through (T.pt i) (T.pt j)).Hits (T.pt k) := by
  rw [compareRun_spec,intercept_value h,intercept_value h]
  unfold through Ray.Hits RaySearch.intercept
  constructor <;> intro hh <;> linarith only [hh]

theorem compare_job (h : TerrainRealizes T d rev p id) (job : Job V) (k : V) :
    (compareRun d (.intercept rev p (id job.origin,id job.contact) (id job.origin))
      (.intercept rev p (id job.origin,id job.contact) (id k))).out = true ↔ (job.ray T).Hits (T.pt k) :=
  compare_ray h job.origin job.contact k

theorem compare_chord (h : TerrainRealizes T d rev p id) (i j k : V) :
    (compareRun d (.y rev p (id k)) (.height rev p (id i,id j) (id k))).out = true ↔
      (T.pt k).2 < height (T.pt i) (T.pt j) (T.pt k).1 := by
  rw [compareRun_spec,height_value h]
  change (((terrainFormula rev p (id k)).value d).2 < _) ↔ _
  rw [← h k]

theorem compare_belowBridge (h : TerrainRealizes T d rev p id) (i j : V) :
    (compareRun d (.belowBridge rev p (id i,id j)) (.secant rev p (id i,id j))).out = true := by
  rw [compareRun_spec,secant_value h]
  have hl := secant_value h i j
  change (terrainSlope rev p (id i,id j)).value d = _ at hl
  have he : ((Operand.belowBridge rev p (id i,id j)).formula).value d =
      (terrainSlope rev p (id i,id j)).value d-1 := by
    simp [Operand.formula,Formula.value,Expr.eval]
  rw [he,hl]
  linarith

end Terrain

theorem terrain_sort_compare (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p : Fin n) (u v : RightVertex (sheared P) p) :
    EmptyDenseSolve.terrainLE (sheared P) p u v =
      !(compareRun d (.x false p v.val) (.x false p u.val)).out := by
  have hc : (compareRun d (.x false p v.val) (.x false p u.val)).out = true ↔
      (terrainPoint (sheared P) p v).1 < (terrainPoint (sheared P) p u).1 := by
    rw [compareRun_spec]
    change ((projected p v.val).value d).1 < ((projected p u.val).value d).1 ↔ _
    rw [projected_value d P hd,projected_value d P hd]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [EmptyDenseSolve.terrainLE,decide_eq_true_eq]
  cases he : (compareRun d (.x false p v.val) (.x false p u.val)).out <;> simp [he] at hc ⊢ <;> exact hc

theorem projection_dx_pos (P : Input n) (d : Coordinates n) (hd : d.Realizes P)
    (p : Fin n) (q : RightVertex (sheared P) p) :
    0 < Formula.value (Expr.sub (fixedPoint q.val).1 (fixedPoint p).1) d := by
  have he : Formula.value (Expr.sub (fixedPoint q.val).1 (fixedPoint p).1) d =
      ((fixedPoint q.val).value d).1-((fixedPoint p).value d).1 := by
    simp [FormulaPoint.value,Formula.value,Expr.eval]
  rw [he,fixedPoint_value d P hd,fixedPoint_value d P hd]
  exact sub_pos.mpr q.property

section Marks

variable {V : Type*} [LinearOrder V]
variable {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

theorem built_mark_reference (hCoords : TerrainRealizes T d rev p id)
    (shape : RayLayout.Layout V) (hShape : shape.Ordered) {beta : ℝ}
    (hBeta : beta ∈ (RayPreprocess.build T shape hShape).out.marks) :
    ∃ i j : V, beta = (Operand.secant rev p (id i,id j)).formula.value d := by
  obtain ⟨i,j,he⟩ := RayPreprocess.build_marks_are_slopes T shape hShape beta hBeta
  exact ⟨i,j,he.trans (secant_value hCoords i j).symm⟩

theorem compare_actual_mark (hCoords : TerrainRealizes T d rev p id)
    (shape : RayLayout.Layout V) (hShape : shape.Ordered) {beta : ℝ}
    (hBeta : beta ∈ (RayPreprocess.build T shape hShape).out.marks) (job : Job V) :
    ∃ i j : V, (compareRun d (.secant rev p (id i,id j))
        (.secant rev p (id job.origin,id job.contact))).out = true ↔ beta < (job.ray T).slope := by
  obtain ⟨i,j,he⟩ := built_mark_reference hCoords shape hShape hBeta
  refine ⟨i,j,?_⟩
  rw [compareRun_spec,he,secant_value hCoords i j,secant_value hCoords job.origin job.contact]
  rfl

theorem compare_ready_key (hCoords : TerrainRealizes T d rev p id) {shape : RayLayout.Layout V}
    (r : RayPreprocess.Ready T shape) (hKeys : r.SecantKeys)
    (k : Fin r.prepared.rootMarks.size) (job : Job V) :
    ∃ i j : V, (compareRun d (.secant rev p (id job.origin,id job.contact))
        (.secant rev p (id i,id j))).out = false ↔ r.prepared.rootMarks[k.val] ≤ (job.ray T).slope := by
  obtain ⟨i,j,hKey⟩ := hKeys _ (Array.getElem_mem_toList k.isLt)
  refine ⟨i,j,?_⟩
  have hc := compare_slopes hCoords job.origin job.contact i j
  have hr : (job.ray T).slope = slope (T.pt job.origin) (T.pt job.contact) := rfl
  rw [← hKey,← hr] at hc
  constructor
  · intro h
    apply le_of_not_gt
    intro hn
    have he := hc.mpr hn
    rw [h] at he
    cases he
  · intro h
    cases hb : (compareRun d (.secant rev p (id job.origin,id job.contact))
        (.secant rev p (id i,id j))).out with
    | false => rfl
    | true => exact (not_lt_of_ge h (hc.mp hb)).elim

end Marks

section Counters

open EmptyDagSolve PathRepresentation

theorem cell_score_is_nat {P : Input n} {p : Fin n} (A : AnchorDAG P p) {u : Fin A.size}
    {c : DagDP.Indexed.LongestCell A.size}
    (hc : DagDP.Indexed.cell (A.dag.longestTable A.weight A.target) u = some c) :
    ∃ q : ℕ, c.value = q ∧ q ≤ A.size := by
  let xs := DagDP.Indexed.trace (A.dag.longestTable A.weight A.target) A.size u
  have hTrace := A.dag.trace_optimal (fuel := A.size) (Nat.sub_le _ _) hc
  change Walk A.dag.Arc u A.target xs ∧ ((u :: xs).map A.weight).sum = c.value at hTrace
  have hNodes := hTrace.1.nodup_of_rank Fin.val (fun {_ _} he => A.dag.advances he)
  have hCard : (u :: xs).length ≤ A.size := by
    have h := (u :: xs).toFinset.card_le_univ
    rwa [List.toFinset_card_of_nodup hNodes,Fintype.card_fin] at h
  refine ⟨((u :: xs).filterMap A.emit).length,?_,(List.length_filterMap_le _ _).trans hCard⟩
  exact hTrace.2.symm.trans (A.weight_sum _)

theorem source_score_is_nat {P : Input n} {p : Fin n} (A : AnchorDAG P p)
    {c : DagDP.Indexed.LongestCell A.size}
    (hc : DagDP.Indexed.cell (A.dag.longestTable A.weight A.target) A.source = some c) :
    ∃ q : ℕ, c.value = q ∧ q ≤ n := by
  let xs := DagDP.Indexed.trace (A.dag.longestTable A.weight A.target) A.size A.source
  have hTrace := A.dag.trace_optimal (fuel := A.size) (Nat.sub_le _ _) hc
  change Walk A.dag.Arc A.source A.target xs ∧ ((A.source :: xs).map A.weight).sum = c.value at hTrace
  let qs := (A.source :: xs).filterMap A.emit
  have hC := (A.language qs).mp ⟨xs,hTrace.1,rfl⟩
  have hDistinct : (p :: indices qs).Nodup := anchored_nodup_of_angular (clique_angular hC.2)
  have hh := (p :: indices qs).toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hDistinct,Fintype.card_fin] at hh
  have hLen : qs.length ≤ n := by simp [indices] at hh; omega
  exact ⟨qs.length,hTrace.2.symm.trans (A.weight_sum _),hLen⟩

theorem compare_cells_as_words {P : Input n} {p : Fin n} (A : AnchorDAG P p) {u v : Fin A.size}
    {c e : DagDP.Indexed.LongestCell A.size}
    (hc : DagDP.Indexed.cell (A.dag.longestTable A.weight A.target) u = some c)
    (he : DagDP.Indexed.cell (A.dag.longestTable A.weight A.target) v = some e) :
    ∃ x y : ℕ, x ≤ A.size ∧ y ≤ A.size ∧ c.value = x ∧ e.value = y ∧
      (c.value ≤ e.value ↔ x ≤ y) := by
  obtain ⟨x,hx,hX⟩ := cell_score_is_nat A hc
  obtain ⟨y,hy,hY⟩ := cell_score_is_nat A he
  refine ⟨x,y,hX,hY,hx,hy,?_⟩
  rw [hx,hy]
  norm_cast

private theorem anchor_scale {n bits : ℕ} (hn : n ≤ 2^bits) :
    (n+1)*(n.log2+2) ≤ 2^(2*bits+3) := by
  have hp : 0 < (2 : ℕ)^bits := Nat.two_pow_pos _
  have h1 : n+1 ≤ 2^(bits+1) := by rw [Nat.pow_succ]; omega
  have h2 : n.log2+2 ≤ 2^(bits+2) := by
    have hh := Nat.log2_le_self (n := n)
    rw [Nat.pow_add]
    change n.log2+2 ≤ 2^bits*4
    omega
  calc
    _ ≤ 2^(bits+1)*2^(bits+2) := Nat.mul_le_mul h1 h2
    _ = _ := by rw [← Nat.pow_add]; congr 1 <;> omega

theorem forOriginal_budget (P : Input n) (hGP : GeneralPosition P)
    (memo : {Q : Input n // Q = sheared P}) (p : Fin n) {bits : ℕ} (hBits : n ≤ 2^bits) :
    let A := EmptySparseMeasured.forOriginal P hGP memo p
    A.steps ≤ 2^(2*bits+37) ∧ A.out.size ≤ 2^(2*bits+37) ∧
      A.out.dag.arcCount ≤ 2^(2*bits+37) := by
  intro A
  obtain ⟨hS,hN,hE⟩ := EmptySparseMeasured.forOriginal_bounds P hGP memo p
  have hL : 16000000000*((n+1)*(n.log2+2)) ≤ 2^(2*bits+37) := by
    calc
      _ ≤ (2 : ℕ)^34 * 2^(2*bits+3) := Nat.mul_le_mul (by norm_num) (anchor_scale hBits)
      _ = _ := by rw [← Nat.pow_add]; congr 1 <;> omega
  exact ⟨hS.trans (by omega),hN.trans (by omega),hE.trans (by omega)⟩

theorem compact_addresses {m : ℕ} {T : Terrain (Fin m)} (hX : T.visibilityGraph.Capped)
    (fallback : Fin m) {bits : ℕ} (hBits : m ≤ 2^bits) :
    let q := (CutSchedule.TerrainSparse.prepare T hX fallback).out
    let R := q.compactPhase hX
    (∀ a ∈ R.nodes, R.raw a < 2^(2*bits+37)) ∧
      (∀ a ∈ R.nodes, R.phase a < 2^(2*bits+37)) := by
  intro q R
  have hMass := CutSchedule.TerrainSparse.graph_footprint T hX fallback
  have hRaw := q.raw_bound hX hMass
  have hScale := anchor_scale hBits
  have hM : m*(m.log2+2) ≤ 2^(2*bits+3) :=
    (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans hScale
  have hAux : m+1 ≤ 2^(2*bits+3) := (Nat.le_mul_of_pos_right _ (by omega)).trans hScale
  have hBig : (2 : ℕ)^34 * 2^(2*bits+3) = 2^(2*bits+37) := by rw [← Nat.pow_add]; congr 1 <;> omega
  have hCap : R.capacity ≤ 2^(2*bits+37) := by
    change R.capacity ≤ 2+m+3*(1122000*(m*(m.log2+2))) at hRaw
    rw [← hBig]
    norm_num only [Nat.reducePow]
    omega
  have hPad : (2 : ℕ)^(m.log2+1) ≤ 2*m := by
    rw [Nat.pow_succ,Nat.mul_comm 2 m]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by have := fallback.isLt; omega))
  have hPhase : R.phaseCapacity ≤ 2^(2*bits+37) := by
    change 2*2^(m.log2+1)+3 ≤ _
    rw [← hBig]
    norm_num only [Nat.reducePow]
    omega
  exact ⟨fun a ha => (R.raw_bound a ha).trans_le hCap,fun a ha => (R.phase_bound a ha).trans_le hPhase⟩

theorem full_solver_counters (P : Input n) (hGP : GeneralPosition P) {bits : ℕ} (hBits : n ≤ 2^bits) :
    (EmptySparseMeasured.solve P hGP).steps ≤ 2^(3*bits+45) ∧
      (EmptySparseSpace.solve P hGP).words ≤ 2^(3*bits+45) := by
  let M : ℕ := 2^(3*bits)
  have hM : 0 < M := Nat.two_pow_pos _
  have hN : n ≤ M := hBits.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hN2 : n*n ≤ M := by
    have hh := Nat.mul_le_mul hBits hBits
    rw [← Nat.pow_add] at hh
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hK := anchor_scale hBits
  have hScan : n*(16000000000*((n+1)*(n.log2+2))) ≤ 2^37*M := by
    calc
      _ ≤ (2 : ℕ)^bits * (2^34 * 2^(2*bits+3)) := Nat.mul_le_mul hBits (Nat.mul_le_mul (by norm_num) hK)
      _ = 2^37*M := by
        unfold M
        rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
        congr 1 <;> omega
  have hSpace : 1100000000000*((n+1)*(n.log2+2)) ≤ 2^45*M := by
    calc
      _ ≤ (2 : ℕ)^41 * 2^(2*bits+3) := Nat.mul_le_mul (by norm_num) hK
      _ = 2^(2*bits+44) := by rw [← Nat.pow_add]; congr 1 <;> omega
      _ ≤ 2^(45+3*bits) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [Nat.pow_add]
  have hBudget : (2 : ℕ)^(3*bits+45) = 2^45*M := by rw [Nat.add_comm,Nat.pow_add]
  rw [hBudget]
  refine ⟨(EmptySparseMeasured.solve_steps P hGP).trans ?_,(EmptySparseSpace.solve_words P hGP).trans hSpace⟩
  rw [Nat.mul_assoc 64 n n]
  norm_num only [Nat.reducePow] at hScan ⊢
  omega

end Counters

/-- The exponent bounds the cross products and the integer counters. Two
    additional bits cover the sign and the possible endpoint magnitude. -/
def wordExponent (bits degree : ℕ) : ℕ :=
  max (2*((bits*degree+2)*2^16)) (3*bits+45)

theorem word_envelope (P : Input n) (hGP : GeneralPosition P) (x y : Fin n → ℤ)
    (degree bits : ℕ) (hn : 0 < n) (hBits : n ≤ 2^bits)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hx : ∀ i, |x i| ≤ (n : ℤ)^degree) (hy : ∀ i, |y i| ≤ (n : ℤ)^degree) :
    let d := integerCoordinates x y
    let w := wordExponent bits degree
    ((EmptySparseMeasured.solve P hGP).steps ≤ 2^w ∧ (EmptySparseSpace.solve P hGP).words ≤ 2^w) ∧
      ∀ l r : Operand n,
        let a := l.formula.eval d.fraction
        let b := r.formula.eval d.fraction
        a.Fits (2^w) ∧ b.Fits (2^w) ∧ |a.num*b.den| ≤ 2^w ∧ |b.num*a.den| ≤ 2^w ∧
        (compareRun d l r).steps ≤ 1179640 := by
  intro d w
  have hC := full_solver_counters P hGP hBits
  have hNat : (2 : ℕ)^(3*bits+45) ≤ 2^w := Nat.pow_le_pow_right (by decide) (le_max_right ..)
  refine ⟨⟨hC.1.trans hNat,hC.2.trans hNat⟩,?_⟩
  intro l r
  let g := (bits*degree+2)*2^16
  obtain ⟨ha,hb,hL,hR⟩ := polynomial_coordinate_words P x y degree bits hn hBits hxy hx hy l r
  have hw : 2*g ≤ w := le_max_left ..
  have hProd : (2 : ℤ)^(2*g) ≤ 2^w := pow_le_pow_right₀ (by norm_num) hw
  have hNum : (2 : ℤ)^g ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨ha.mono hNum,hb.mono hNum,hL.trans hProd,hR.trans hProd,compareRun_steps d l r⟩

end ConvexLean.EmptySparseWords
