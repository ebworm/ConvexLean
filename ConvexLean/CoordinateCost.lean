import ConvexLean.Coordinates
import ConvexLean.Cost
import Init.Data.Vector.OfFn

/-! The real RAM reads point coordinates from indexed input memory. Two
    nested loops construct the real differences. Each reduction visits its
    list once. A single indexed vector materialization applies the shear. -/
noncomputable section
namespace ConvexLean.CoordinateCost

open Cost (Counted)

variable {n : Nat}

private def row (P : Input n) (f : Point → Point → ℝ) (a : Point) (suffix : List ℝ) :
    List (Fin n) → Counted (List ℝ)
  | [] => ⟨suffix, 4⟩
  | v :: vs =>
    let rest := row P f a suffix vs
    ⟨f a (P.pt v) :: rest.out, rest.steps + 24⟩

private theorem row_out (P : Input n) (f : Point → Point → ℝ) (a : Point)
    (suffix : List ℝ) (vs : List (Fin n)) :
    (row P f a suffix vs).out = vs.map (fun v => f a (P.pt v)) ++ suffix := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [row, ih]

private theorem row_steps (P : Input n) (f : Point → Point → ℝ) (a : Point)
    (suffix : List ℝ) (vs : List (Fin n)) :
    (row P f a suffix vs).steps ≤ 24 * vs.length + 4 := by
  induction vs with
  | nil => simp [row]
  | cons v vs ih =>
    simp only [row, List.length_cons, Nat.mul_succ]
    omega

private def pairs (P : Input n) (f : Point → Point → ℝ) (vs : List (Fin n)) :
    List (Fin n) → Counted (List ℝ)
  | [] => ⟨[], 4⟩
  | u :: us =>
    let rest := pairs P f vs us
    let emitted := row P f (P.pt u) rest.out vs
    ⟨emitted.out, emitted.steps + rest.steps + 20⟩

private theorem pairs_out (P : Input n) (f : Point → Point → ℝ) (vs us : List (Fin n)) :
    (pairs P f vs us).out = us.flatMap fun u => vs.map fun v => f (P.pt u) (P.pt v) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [pairs, row_out, ih]

private theorem pairs_length (P : Input n) (f : Point → Point → ℝ) (vs us : List (Fin n)) :
    (pairs P f vs us).out.length = us.length * vs.length := by
  induction us with
  | nil => simp [pairs]
  | cons u us ih => simp [pairs, row_out, ih, Nat.succ_mul, Nat.add_comm]

private theorem pairs_steps (P : Input n) (f : Point → Point → ℝ) (vs us : List (Fin n)) :
    (pairs P f vs us).steps ≤ (24 * vs.length + 24) * us.length + 4 := by
  induction us with
  | nil => simp [pairs]
  | cons u us ih =>
    have hr := row_steps P f (P.pt u) (pairs P f vs us).out vs
    simp only [pairs, List.length_cons, Nat.mul_succ]
    omega

private def minimumRun : List ℝ → Counted (Option ℝ)
  | [] => ⟨none, 4⟩
  | a :: as =>
    let rest := minimumRun as
    ⟨if 0 < a then some (rest.out.elim a (min a)) else rest.out, rest.steps + 16⟩

private theorem minimumRun_out (xs : List ℝ) : (minimumRun xs).out = minPositive xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [minimumRun, minPositive, ih]

private theorem minimumRun_steps (xs : List ℝ) : (minimumRun xs).steps ≤ 16 * xs.length + 4 := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    simp only [minimumRun, List.length_cons, Nat.mul_succ]
    omega

private def maximumRun : List ℝ → Counted ℝ
  | [] => ⟨0, 4⟩
  | a :: as =>
    let rest := maximumRun as
    ⟨max a rest.out, rest.steps + 12⟩

private theorem maximumRun_out (xs : List ℝ) : (maximumRun xs).out = maxNonneg xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [maximumRun, maxNonneg, ih]

private theorem maximumRun_steps (xs : List ℝ) : (maximumRun xs).steps ≤ 12 * xs.length + 4 := by
  induction xs with
  | nil => decide
  | cons a as ih =>
    simp only [maximumRun, List.length_cons, Nat.mul_succ]
    omega

private def materialize (P : Input n) (k : ℝ) : Input n :=
  let coords := Vector.ofFn fun i => shear k (P.pt i)
  { pt := fun i => coords[i.val]'i.isLt
    distinct := by
      intro i j h
      apply P.distinct
      apply shear_injective k
      simpa [coords] using h }

/-- Charge both pair loops, their reductions, a single coefficient
    calculation, and one vector write for every sheared point. -/
def run (P : Input n) : Counted (Input n) :=
  let vs := List.finRange n
  let horizontal := pairs P (fun a b => b.1 - a.1) vs vs
  let vertical := pairs P (fun a b => a.2 - b.2) vs vs
  let gap := minimumRun horizontal.out
  let spread := maximumRun vertical.out
  let k := gap.out.getD 1 / (2 * (1 + spread.out))
  ⟨materialize P k, 24 * n + 32 + horizontal.steps + vertical.steps + gap.steps + spread.steps⟩

private theorem input_ext {P Q : Input n} (h : P.pt = Q.pt) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

theorem run_out (P : Input n) : (run P).out = sheared P := by
  apply input_ext
  funext i
  simp [run, materialize, sheared, shearCoefficient, horizontalGap, verticalSpread, pairValues,
    pairs_out, minimumRun_out, maximumRun_out]

theorem run_steps (P : Input n) : (run P).steps ≤ 100 * (n + 1) ^ 2 := by
  let vs := List.finRange n
  let horizontal := pairs P (fun a b => b.1 - a.1) vs vs
  let vertical := pairs P (fun a b => a.2 - b.2) vs vs
  have hh : horizontal.steps ≤ (24 * n + 24) * n + 4 := by
    simpa [vs, horizontal] using pairs_steps P (fun a b => b.1 - a.1) vs vs
  have hv : vertical.steps ≤ (24 * n + 24) * n + 4 := by
    simpa [vs, vertical] using pairs_steps P (fun a b => a.2 - b.2) vs vs
  have hhl : horizontal.out.length = n * n := by simp [horizontal, vs, pairs_length]
  have hvl : vertical.out.length = n * n := by simp [vertical, vs, pairs_length]
  have hmin := minimumRun_steps horizontal.out
  have hmax := maximumRun_steps vertical.out
  rw [hhl] at hmin
  rw [hvl] at hmax
  change 24 * n + 32 + horizontal.steps + vertical.steps + (minimumRun horizontal.out).steps +
    (maximumRun vertical.out).steps ≤ _
  simp only [Nat.add_mul, Nat.mul_assoc] at hh hv
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
  omega

end ConvexLean.CoordinateCost
