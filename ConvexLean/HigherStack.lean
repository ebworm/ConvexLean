import ConvexLean.Cost
import Mathlib.Basic.Real.Basic

/-! The two nearest-higher scans for the quadrilateral application. -/

namespace ConvexLean.HigherStack

open Cost (Counted)

variable {V : Type*}

noncomputable def exceeds (height : V → ℝ) (limit : ℝ) (v : V) : Bool := decide (limit < height v)

noncomputable def pop (height : V → ℝ) (limit : ℝ) : List V → Counted (List V)
  | [] => ⟨[], 3⟩
  | x :: xs =>
    if exceeds height limit x then ⟨x :: xs, 7⟩
    else
      let rest := pop height limit xs
      ⟨rest.out, rest.steps + 7⟩

theorem pop_steps (height : V → ℝ) (limit : ℝ) (stack : List V) :
    (pop height limit stack).steps + 7 * (pop height limit stack).out.length ≤ 7 * stack.length + 7 := by
  induction stack with
  | nil => simp [pop]
  | cons x xs ih =>
    by_cases h : exceeds height limit x <;>
      simp only [pop, h, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
    · omega
    · omega

theorem pop_top (height : V → ℝ) (limit : ℝ) (stack : List V) :
    (pop height limit stack).out.head? = stack.find? (exceeds height limit) := by
  induction stack with
  | nil => rfl
  | cons x xs ih => by_cases h : exceeds height limit x <;> simp [pop, h, ih]

theorem pop_preserve (height : V → ℝ) {limit bound : ℝ} (hLe : limit ≤ bound) (stack : List V) :
    (pop height limit stack).out.find? (exceeds height bound) = stack.find? (exceeds height bound) := by
  induction stack with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : exceeds height limit x
    · simp [pop, h]
    · have hx : height x ≤ limit := le_of_not_gt (by simpa [exceeds] using h)
      have hBound : exceeds height bound x = false := by simp [exceeds, (hx.trans hLe).not_gt]
      simp [pop, h, hBound, ih]

structure Scanned (V : Type*) where
  stack : List V
  stops : List (V × Option V)

noncomputable def scan (height : V → ℝ) : List V → Counted (Scanned V)
  | [] => ⟨⟨[], []⟩, 3⟩
  | x :: xs =>
    let tail := scan height xs
    let keep := pop height (height x) tail.out.stack
    ⟨⟨x :: keep.out, (x, keep.out.head?) :: tail.out.stops⟩, tail.steps + keep.steps + 10⟩

noncomputable def stopsRef (height : V → ℝ) : List V → List (V × Option V)
  | [] => []
  | x :: xs => (x, xs.find? (exceeds height (height x))) :: stopsRef height xs

theorem scan_spec (height : V → ℝ) (xs : List V) :
    (∀ bound, (scan height xs).out.stack.find? (exceeds height bound) = xs.find? (exceeds height bound)) ∧
    (scan height xs).out.stops = stopsRef height xs ∧
    (scan height xs).steps + 7 * (scan height xs).out.stack.length ≤ 24 * xs.length + 3 := by
  induction xs with
  | nil => simp [scan, stopsRef]
  | cons x xs ih =>
    let tail := scan height xs
    let keep := pop height (height x) tail.out.stack
    have hPrice := pop_steps height (height x) tail.out.stack
    refine ⟨?_, ?_, ?_⟩
    · intro bound
      change (x :: keep.out).find? (exceeds height bound) = (x :: xs).find? (exceeds height bound)
      by_cases h : exceeds height bound x
      · simp [h]
      · have hX : height x ≤ bound := le_of_not_gt (by simpa [exceeds] using h)
        simpa [h, keep, pop_preserve height hX] using ih.1 bound
    · simp only [scan, stopsRef, pop_top, ih.1, ih.2.1]
    · have hTail : tail.steps + 7 * tail.out.stack.length ≤ 24 * xs.length + 3 := ih.2.2
      change tail.steps + keep.steps + 10 + 7 * (keep.out.length + 1) ≤ 24 * (xs.length + 1) + 3
      change keep.steps + 7 * keep.out.length ≤ 7 * tail.out.stack.length + 7 at hPrice
      omega

noncomputable def both (height : V → ℝ) (xs : List V) : Counted (List (V × Option V) × List (V × Option V)) :=
  let right := scan height xs
  let left := scan height xs.reverse
  ⟨(left.out.stops.reverse, right.out.stops), left.steps + right.steps + 8 * xs.length + 4⟩

theorem both_verified (height : V → ℝ) (xs : List V) :
    (both height xs).out = ((stopsRef height xs.reverse).reverse, stopsRef height xs) ∧
    (both height xs).steps ≤ 56 * xs.length + 10 := by
  obtain ⟨_, hRight, hRightCost⟩ := scan_spec height xs
  obtain ⟨_, hLeft, hLeftCost⟩ := scan_spec height xs.reverse
  constructor
  · simp [both, hRight, hLeft]
  · rw [List.length_reverse] at hLeftCost
    change (scan height xs.reverse).steps + (scan height xs).steps + 8 * xs.length + 4 ≤ _
    omega

end ConvexLean.HigherStack
