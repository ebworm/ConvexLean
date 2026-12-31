import ConvexLean.Cost
import Mathlib.Tactic.Ring

/-! The left/cut/right execution order for an anchor's area recurrence,
with the cut work summed over the whole bisection tree. -/

namespace ConvexLean.AreaTraversal

open Cost (Counted)

inductive Job where
  | leaf (vertex : Nat)
  | cut (base height : Nat)
  deriving DecidableEq, Repr

def schedule (base : Nat) : Nat → List Job
  | 0 => [.leaf base]
  | h + 1 => schedule base h ++ .cut base h :: schedule (base + 2 ^ h) h

def run {State : Type*} (leaf : Nat → State → Counted State)
    (cut : Nat → Nat → State → Counted State) (base : Nat) : Nat → State → Counted State
  | 0, s => leaf base s
  | h + 1, s =>
    let left := run leaf cut base h s
    let crossing := cut base h left.out
    let right := run leaf cut (base + 2 ^ h) h crossing.out
    ⟨right.out, left.steps + crossing.steps + right.steps + 12⟩

def execute {State : Type*} (leaf : Nat → State → Counted State)
    (cut : Nat → Nat → State → Counted State) : Job → State → State
  | .leaf v, s => (leaf v s).out
  | .cut base h, s => (cut base h s).out

theorem run_out {State : Type*} (leaf : Nat → State → Counted State)
    (cut : Nat → Nat → State → Counted State) (base h : Nat) (s : State) :
    (run leaf cut base h s).out = (schedule base h).foldl (fun a j => execute leaf cut j a) s := by
  induction h generalizing base s with
  | zero => rfl
  | succ h ih =>
    simp only [run, schedule, List.foldl_append, List.foldl_cons]
    rw [ih, ih]
    rfl

def Span : Job → Nat
  | .leaf _ => 0
  | .cut _ h => 2 ^ h

def leafCharge (fee : Nat → Nat) (base height : Nat) : Nat :=
  ((schedule base height).map fun j => match j with
    | .leaf v => fee v
    | .cut _ _ => 0).sum

theorem leafCharge_succ (fee : Nat → Nat) (base h : Nat) :
    leafCharge fee base (h + 1) = leafCharge fee base h + leafCharge fee (base + 2 ^ h) h := by
  simp only [leafCharge, schedule, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.zero_add]

theorem span_sum (base h : Nat) : 2 * ((schedule base h).map Span).sum = h * 2 ^ h := by
  induction h generalizing base with
  | zero => simp [schedule, Span]
  | succ h ih =>
    calc
      _ = 2 * ((schedule base h).map Span).sum + 2 * 2 ^ h +
        2 * ((schedule (base + 2 ^ h) h).map Span).sum := by
          simp only [schedule, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Span]
          ring
      _ = _ := by simp only [ih, pow_succ]; ring

theorem run_steps {State : Type*} (leaf : Nat → State → Counted State)
    (cut : Nat → Nat → State → Counted State) (base h : Nat) (s : State) (L C : Nat)
    (hLeaf : ∀ v s, (leaf v s).steps ≤ L)
    (hCut : ∀ b i s, i < h → (cut b i s).steps ≤ C * 2 ^ i) :
    (run leaf cut base h s).steps ≤ 2 ^ h * (L + h * (C + 12)) := by
  induction h generalizing base s with
  | zero => simpa [run] using hLeaf base s
  | succ h ih =>
    have hLower : ∀ b i s, i < h → (cut b i s).steps ≤ C * 2 ^ i :=
      fun b i s hi => hCut b i s (hi.trans (Nat.lt_succ_self _))
    have hL := ih base s hLower
    let left := run leaf cut base h s
    let crossing := cut base h left.out
    have hCross : crossing.steps ≤ C * 2 ^ h := hCut base h left.out (Nat.lt_succ_self _)
    have hR := ih (base + 2 ^ h) crossing.out hLower
    have hSlack : C * 2 ^ h + 12 ≤ 2 ^ h * (C + 12) := by
      calc
        C * 2 ^ h + 12 ≤ C * 2 ^ h + 2 ^ h * 12 := by
          have hp : 0 < (2 : Nat) ^ h := Nat.pow_pos (by decide)
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left 12 hp) _
        _ = _ := by ring
    calc
      _ = left.steps + crossing.steps + (run leaf cut (base + 2 ^ h) h crossing.out).steps + 12 := rfl
      _ ≤ 2 ^ h * (L + h * (C + 12)) + (C * 2 ^ h) + 2 ^ h * (L + h * (C + 12)) + 12 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hL hCross) hR) 12
      _ = 2 ^ h * (L + h * (C + 12)) + 2 ^ h * (L + h * (C + 12)) + (C * 2 ^ h + 12) := by ring
      _ ≤ 2 ^ h * (L + h * (C + 12)) + 2 ^ h * (L + h * (C + 12)) + 2 ^ h * (C + 12) :=
        Nat.add_le_add_left hSlack _
      _ ≤ 2 ^ (h + 1) * (L + (h + 1) * (C + 12)) := by
        rw [pow_succ]
        have hExtra : 0 ≤ 2 ^ h * (C + 12) := Nat.zero_le _
        calc
          _ ≤ 2 ^ h * ((L + h * (C + 12)) + (L + h * (C + 12)) + (C + 12) + (C + 12)) := by
            simpa only [Nat.mul_add, Nat.add_zero] using Nat.add_le_add_left hExtra
              (2 ^ h * (L + h * (C + 12)) + 2 ^ h * (L + h * (C + 12)) + 2 ^ h * (C + 12))
          _ = _ := by ring

theorem run_steps_leafCharge {State : Type*} (leaf : Nat → State → Counted State)
    (cut : Nat → Nat → State → Counted State) (base h : Nat) (s : State) (fee : Nat → Nat) (C : Nat)
    (hLeaf : ∀ v s, (leaf v s).steps ≤ fee v)
    (hCut : ∀ b i s, i < h → (cut b i s).steps ≤ C * 2 ^ i) :
    (run leaf cut base h s).steps ≤ leafCharge fee base h + 2 ^ h * h * (C + 12) := by
  induction h generalizing base s with
  | zero => simpa [run, leafCharge, schedule] using hLeaf base s
  | succ h ih =>
    let left := run leaf cut base h s
    let crossing := cut base h left.out
    let right := run leaf cut (base + 2 ^ h) h crossing.out
    have hLower : ∀ b i s, i < h → (cut b i s).steps ≤ C * 2 ^ i :=
      fun b i s hi => hCut b i s (hi.trans (Nat.lt_succ_self _))
    have hL : left.steps ≤ leafCharge fee base h + 2 ^ h * h * (C + 12) := ih base s hLower
    have hR : right.steps ≤ leafCharge fee (base + 2 ^ h) h + 2 ^ h * h * (C + 12) :=
      ih (base + 2 ^ h) crossing.out hLower
    have hCross : crossing.steps ≤ C * 2 ^ h := hCut _ _ _ (Nat.lt_succ_self _)
    have hSlack : crossing.steps + 12 ≤ 2 ^ h * (C + 12) := calc
      _ ≤ C * 2 ^ h + 2 ^ h * 12 := Nat.add_le_add hCross (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
      _ = _ := by ring
    calc
      _ = left.steps + right.steps + (crossing.steps + 12) := by
        change left.steps + crossing.steps + right.steps + 12 = _
        ac_rfl
      _ ≤ (leafCharge fee base h + 2 ^ h * h * (C + 12)) +
          (leafCharge fee (base + 2 ^ h) h + 2 ^ h * h * (C + 12)) + 2 ^ h * (C + 12) :=
        Nat.add_le_add (Nat.add_le_add hL hR) hSlack
      _ ≤ (leafCharge fee base h + 2 ^ h * h * (C + 12)) +
          (leafCharge fee (base + 2 ^ h) h + 2 ^ h * h * (C + 12)) + 2 ^ h * (C + 12) +
          2 ^ h * (C + 12) := Nat.le_add_right _ _
      _ = _ := by rw [leafCharge_succ, pow_succ]; ring

end ConvexLean.AreaTraversal
