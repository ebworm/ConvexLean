import ConvexLean.Cost

/-! Alternate individual charged steps of two resumable counting procedures. -/
namespace ConvexLean.CountingDovetail

open Cost (Counted)

structure Machine (State Result : Type) where
  tick : State → State
  answer : State → Option Result

variable {A B R : Type}

private def after (tick : A → A) : Nat → A → A
  | 0, a => a
  | turns+1, a => after tick turns (tick a)

private def inspect (left : Machine A R) (right : Machine B R) (a : A) (b : B) : Counted (Option R) :=
  match left.answer a, right.answer b with
  | some value, _ => ⟨some value, 4⟩
  | none, some value => ⟨some value, 6⟩
  | none, none => ⟨none, 8⟩

/-- A full round gives each still-running machine one step. -/
def run (left : Machine A R) (right : Machine B R) : Nat → A → B → Counted (Option R)
  | 0, a, b => inspect left right a b
  | turns+1, a, b =>
    let done := inspect left right a b
    if done.out.isSome then done
    else
      let next := run left right turns (left.tick a) (right.tick b)
      ⟨next.out, next.steps+done.steps⟩

def finishedAfter (machine : Machine A R) (turns : Nat) (a : A) : Prop :=
  ∃ value, machine.answer (after machine.tick turns a) = some value

theorem finishes (left : Machine A R) (right : Machine B R) (turns fuel : Nat) (a : A) (b : B)
    (hFuel : turns ≤ fuel) (hDone : finishedAfter left turns a ∨ finishedAfter right turns b) :
    (∃ value, (run left right fuel a b).out = some value) ∧ (run left right fuel a b).steps ≤ 8*turns+8 := by
  induction turns generalizing fuel a b with
  | zero =>
    rcases hDone with ⟨value,h⟩ | ⟨value,h⟩
    · change left.answer a = some value at h
      cases fuel <;> simp [run,inspect,h]
    · change right.answer b = some value at h
      cases fuel <;> cases hLeft : left.answer a <;> simp [run,inspect,h,hLeft]
  | succ turns ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases hLeft : left.answer a with
      | some value => simp [run,inspect,hLeft] <;> omega
      | none =>
        cases hRight : right.answer b with
        | some value => simp [run,inspect,hLeft,hRight] <;> omega
        | none =>
          have hNext : finishedAfter left turns (left.tick a) ∨ finishedAfter right turns (right.tick b) := hDone
          obtain ⟨hOut,hBound⟩ := ih fuel (left.tick a) (right.tick b) (by omega) hNext
          simpa [run,inspect,hLeft,hRight] using
            (show (∃ value, (run left right fuel (left.tick a) (right.tick b)).out = some value) ∧
                (run left right fuel (left.tick a) (right.tick b)).steps + 8 ≤ 8*(turns+1)+8 from
              ⟨hOut,by omega⟩)

theorem sound (left : Machine A R) (right : Machine B R) (Accept : R → Prop)
    (hLeft : ∀ a value, left.answer a = some value → Accept value)
    (hRight : ∀ b value, right.answer b = some value → Accept value)
    (fuel : Nat) (a : A) (b : B) (value : R) (h : (run left right fuel a b).out = some value) : Accept value := by
  induction fuel generalizing a b with
  | zero =>
    cases ha : left.answer a with
    | some x =>
      have he : x = value := by simpa [run,inspect,ha] using h
      exact hLeft a value (he ▸ ha)
    | none =>
      cases hb : right.answer b with
      | none => simp [run,inspect,ha,hb] at h
      | some x =>
        have he : x = value := by simpa [run,inspect,ha,hb] using h
        exact hRight b value (he ▸ hb)
  | succ fuel ih =>
    cases ha : left.answer a with
    | some x =>
      have he : x = value := by simpa [run,inspect,ha] using h
      exact hLeft a value (he ▸ ha)
    | none =>
      cases hb : right.answer b with
      | some x =>
        have he : x = value := by simpa [run,inspect,ha,hb] using h
        exact hRight b value (he ▸ hb)
      | none => exact ih (left.tick a) (right.tick b) (by simpa [run,inspect,ha,hb] using h)

theorem min_steps (left : Machine A R) (right : Machine B R) (fuel tLeft tRight : Nat) (a : A) (b : B)
    (hFuel : min tLeft tRight ≤ fuel) (hLeft : finishedAfter left tLeft a) (hRight : finishedAfter right tRight b) :
    (∃ value, (run left right fuel a b).out = some value) ∧
      (run left right fuel a b).steps ≤ 8*min tLeft tRight+8 := by
  apply finishes left right (min tLeft tRight) fuel a b hFuel
  rcases Nat.le_total tLeft tRight with h | h
  · rw [Nat.min_eq_left h]; exact Or.inl hLeft
  · rw [Nat.min_eq_right h]; exact Or.inr hRight

end ConvexLean.CountingDovetail
