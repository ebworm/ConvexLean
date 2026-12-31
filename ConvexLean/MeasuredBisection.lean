import ConvexLean.MarkBisection
import ConvexLean.Cost

/-! A charged version of the existing mark bisection. Each tested prefix is
charged the steps of the test that actually determines the branch. -/

namespace ConvexLean.MarkBisection

open Cost (Counted)

variable {A : Type}

def measuredSearch (test : List A → Counted Bool) : Nat → List A → Counted (Result A)
  | 0, xs => ⟨⟨xs.head?, 0, 0⟩, 4⟩
  | fuel + 1, xs =>
    if xs.length ≤ 1 then ⟨⟨xs.head?, 0, 0⟩, 16⟩
    else
      let pivot := xs.length / 2
      let left := xs.take pivot
      let right := xs.drop pivot
      let trial := test left
      let branch := if trial.out then left else right
      let rest := measuredSearch test fuel branch
      ⟨⟨rest.out.mark, rest.out.tests + 1, rest.out.testedSize + left.length⟩,
        trial.steps + rest.steps + 64 * xs.length + 16⟩

theorem measuredSearch_out (test : List A → Counted Bool) (fuel : Nat) (xs : List A) :
    (measuredSearch test fuel xs).out = search (fun ys => (test ys).out) fuel xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : xs.length ≤ 1 <;> simp [measuredSearch, search, hs, ih]

theorem measuredSearch_steps (test : List A → Counted Bool) (fixed perMark limit fuel : Nat) (xs : List A)
    (hcost : ∀ ys, ys.length ≤ limit → (test ys).steps ≤ fixed + perMark * ys.length)
    (hlimit : xs.length ≤ limit) :
    let result := measuredSearch test fuel xs
    result.steps ≤ (fixed + 80) * result.out.tests + (perMark + 128) * result.out.testedSize + 16 := by
  induction fuel generalizing xs with
  | zero => simp [measuredSearch]
  | succ fuel ih =>
    by_cases hs : xs.length ≤ 1
    · simp [measuredSearch, hs]
    · let pivot := xs.length / 2
      let left := xs.take pivot
      let right := xs.drop pivot
      let trial := test left
      let branch := if trial.out then left else right
      let rest := measuredSearch test fuel branch
      have hpivot : pivot ≤ xs.length := by dsimp [pivot]; omega
      have hleft : left.length = pivot := by simp [left, hpivot]
      have hright : right.length = xs.length - pivot := by simp [right]
      have hleftCap : left.length ≤ limit := by omega
      have hbranchCap : branch.length ≤ limit := by
        cases htrial : trial.out <;> simp [branch, htrial, hleft, hright] <;> omega
      have htrial : trial.steps ≤ fixed + perMark * left.length := hcost left hleftCap
      have hrest : rest.steps ≤ (fixed + 80) * rest.out.tests + (perMark + 128) * rest.out.testedSize + 16 :=
        ih branch hbranchCap
      have hm : xs.length ≤ 2 * left.length + 1 := by rw [hleft]; dsimp [pivot]; omega
      simp only [measuredSearch, ite_eq_right hs]
      change trial.steps + rest.steps + 64 * xs.length + 16 ≤
        (fixed + 80) * (rest.out.tests + 1) +
          (perMark + 128) * (rest.out.testedSize + left.length) + 16
      rw [Nat.mul_succ, Nat.mul_add, Nat.add_mul perMark 128 left.length]
      omega

def measuredRun (test : List A → Counted Bool) (xs : List A) : Counted (Result A) :=
  measuredSearch test (xs.length.log2 + 1) xs

theorem measuredRun_out (test : List A → Counted Bool) (xs : List A) :
    (measuredRun test xs).out = run (fun ys => (test ys).out) xs :=
  measuredSearch_out test _ xs

theorem search_counts (test : List A → Bool) (fuel : Nat) (xs : List A) :
    (search test fuel xs).tests ≤ fuel ∧ (search test fuel xs).testedSize ≤ xs.length - 1 := by
  induction fuel generalizing xs with
  | zero => exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  | succ fuel ih =>
    by_cases hs : xs.length ≤ 1
    · simp [search, hs]
    · let pivot := xs.length / 2
      let left := xs.take pivot
      let right := xs.drop pivot
      let next := if test left then left else right
      have hp : pivot ≤ xs.length := by dsimp [pivot]; omega
      have hl : left.length = pivot := by simp [left, hp]
      have hr : right.length = xs.length - pivot := by simp [right]
      have hsize : next.length + left.length ≤ xs.length ∧ 0 < next.length := by
        cases htest : test left
        · simp [next, htest, hl, hr]
          dsimp [pivot]
          omega
        · simp [next, htest, hl, hr]
          dsimp [pivot]
          omega
      have hnext := ih next
      simp only [search, ite_eq_right hs]
      change (search test fuel next).tests + 1 ≤ fuel + 1 ∧
        (search test fuel next).testedSize + left.length ≤ xs.length - 1
      omega

theorem measuredRun_counts (test : List A → Counted Bool) (xs : List A) :
    (measuredRun test xs).out.tests ≤ xs.length.log2 + 1 ∧
      (measuredRun test xs).out.testedSize ≤ xs.length - 1 := by
  rw [measuredRun_out]
  exact search_counts _ _ _

end ConvexLean.MarkBisection
