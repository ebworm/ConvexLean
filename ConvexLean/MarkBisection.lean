import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

/-! Witness recovery by testing prefixes of a list of marks. `testedSize`
charges the sizes of the tested prefixes, independently of the test oracle. -/

namespace ConvexLean.MarkBisection

variable {A : Type*}

structure Result (A : Type*) where
  mark : Option A
  tests : ℕ
  testedSize : ℕ

def search (test : List A → Bool) : ℕ → List A → Result A
  | 0, xs => ⟨xs.head?, 0, 0⟩
  | fuel + 1, xs =>
    if xs.length ≤ 1 then ⟨xs.head?, 0, 0⟩
    else
      let pivot := xs.length / 2
      let left := xs.take pivot
      let right := xs.drop pivot
      let branch := if test left then left else right
      let result := search test fuel branch
      ⟨result.mark, result.tests + 1, result.testedSize + left.length⟩

private theorem good_head {Good : A → Prop} {xs : List A} (hSmall : xs.length ≤ 1)
    (hGood : ∃ a ∈ xs, Good a) : ∃ a ∈ xs, xs.head? = some a ∧ Good a := by
  cases xs with
  | nil => simp at hGood
  | cons a rest =>
    cases rest with
    | nil => simpa using hGood
    | cons b rest => simp at hSmall

theorem search_spec_bounded (test : List A → Bool) {Good : A → Prop} {limit : ℕ}
    (hTest : ∀ ys, ys.length ≤ limit → (test ys = true ↔ ∃ a ∈ ys, Good a)) (fuel : ℕ) (xs : List A)
    (hCap : xs.length ≤ 2 ^ fuel) (hCount : xs.length ≤ limit) (hGood : ∃ a ∈ xs, Good a) :
    ∃ a ∈ xs, (search test fuel xs).mark = some a ∧ Good a ∧
      (search test fuel xs).tests ≤ fuel ∧ (search test fuel xs).testedSize ≤ xs.length - 1 := by
  induction fuel generalizing xs with
  | zero =>
    obtain ⟨a, ha, hHead, hA⟩ := good_head (by simpa using hCap) hGood
    exact ⟨a, ha, hHead, hA, Nat.le_refl _, Nat.zero_le _⟩
  | succ k ih =>
    by_cases hSmall : xs.length ≤ 1
    · obtain ⟨a, ha, hHead, hA⟩ := good_head hSmall hGood
      exact ⟨a, ha, by simpa [search, hSmall] using hHead, hA,
        by simp [search, hSmall], by simp [search, hSmall]⟩
    · let pivot := xs.length / 2
      let left := xs.take pivot
      let right := xs.drop pivot
      let branch := if test left then left else right
      have hPivot : pivot ≤ xs.length := by dsimp [pivot]; omega
      have hLeft : left.length = pivot := by simp [left, hPivot]
      have hRight : right.length = xs.length - pivot := by simp [right]
      have hLeftTest := hTest left (hLeft.trans_le (hPivot.trans hCount))
      have hGoodBranch : ∃ a ∈ branch, Good a := by
        cases hEval : test left with
        | false =>
          obtain ⟨a, ha, hA⟩ := hGood
          have hm : a ∈ left ++ right := by simpa [left, right, List.take_append_drop] using ha
          have hNo : a ∉ left := by
            intro haL
            have he := hLeftTest.mpr ⟨a, haL, hA⟩
            simp [hEval] at he
          exact ⟨a, by simpa [branch, hEval] using (List.mem_append.mp hm).resolve_left hNo, hA⟩
        | true => simpa [branch, hEval] using hLeftTest.mp hEval
      have hSize : branch.length + left.length ≤ xs.length := by
        have ht : 2 * pivot ≤ xs.length := by dsimp [pivot]; omega
        cases hEval : test left
        · have he : branch = right := by simp [branch, hEval]
          rw [he, hRight, hLeft]
          omega
        · have he : branch = left := by simp [branch, hEval]
          rw [he, hLeft]
          omega
      have hBranchCap : branch.length ≤ 2 ^ k := by
        rw [Nat.pow_succ] at hCap
        have hm : pivot = xs.length / 2 := rfl
        cases hEval : test left
        · have he : branch = right := by simp [branch, hEval]
          rw [he, hRight]
          omega
        · have he : branch = left := by simp [branch, hEval]
          rw [he, hLeft]
          omega
      obtain ⟨a, ha, hMark, hA, hTests, hTotal⟩ := ih branch hBranchCap (by omega) hGoodBranch
      have hIn : a ∈ xs := by
        cases hEval : test left
        · have hr : a ∈ xs.drop pivot := by simpa [branch, right, hEval] using ha
          exact (List.drop_sublist pivot xs).subset hr
        · have hl : a ∈ xs.take pivot := by simpa [branch, left, hEval] using ha
          exact (List.take_sublist pivot xs).subset hl
      have hNonempty : 0 < branch.length := List.length_pos_of_mem ha
      simp only [search, ite_eq_right hSmall]
      refine ⟨a, hIn, hMark, hA, ?_, ?_⟩
      · change (search test k branch).tests + 1 ≤ k + 1
        omega
      · change (search test k branch).testedSize + left.length ≤ xs.length - 1
        omega

def run (test : List A → Bool) (xs : List A) : Result A := search test (xs.length.log2 + 1) xs

theorem run_spec_bounded (test : List A → Bool) {Good : A → Prop} {limit : ℕ}
    (hTest : ∀ ys, ys.length ≤ limit → (test ys = true ↔ ∃ a ∈ ys, Good a)) (xs : List A)
    (hCount : xs.length ≤ limit) (hGood : ∃ a ∈ xs, Good a) :
    ∃ a ∈ xs, (run test xs).mark = some a ∧ Good a ∧
      (run test xs).tests ≤ xs.length.log2 + 1 ∧ (run test xs).testedSize ≤ xs.length - 1 :=
  search_spec_bounded test hTest _ xs (Nat.le_of_lt Nat.lt_log2_self) hCount hGood

theorem run_spec (test : List A → Bool) {Good : A → Prop}
    (hTest : ∀ ys, test ys = true ↔ ∃ a ∈ ys, Good a) (xs : List A) (hGood : ∃ a ∈ xs, Good a) :
    ∃ a ∈ xs, (run test xs).mark = some a ∧ Good a ∧
      (run test xs).tests ≤ xs.length.log2 + 1 ∧ (run test xs).testedSize ≤ xs.length - 1 :=
  run_spec_bounded test (fun ys _ => hTest ys) xs (le_refl _) hGood

end ConvexLean.MarkBisection
