import Init.Data.List.Sort.Lemmas
import Init.Data.Nat.Log2
import Init.Omega

/-! A counted stable merge sort for the edge scheduling pass.

The model uses word registers and singly linked list cells. A test, word
arithmetic operation, load, store, allocation of a fixed-size cell, or
call/return costs one step. The comparator has a separate instruction budget.
Length, split, and merge traverse the lists explicitly and charge per visited
cell, including allocation and stack work. Returning a suffix passes its head
address. Natural numbers model words large enough to address the run's storage.
-/

namespace ConvexLean.Cost

structure Counted (α : Type u) where
  out : α
  steps : Nat

variable {α : Type u}

private def lengthRun : List α → Counted Nat
  | [] => ⟨0, 4⟩
  | _ :: xs =>
    let rest := lengthRun xs
    ⟨rest.out + 1, rest.steps + 8⟩

@[simp] private theorem lengthRun_out (xs : List α) : (lengthRun xs).out = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lengthRun, ih]

private theorem lengthRun_steps (xs : List α) : (lengthRun xs).steps ≤ 8 * (xs.length + 1) := by
  induction xs with
  | nil => simp [lengthRun]
  | cons x xs ih =>
    simp only [lengthRun, List.length_cons]
    omega

private def splitRun (xs : List α) (cut : Nat) : Counted (List α × List α) :=
  match cut, xs with
  | 0, xs => ⟨([], xs), 4⟩
  | _ + 1, [] => ⟨([], []), 4⟩
  | cut + 1, x :: xs =>
    let rest := splitRun xs cut
    ⟨(x :: rest.out.1, rest.out.2), rest.steps + 12⟩

@[simp] private theorem splitRun_out (xs : List α) (cut : Nat) :
    (splitRun xs cut).out = (xs.take cut, xs.drop cut) := by
  induction cut generalizing xs with
  | zero => simp [splitRun]
  | succ cut ih =>
    cases xs with
    | nil => simp [splitRun]
    | cons x xs => simp [splitRun, ih]

private theorem splitRun_steps (xs : List α) (cut : Nat) :
    (splitRun xs cut).steps ≤ 12 * (cut + 1) := by
  induction cut generalizing xs with
  | zero => simp [splitRun]
  | succ cut ih =>
    cases xs with
    | nil => simp only [splitRun]; omega
    | cons x xs =>
      have h := ih xs
      simp only [splitRun]
      omega

def balancedSplit (xs : List α) : Counted (List α × List α) :=
  let length := lengthRun xs
  let halves := splitRun xs ((length.out + 1) / 2)
  ⟨halves.out, length.steps + halves.steps + 8⟩

theorem balancedSplit_out (xs : List α) :
    (balancedSplit xs).out = (xs.take ((xs.length + 1) / 2), xs.drop ((xs.length + 1) / 2)) := by
  simp [balancedSplit]

theorem balancedSplit_steps (xs : List α) : (balancedSplit xs).steps ≤ 20 * xs.length + 28 := by
  have hLen := lengthRun_steps xs
  have hSplit := splitRun_steps xs ((xs.length + 1) / 2)
  simp only [balancedSplit, lengthRun_out]
  omega

private def mergeRun (le : α → α → Bool) (cmp : Nat) (xs ys : List α) : Counted (List α) :=
  match xs, ys with
  | [], ys => ⟨ys, 8⟩
  | xs, [] => ⟨xs, 8⟩
  | x :: xs, y :: ys =>
    if le x y then
      let rest := mergeRun le cmp xs (y :: ys)
      ⟨x :: rest.out, rest.steps + (cmp + 16)⟩
    else
      let rest := mergeRun le cmp (x :: xs) ys
      ⟨y :: rest.out, rest.steps + (cmp + 16)⟩
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

@[simp] private theorem mergeRun_out (le : α → α → Bool) (cmp : Nat) (xs ys : List α) :
    (mergeRun le cmp xs ys).out = List.merge xs ys le := by
  cases xs with
  | nil => simp [mergeRun]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeRun]
    | cons y ys =>
      rw [mergeRun, List.cons_merge_cons]
      by_cases h : le x y = true
      · simp only [ite_eq_left h]
        rw [mergeRun_out le cmp xs (y :: ys)]
      · simp only [ite_eq_right h]
        rw [mergeRun_out le cmp (x :: xs) ys]
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

private theorem mergeRun_steps (le : α → α → Bool) (cmp : Nat) (xs ys : List α) :
    (mergeRun le cmp xs ys).steps ≤ (cmp + 16) * (xs.length + ys.length) + 8 := by
  cases xs with
  | nil => simp [mergeRun]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeRun]
    | cons y ys =>
      rw [mergeRun]
      split
      · have h := mergeRun_steps le cmp xs (y :: ys)
        simp only [List.length_cons] at h ⊢
        rw [show xs.length + 1 + (ys.length + 1) = (xs.length + (ys.length + 1)) + 1 by omega,
          Nat.mul_succ]
        omega
      · have h := mergeRun_steps le cmp (x :: xs) ys
        simp only [List.length_cons] at h ⊢
        rw [show xs.length + 1 + (ys.length + 1) = (xs.length + 1 + ys.length) + 1 by omega,
          Nat.mul_succ]
        omega
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

/-- The shared sorting pass. Each comparison is charged `cmp` steps in
    addition to list manipulation and recursion. -/
def sort (le : α → α → Bool) (cmp : Nat) (xs : List α) : Counted (List α) :=
  match xs with
  | [] => ⟨[], 8⟩
  | [x] => ⟨[x], 8⟩
  | x :: y :: ys =>
    let input := x :: y :: ys
    let len := lengthRun input
    let cut := (len.out + 1) / 2
    let halves := splitRun input cut
    let left := sort le cmp halves.out.1
    let right := sort le cmp halves.out.2
    let merged := mergeRun le cmp left.out right.out
    ⟨merged.out, len.steps + halves.steps + left.steps + right.steps + merged.steps + 16⟩
termination_by xs.length
decreasing_by
  all_goals simp_wf
  all_goals try simp only [splitRun_out, lengthRun_out, List.length_take, List.length_drop,
    List.length_cons, Nat.succ_eq_add_one]
  all_goals omega

theorem sort_out (le : α → α → Bool) (cmp : Nat) (xs : List α) :
    (sort le cmp xs).out = xs.mergeSort le := by
  cases xs with
  | nil => simp [sort]
  | cons x xs =>
    cases xs with
    | nil => simp [sort]
    | cons y ys =>
      let input := x :: y :: ys
      let cut := (input.length + 1) / 2
      have hp : cut ≤ input.length := by dsimp [cut]; omega
      have hb : (input.drop cut).length ≤ (input.take cut).length ∧
          (input.take cut).length ≤ (input.drop cut).length + 1 := by
        simp only [List.length_take, List.length_drop, Nat.min_eq_left hp]
        dsimp [cut]
        omega
      rw [sort]
      simp only [mergeRun_out, lengthRun_out, splitRun_out]
      change List.merge (sort le cmp (input.take cut)).out (sort le cmp (input.drop cut)).out le =
        input.mergeSort le
      rw [sort_out le cmp (input.take cut), sort_out le cmp (input.drop cut)]
      have h := List.mergeSort_append (le := le) (input.take cut) (input.drop cut) hb.1 hb.2
      rw [List.take_append_drop] at h
      exact h.symm
termination_by xs.length
decreasing_by
  all_goals simp_wf
  all_goals try simp only [cut, input, List.length_take, List.length_drop, List.length_cons,
    Nat.succ_eq_add_one]
  all_goals omega

theorem sort_perm (le : α → α → Bool) (cmp : Nat) (xs : List α) :
    (sort le cmp xs).out.Perm xs := by
  rw [sort_out]
  exact List.mergeSort_perm xs le

theorem sort_pairwise (le : α → α → Bool) (cmp : Nat) (xs : List α)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a) :
    (sort le cmp xs).out.Pairwise (fun a b => le a b) := by
  rw [sort_out]
  exact List.pairwise_mergeSort trans total xs

/- Bound the cost by the sum of local work over a binary tree of bounded depth. -/
theorem sort_steps_pow (le : α → α → Bool) (cmp depth : Nat) (xs : List α)
    (hsize : xs.length ≤ 2 ^ depth) :
    (sort le cmp xs).steps ≤ ((cmp + 96) * (depth + 1)) * max 1 xs.length := by
  have hbase (k : Nat) : 8 ≤ (cmp + 96) * (k + 1) := by
    rw [Nat.mul_succ]
    omega
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sort]
    | cons x xs =>
      cases xs with
      | nil => simp [sort]
      | cons y ys =>
        simp only [List.length_cons, Nat.pow_zero] at hsize
        omega
  | succ depth ih =>
    cases xs with
    | nil => simpa [sort] using hbase (depth + 1)
    | cons x xs =>
      cases xs with
      | nil => simpa [sort] using hbase (depth + 1)
      | cons y ys =>
        let input := x :: y :: ys
        let cut := (input.length + 1) / 2
        let left := input.take cut
        let right := input.drop cut
        have hlen : 2 ≤ input.length := by simp [input]
        have hcut : cut ≤ input.length := by dsimp [cut]; omega
        have hl : left.length = cut := by simp [left, List.length_take, Nat.min_eq_left hcut]
        have hr : right.length = input.length - cut := by simp [right]
        have hsum : left.length + right.length = input.length := by omega
        have hn : input.length ≤ 2 ^ depth + 2 ^ depth := by
          change input.length ≤ 2 ^ (depth + 1) at hsize
          simpa only [Nat.two_pow_succ] using hsize
        have hlpos : 1 ≤ left.length := by dsimp [cut] at hl; omega
        have hrpos : 1 ≤ right.length := by dsimp [cut] at hr; omega
        have hlmax : left.length ≤ 2 ^ depth := by dsimp [cut] at hl; omega
        have hrmax : right.length ≤ 2 ^ depth := by dsimp [cut] at hr; omega
        have hleft := ih left hlmax
        have hright := ih right hrmax
        rw [Nat.max_eq_right hlpos] at hleft
        rw [Nat.max_eq_right hrpos] at hright
        have hrec : (sort le cmp left).steps + (sort le cmp right).steps ≤
            ((cmp + 96) * (depth + 1)) * input.length := by
          rw [← hsum, Nat.mul_add]
          exact Nat.add_le_add hleft hright
        have hlength := lengthRun_steps input
        have hsplit := splitRun_steps input cut
        have hmerge := mergeRun_steps le cmp (sort le cmp left).out (sort le cmp right).out
        rw [(sort_perm le cmp left).length_eq, (sort_perm le cmp right).length_eq, hsum,
          Nat.add_mul] at hmerge
        have hoverhead : (lengthRun input).steps + (splitRun input cut).steps +
            (mergeRun le cmp (sort le cmp left).out (sort le cmp right).out).steps + 16 ≤
            (cmp + 96) * input.length := by
          rw [Nat.add_mul]
          omega
        rw [sort]
        simp only [lengthRun_out, splitRun_out]
        change (lengthRun input).steps + (splitRun input cut).steps + (sort le cmp left).steps +
          (sort le cmp right).steps +
          (mergeRun le cmp (sort le cmp left).out (sort le cmp right).out).steps + 16 ≤
          ((cmp + 96) * ((depth + 1) + 1)) * max 1 input.length
        have hpos : 1 ≤ input.length := by omega
        rw [Nat.max_eq_right hpos, Nat.mul_succ (cmp + 96), Nat.add_mul]
        omega

theorem sort_steps_log (le : α → α → Bool) (cmp : Nat) (xs : List α) :
    (sort le cmp xs).steps ≤ ((cmp + 96) * (xs.length.log2 + 2)) * max 1 xs.length :=
  sort_steps_pow le cmp (xs.length.log2 + 1) xs (Nat.le_of_lt Nat.lt_log2_self)

theorem sort_steps_cubic (le : α → α → Bool) (cmp n : Nat) (xs : List α)
    (hsize : xs.length ≤ n * n) :
    (sort le cmp xs).steps ≤ (2 * (cmp + 96)) * (n + 1) ^ 3 := by
  have hn : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : xs.length ≤ 2 ^ (n + n) := by
    rw [Nat.pow_add]
    exact Nat.le_trans hsize (Nat.mul_le_mul hn hn)
  have hnext : n ≤ n + 1 := by omega
  have hmax : max 1 xs.length ≤ (n + 1) * (n + 1) := by
    apply Nat.max_le.mpr
    exact ⟨Nat.mul_pos (by omega) (by omega), Nat.le_trans hsize (Nat.mul_le_mul hnext hnext)⟩
  have hdepth : n + n + 1 ≤ 2 * (n + 1) := by omega
  calc
    (sort le cmp xs).steps ≤ ((cmp + 96) * (n + n + 1)) * max 1 xs.length :=
      sort_steps_pow le cmp (n + n) xs hpow
    _ ≤ ((cmp + 96) * (2 * (n + 1))) * ((n + 1) * (n + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hdepth) hmax
    _ = (2 * (cmp + 96)) * (n + 1) ^ 3 := by
      simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- A polynomially bounded natural counter or address fits in a logarithmic
    number of bits. The leading `c` accounts for a fixed operation budget. -/
theorem cubic_word_bound (n c value : Nat) (h : value ≤ c * (n + 1) ^ 3) :
    value < 2 ^ ((c.log2 + 1) + ((n + 1).log2 + 1) * 3) := by
  have hc : c < 2 ^ (c.log2 + 1) := Nat.lt_log2_self
  have hn : n + 1 < 2 ^ ((n + 1).log2 + 1) := Nat.lt_log2_self
  have hp : 0 < (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
  apply Nat.lt_of_le_of_lt h
  calc
    _ < 2 ^ (c.log2 + 1) * (n + 1) ^ 3 := Nat.mul_lt_mul_of_pos_right hc hp
    _ ≤ 2 ^ (c.log2 + 1) * (2 ^ ((n + 1).log2 + 1)) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hn) 3)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]

end ConvexLean.Cost

namespace ConvexLean.Cost

variable {α : Type u} {β : Type v}

private theorem lengthRun_map_run (f : α → β) (xs : List α) : lengthRun (xs.map f) = lengthRun xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, lengthRun, ih]

private theorem splitRun_map_steps (f : α → β) (xs : List α) (cut : Nat) :
    (splitRun (xs.map f) cut).steps = (splitRun xs cut).steps := by
  induction cut generalizing xs with
  | zero => simp [splitRun]
  | succ cut ih => cases xs <;> simp [splitRun, ih]

private theorem list_map_slice (f : α → β) (xs : List α) (cut : Nat) :
    (xs.map f).take cut = (xs.take cut).map f ∧ (xs.map f).drop cut = (xs.drop cut).map f := by
  induction cut generalizing xs with
  | zero => exact ⟨rfl, rfl⟩
  | succ cut ih =>
    cases xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs => exact ⟨congrArg (f x :: ·) (ih xs).1, (ih xs).2⟩

private theorem mergeRun_map_ref (f : α → β) (le₁ : α → α → Bool) (le₂ : β → β → Bool)
    (hCmp : ∀ a b, le₁ a b = le₂ (f a) (f b)) (c₁ c₂ k : Nat) (hk : 1 ≤ k)
    (hCost : c₁ + 16 ≤ k * (c₂ + 16)) (xs ys : List α) :
    (mergeRun le₁ c₁ xs ys).out.map f = (mergeRun le₂ c₂ (xs.map f) (ys.map f)).out ∧
      (mergeRun le₁ c₁ xs ys).steps ≤ k * (mergeRun le₂ c₂ (xs.map f) (ys.map f)).steps := by
  cases xs with
  | nil =>
    simp only [List.map_nil, mergeRun, true_and]
    omega
  | cons x xs =>
    cases ys with
    | nil =>
      simp only [List.map_cons, List.map_nil, mergeRun, true_and]
      omega
    | cons y ys =>
      simp only [List.map_cons, mergeRun, ← hCmp x y]
      by_cases h : le₁ x y = true
      · simp only [ite_eq_left h, List.map_cons]
        obtain ⟨hOut, hSteps⟩ := mergeRun_map_ref f le₁ le₂ hCmp c₁ c₂ k hk hCost xs (y :: ys)
        refine ⟨congrArg (f x :: ·) hOut, ?_⟩
        rw [Nat.mul_add]
        exact Nat.add_le_add hSteps hCost
      · simp only [ite_eq_right h, List.map_cons]
        obtain ⟨hOut, hSteps⟩ := mergeRun_map_ref f le₁ le₂ hCmp c₁ c₂ k hk hCost (x :: xs) ys
        refine ⟨congrArg (f y :: ·) hOut, ?_⟩
        rw [Nat.mul_add]
        exact Nat.add_le_add hSteps hCost
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

/-- Compare two implementations of the same stable merge sort, including their costs. -/
theorem sort_map_ref (f : α → β) (le₁ : α → α → Bool) (le₂ : β → β → Bool)
    (hCmp : ∀ a b, le₁ a b = le₂ (f a) (f b)) (c₁ c₂ k : Nat) (hk : 1 ≤ k)
    (hCost : c₁ + 16 ≤ k * (c₂ + 16)) (xs : List α) :
    (sort le₁ c₁ xs).out.map f = (sort le₂ c₂ (xs.map f)).out ∧
      (sort le₁ c₁ xs).steps ≤ k * (sort le₂ c₂ (xs.map f)).steps := by
  cases xs with
  | nil =>
    simp only [List.map_nil, sort, true_and]
    omega
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.map_cons, List.map_nil, sort, true_and]
      omega
    | cons y ys =>
      let input := x :: y :: ys
      let cut := (input.length + 1) / 2
      let left := sort le₁ c₁ (input.take cut)
      let right := sort le₁ c₁ (input.drop cut)
      let mappedL := sort le₂ c₂ ((input.take cut).map f)
      let mappedR := sort le₂ c₂ ((input.drop cut).map f)
      obtain ⟨hLeft, hLeftSteps⟩ := sort_map_ref f le₁ le₂ hCmp c₁ c₂ k hk hCost (input.take cut)
      obtain ⟨hRight, hRightSteps⟩ := sort_map_ref f le₁ le₂ hCmp c₁ c₂ k hk hCost (input.drop cut)
      change left.out.map f = mappedL.out at hLeft
      change right.out.map f = mappedR.out at hRight
      have hl : left.steps ≤ k * mappedL.steps := hLeftSteps
      have hr : right.steps ≤ k * mappedR.steps := hRightSteps
      obtain ⟨hMergeOut, hMergeSteps⟩ := mergeRun_map_ref f le₁ le₂ hCmp c₁ c₂ k hk hCost left.out right.out
      rw [hLeft, hRight] at hMergeOut hMergeSteps
      let fixed := (lengthRun input).steps + (splitRun input cut).steps
      have hSource : sort le₁ c₁ input = ⟨(mergeRun le₁ c₁ left.out right.out).out,
          fixed + left.steps + right.steps + (mergeRun le₁ c₁ left.out right.out).steps + 16⟩ := by
        change sort le₁ c₁ (x :: y :: ys) = _
        rw [sort]
        simp only [lengthRun_out, splitRun_out]
        rfl
      have hTarget : sort le₂ c₂ (input.map f) = ⟨(mergeRun le₂ c₂ mappedL.out mappedR.out).out,
          fixed + mappedL.steps + mappedR.steps + (mergeRun le₂ c₂ mappedL.out mappedR.out).steps + 16⟩ := by
        have hUnroll : sort le₂ c₂ (input.map f) =
            let len := lengthRun (input.map f)
            let split := splitRun (input.map f) ((len.out+1)/2)
            let l := sort le₂ c₂ split.out.1
            let r := sort le₂ c₂ split.out.2
            let m := mergeRun le₂ c₂ l.out r.out
            ⟨m.out, len.steps + split.steps + l.steps + r.steps + m.steps + 16⟩ := by
          change sort le₂ c₂ (f x :: f y :: ys.map f) = _
          rw [sort]
          rfl
        rw [hUnroll]
        simp only [lengthRun_map_run, splitRun_map_steps, lengthRun_out, splitRun_out,
          (list_map_slice f input _).1, (list_map_slice f input _).2]
        rfl
      change (sort le₁ c₁ input).out.map f = (sort le₂ c₂ (input.map f)).out ∧ _
      rw [hSource, hTarget]
      refine ⟨hMergeOut, ?_⟩
      have hFixed : fixed ≤ k * fixed := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right fixed hk
      change fixed + left.steps + right.steps + (mergeRun le₁ c₁ left.out right.out).steps + 16 ≤
        k * (fixed + mappedL.steps + mappedR.steps + (mergeRun le₂ c₂ mappedL.out mappedR.out).steps + 16)
      simp only [Nat.mul_add]
      omega
termination_by xs.length
decreasing_by
  all_goals simp_wf
  all_goals try simp only [cut, input, List.length_take, List.length_drop, List.length_cons, Nat.succ_eq_add_one]
  all_goals omega

end ConvexLean.Cost
