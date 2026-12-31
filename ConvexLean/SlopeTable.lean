import ConvexLean.ChainFamilies
import ConvexLean.RayRank
import ConvexLean.ScheduleCost

/-! Counted construction of the sorted array of distinct pair slopes. -/

namespace ConvexLean.SlopeTable

open Cost (Counted)
open CrossingBound (pairSlopes)

variable {n : ℕ}

private noncomputable def removeRepeats : List ℝ → Counted (List ℝ)
  | [] => ⟨[], 2⟩
  | [x] => ⟨[x], 4⟩
  | x :: y :: ys =>
    let suffix := removeRepeats (y :: ys)
    ⟨if x = y then suffix.out else x :: suffix.out, suffix.steps + 8⟩

private theorem removeRepeats_spec (xs : List ℝ) :
    (∀ x, x ∈ (removeRepeats xs).out ↔ x ∈ xs) ∧
    (xs.Pairwise (· ≤ ·) → (removeRepeats xs).out.Pairwise (· < ·)) ∧
    (removeRepeats xs).steps ≤ 8 * xs.length + 4 := by
  induction xs with
  | nil => simp [removeRepeats]
  | cons x xs ih =>
    cases xs with
    | nil => simp [removeRepeats]
    | cons y ys =>
      obtain ⟨hMem, hOrder, hCost⟩ := ih
      by_cases hEq : x = y
      · subst x
        simpa [removeRepeats, Nat.mul_succ] using
          (show (∀ a, a ∈ (removeRepeats (y :: ys)).out ↔ a ∈ y :: y :: ys) ∧
              ((y :: y :: ys).Pairwise (· ≤ ·) → (removeRepeats (y :: ys)).out.Pairwise (· < ·)) ∧
              (removeRepeats (y :: ys)).steps + 8 ≤ 8 * (y :: y :: ys).length + 4 from
            ⟨fun a => by simpa using hMem a,
              fun h => hOrder (List.pairwise_cons.mp h).2, by simp only [List.length_cons, Nat.mul_succ] at *; omega⟩)
      · simp only [removeRepeats, hEq, if_false]
        refine ⟨fun a => by simp only [List.mem_cons, hMem a], ?_, ?_⟩
        · intro h
          obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp h
          obtain ⟨hY, _⟩ := List.pairwise_cons.mp hTail
          have hXY := (hHead y List.mem_cons_self).lt_of_ne hEq
          refine List.pairwise_cons.mpr ⟨?_, hOrder hTail⟩
          intro a ha
          rcases List.mem_cons.mp ((hMem a).mp ha) with rfl | ha
          · exact hXY
          · exact hXY.trans_le (hY a ha)
        · simp only [List.length_cons, Nat.mul_succ] at *
          omega

private noncomputable def bySlope (x y : ℝ) : Bool := decide (x ≤ y)

private theorem sort_order (xs : List ℝ) : (Cost.sort bySlope 8 xs).out.Pairwise (· ≤ ·) := by
  refine (Cost.sort_pairwise bySlope 8 xs ?_ ?_).imp (fun h => of_decide_eq_true h)
  · intro a b c hab hbc
    exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · intro a b
    rcases le_total a b with h | h <;> simp [bySlope, h]

noncomputable def raw (P : Input n) : List ℝ :=
  (ScheduleCost.prepare P).out.blocks.flatten.map (Directions.edgeSlope P)

theorem raw_toFinset (P : Input n) : (raw P).toFinset = pairSlopes P := by
  classical
  have hP : (raw P).Perm ((Directions.allEdges n).map (Directions.edgeSlope P)) := by
    unfold raw
    rw [ScheduleCost.prepare_out]
    exact (Directions.schedule_flatten_perm P).map _
  ext x
  rw [List.mem_toFinset, hP.mem_iff, List.mem_map]
  simp [pairSlopes, Directions.mem_allEdges]

theorem raw_length (P : Input n) : (raw P).length = n * (n - 1) := by
  simp only [raw, ScheduleCost.prepare_out, List.length_map]
  exact (Directions.schedule_flatten_perm P).length_eq.trans (Directions.length_allEdges _)

noncomputable def run (P : Input n) : Counted (Array ℝ) :=
  let xs := raw P
  let sorted := Cost.sort bySlope 8 xs
  let unique := removeRepeats sorted.out
  ⟨unique.out.toArray, (ScheduleCost.prepare P).steps + 36 * xs.length + sorted.steps + unique.steps + 8⟩

theorem run_out (P : Input n) : (run P).out = RayRank.sortedMarks (pairSlopes P) := by
  classical
  let sorted := Cost.sort bySlope 8 (raw P)
  let us := (removeRepeats sorted.out).out
  have h := removeRepeats_spec sorted.out
  have hList : us.toFinset = pairSlopes P := by
    rw [← raw_toFinset]
    ext x
    simpa only [us, List.mem_toFinset, h.1 x] using (Cost.sort_perm bySlope 8 (raw P)).mem_iff
  have hStrict : us.Pairwise (· < ·) := h.2.1 (sort_order _)
  have hSorted := (List.toFinset_sort (α := ℝ) (· ≤ ·) (hStrict.imp fun ht => ht.ne)).mpr
    (hStrict.imp fun ht => ht.le)
  rw [hList] at hSorted
  exact congrArg List.toArray hSorted.symm

theorem run_steps (P : Input n) (b : ℕ) (hb : 0 < b) (hLog : 2 * n ≤ 2 ^ b) :
    (run P).steps ≤ 1500 * ((n + 1) ^ 2 * b) := by
  let m := (raw P).length
  let sorted := Cost.sort bySlope 8 (raw P)
  have hNs : n ≤ 2 ^ b := by omega
  have hM : m ≤ n * n := by
    rw [show m = n * (n - 1) from raw_length P]
    exact Nat.mul_le_mul_left n (by omega)
  have hExp : m ≤ 2 ^ (2 * b) := by
    rw [Nat.mul_comm 2 b, Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
    exact hM.trans (Nat.mul_le_mul hNs hNs)
  let cap := (n + 1) ^ 2
  have hc : max 1 m ≤ cap := by
    apply Nat.max_le.mpr
    exact ⟨Nat.pow_pos (by omega), hM.trans (by
      change n * n ≤ (n + 1) ^ 2
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega))⟩
  have hSort : sorted.steps ≤ 312 * (cap * b) := by
    apply (Cost.sort_steps_pow bySlope 8 (2 * b) (raw P) hExp).trans
    calc
      _ ≤ (104 * (3 * b)) * cap := Nat.mul_le_mul (Nat.mul_le_mul_left 104 (by omega)) hc
      _ = _ := by ring
  have hUnique := (removeRepeats_spec sorted.out).2.2
  rw [show sorted.out.length = m from (Cost.sort_perm bySlope 8 (raw P)).length_eq] at hUnique
  have hCap : cap ≤ cap * b := Nat.le_mul_of_pos_right _ hb
  have hRaw : m ≤ cap * b := (Nat.le_max_right 1 m).trans (hc.trans hCap)
  have hOne : 1 ≤ cap * b := (Nat.le_max_left 1 m).trans (hc.trans hCap)
  have hPrep := ScheduleCost.prepare_steps_square_log P b hb hLog
  change (ScheduleCost.prepare P).steps ≤ 1100 * (cap * b) at hPrep
  change (ScheduleCost.prepare P).steps + 36 * m + sorted.steps + (removeRepeats sorted.out).steps + 8 ≤
    1500 * (cap * b)
  omega

end ConvexLean.SlopeTable
