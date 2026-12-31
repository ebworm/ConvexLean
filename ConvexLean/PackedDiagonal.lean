import ConvexLean.PackedCounts
import ConvexLean.PackedDivision
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Recovery of the diagonal count block in Lemma 8.3. Counts belonging to
different pairs of cut indices can share a block. The middle block contains
exactly the pairs with equal indices. -/

namespace ConvexLean.PackedCounts

open scoped BigOperators

theorem pack_eq_sum (base width : Nat) (digits : Nat → Nat) :
    pack base digits width = ∑ i ∈ Finset.range width, base ^ i * digits i := by
  induction width with
  | zero => simp [pack]
  | succ width ih =>
    rw [pack_snoc, Finset.sum_range_succ, ih]

theorem pack_single (base width slot value : Nat) (hslot : slot < width) :
    pack base (fun i => if i = slot then value else 0) width = base ^ slot * value := by
  rw [pack_eq_sum, Finset.sum_eq_single slot]
  · simp
  · intro i _ hne
    simp [hne]
  · exact fun h => (h (Finset.mem_range.mpr hslot)).elim

private theorem pack_sum {α : Type} (base width : Nat) (s : Finset α) (digits : α → Nat → Nat) :
    pack base (fun i => ∑ a ∈ s, digits a i) width = ∑ a ∈ s, pack base (digits a) width := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack_eq_sum]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, pack_add, ih]

abbrev Counts := Nat → Nat → Nat → Nat

def blockIndex (marks i j : Nat) : Nat := marks - 1 + i - j

theorem blockIndex_lt {marks i j : Nat} (hi : i < marks) :
    blockIndex marks i j < 2 * marks - 1 := by
  unfold blockIndex
  omega

theorem blockIndex_center_iff {marks i j : Nat} (hj : j < marks) :
    blockIndex marks i j = marks - 1 ↔ i = j := by
  unfold blockIndex
  omega

theorem blockIndex_injective_right {marks i j j' : Nat}
    (hj : j < marks) (hj' : j' < marks)
    (he : blockIndex marks i j = blockIndex marks i j') : j = j' := by
  unfold blockIndex at he
  omega

def blockCount (marks : Nat) (counts : Counts) (block length : Nat) : Nat :=
  ∑ i ∈ Finset.range marks, ∑ j ∈ Finset.range marks,
    if blockIndex marks i j = block then counts i j length else 0

def diagonalCount (marks : Nat) (counts : Counts) (length : Nat) : Nat :=
  ∑ i ∈ Finset.range marks, counts i i length

theorem blockCount_center (marks : Nat) (counts : Counts) (length : Nat) :
    blockCount marks counts (marks - 1) length = diagonalCount marks counts length := by
  unfold blockCount diagonalCount
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [blockIndex_center_iff (Finset.mem_range.mp hi)]
  · intro j hj hji
    simp [blockIndex_center_iff (Finset.mem_range.mp hj), hji.symm]
  · exact fun h => (h hi).elim

/-- At a fixed block and length, for each start there is at most one possible
    ending mark. A per-pair bound therefore accumulates only `marks` times. -/
theorem blockCount_le (marks block length budget : Nat) (counts : Counts)
    (hcounts : ∀ i < marks, ∀ j < marks, counts i j length ≤ budget) :
    blockCount marks counts block length ≤ marks * budget := by
  unfold blockCount
  calc
    _ ≤ ∑ _i ∈ Finset.range marks, budget := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : ∃ j ∈ Finset.range marks, blockIndex marks i j = block
      · obtain ⟨j, hj, he⟩ := h
        rw [Finset.sum_eq_single j]
        · simpa [he] using hcounts i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
        · intro j' hj' hne
          have hnot : blockIndex marks i j' ≠ block := fun he' => hne
            (blockIndex_injective_right (Finset.mem_range.mp hj') (Finset.mem_range.mp hj) (he'.trans he.symm))
          exact ite_eq_right hnot
        · exact fun hn => (hn hj).elim
      · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (fun he => h ⟨j, hj, he⟩)]
        exact Nat.zero_le _
    _ = marks * budget := by simp

def packedAccumulator (base marks width : Nat) (counts : Counts) : Nat :=
  pack (base ^ width) (fun k => pack base (blockCount marks counts k) width) (2 * marks - 1)

/-- The packed accumulator equals the weighted sum over all pairs of marks,
    grouping the length powers of each pair into a single base-radix lane. -/
theorem packedAccumulator_eq_weighted_sum (base marks width : Nat) (counts : Counts) :
    packedAccumulator base marks width counts =
      ∑ i ∈ Finset.range marks, ∑ j ∈ Finset.range marks,
        (base ^ width) ^ blockIndex marks i j * pack base (counts i j) width := by
  unfold packedAccumulator blockCount
  simp_rw [pack_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j _
  have hp (k : Nat) :
      pack base (fun length => if blockIndex marks i j = k then counts i j length else 0) width =
        if k = blockIndex marks i j then pack base (counts i j) width else 0 := by
    by_cases he : k = blockIndex marks i j
    · simp [he]
    · have he' : blockIndex marks i j ≠ k := fun hk => he hk.symm
      simp [he, he', pack_eq_sum]
  simp_rw [hp]
  exact pack_single _ _ _ _ (blockIndex_lt (Finset.mem_range.mp hi))

/-- The second copy of a cut reads one column of the count matrix. -/
def readColumn (j : Nat) (counts : Counts) (column : Nat → Nat → Nat) : Counts :=
  fun i k length => counts i k length + if k = j then column i length else 0

theorem packedAccumulator_read (base marks width j : Nat) (counts : Counts)
    (column : Nat → Nat → Nat) (hj : j < marks) :
    packedAccumulator base marks width (readColumn j counts column) =
      packedAccumulator base marks width counts +
        (base ^ width) ^ (marks - 1 - j) *
          pack (base ^ width) (fun i => pack base (column i) width) marks := by
  let radix := base ^ width
  have hrow (i k : Nat) : pack base (readColumn j counts column i k) width =
      pack base (counts i k) width + if k = j then pack base (column i) width else 0 := by
    by_cases hk : k = j
    · have he : readColumn j counts column i k = fun length => counts i k length + column i length := by
        funext length
        simp [readColumn, hk]
      rw [he, pack_add, ite_eq_left hk]
    · have he : readColumn j counts column i k = counts i k := by
        funext length
        simp [readColumn, hk]
      rw [he, ite_eq_right hk, Nat.add_zero]
  simp only [packedAccumulator_eq_weighted_sum, hrow, Nat.mul_add, Finset.sum_add_distrib]
  congr 1
  have hs (i : Nat) :
      (∑ k ∈ Finset.range marks, radix ^ blockIndex marks i k *
        (if k = j then pack base (column i) width else 0)) =
        radix ^ (marks - 1 - j) * (radix ^ i * pack base (column i) width) := by
    rw [Finset.sum_eq_single j]
    · have he : blockIndex marks i j = (marks - 1 - j) + i := by
        unfold blockIndex
        omega
      simp only [he, ite_true, pow_add, mul_assoc]
    · intro k _ hk
      simp [hk]
    · exact fun h => (h (Finset.mem_range.mpr hj)).elim
  change (∑ i ∈ Finset.range marks, ∑ k ∈ Finset.range marks,
      radix ^ blockIndex marks i k * (if k = j then pack base (column i) width else 0)) =
    radix ^ (marks - 1 - j) * pack radix (fun i => pack base (column i) width) marks
  simp_rw [hs]
  rw [pack_eq_sum radix, Finset.mul_sum]

def DigitsFit (base marks width : Nat) (counts : Counts) : Prop :=
  ∀ k < 2 * marks - 1, ∀ length < width, blockCount marks counts k length < base

theorem digitsFit_of_walk_bound (n U bits marks : Nat) (counts : Counts)
    (hmarks : marks ≤ n ^ 3) (hbits : 0 < bits) (hn : 2 * n ≤ 2 ^ bits)
    (hcounts : ∀ i < marks, ∀ j < marks, ∀ length < 4 * U + 1,
      counts i j length ≤ (2 * n) ^ (4 * U)) :
    DigitsFit (2 ^ (16 * (U + 1) * bits)) marks (4 * U + 1) counts := by
  intro k _ length hl
  exact Nat.lt_of_le_of_lt
    (blockCount_le marks k length _ counts (fun i hi j hj => hcounts i hi j hj length hl))
    (walk_bound_lt_radix n marks U bits hmarks hbits hn)

theorem packedAccumulator_lt (base marks width : Nat) (counts : Counts)
    (h : DigitsFit base marks width counts) :
    packedAccumulator base marks width counts < (base ^ width) ^ (2 * marks - 1) := by
  apply pack_lt_pow
  intro k hk
  exact pack_lt_pow base width _ (h k hk)

/-- The paper takes the remainder modulo `X^marks` followed by a quotient
    by `X^(marks-1)`. The resulting base-`B` word contains the diagonal counts. -/
theorem packedAccumulator_diagonal (base marks width : Nat) (counts : Counts)
    (hb : 0 < base) (hm : 0 < marks) (h : DigitsFit base marks width counts) :
    (packedAccumulator base marks width counts % (base ^ width) ^ marks) /
        (base ^ width) ^ (marks - 1) =
      pack base (diagonalCount marks counts) width := by
  let radix := base ^ width
  let blocks := fun k => pack base (blockCount marks counts k) width
  have hblocks (k : Nat) (hk : k < 2 * marks - 1) : blocks k < radix :=
    pack_lt_pow base width _ (h k hk)
  have hmod : pack radix blocks (2 * marks - 1) % radix ^ marks = pack radix blocks marks := by
    rw [show 2 * marks - 1 = marks + (marks - 1) by omega]
    exact pack_mod_prefix radix marks (marks - 1) blocks (fun k hk => hblocks k (by omega))
  have hdiv : pack radix blocks marks / radix ^ (marks - 1) = blocks (marks - 1) := by
    have hnum : pack radix blocks marks = pack radix blocks ((marks - 1) + 1) :=
      congrArg (pack radix blocks) (by omega)
    rw [hnum]
    rw [pack_div_prefix radix (marks - 1) 1 blocks (Nat.pow_pos hb)
      (fun k hk => hblocks k (by omega))]
    simp [pack]
  change (pack radix blocks (2 * marks - 1) % radix ^ marks) / radix ^ (marks - 1) = _
  rw [hmod, hdiv]
  apply pack_congr
  intro length _
  exact blockCount_center marks counts length

/-- Recover the middle block using exact real operations. Taking
    `base = 2 ^ bits` gives an explicit bound for both doubling loops. -/
theorem fieldMiddle_diagonal (bits marks width : Nat) (counts : Counts)
    (hm : 0 < marks) (h : DigitsFit (2 ^ bits) marks width counts) :
    let base := 2 ^ bits
    let radix := base ^ width
    let packed := packedAccumulator base marks width counts
    fieldMiddle (bits * width * (2 * marks - 1)) packed
        ((radix ^ marks : Nat) : ℝ) ((radix ^ (marks - 1) : Nat) : ℝ) =
      (pack base (diagonalCount marks counts) width : Nat) := by
  dsimp only
  have hb : 0 < 2 ^ bits := Nat.pow_pos (by decide)
  have hx : 0 < (2 ^ bits) ^ width := Nat.pow_pos hb
  have he : ((2 ^ bits) ^ width) ^ (2 * marks - 1) =
      2 ^ (bits * width * (2 * marks - 1)) := by rw [Nat.pow_mul, Nat.pow_mul]
  have hbound := packedAccumulator_lt (2 ^ bits) marks width counts h
  rw [he] at hbound
  rw [fieldMiddle_nat_spec _ _ _ _ (Nat.pow_pos hx) (Nat.pow_pos hx) hbound]
  rw [packedAccumulator_diagonal _ _ _ _ hb hm h]

end ConvexLean.PackedCounts
