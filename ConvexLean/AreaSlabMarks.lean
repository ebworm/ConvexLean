import ConvexLean.AreaCellEnvelope

/-! Make a counted partition from the two sets of envelope change marks.
Adjacent positive-length slabs cover the full interval and contain no mark
in their open interiors. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

private def adjacentSlabs : List ℝ → Counted (List (ℝ × ℝ))
  | a :: b :: tail =>
    let rest := adjacentSlabs (b :: tail)
    ⟨if a < b then (a, b) :: rest.out else rest.out, rest.steps + 12⟩
  | _ => ⟨[], 4⟩

private theorem adjacentSlabs_budget (xs : List ℝ) :
    (adjacentSlabs xs).out.length ≤ xs.length ∧ (adjacentSlabs xs).steps ≤ 12 * xs.length + 4 := by
  induction xs with
  | nil => simp [adjacentSlabs]
  | cons a tail ih =>
    cases tail with
    | nil => simp [adjacentSlabs]
    | cons b tail =>
      simp only [List.length_cons] at ih
      by_cases h : a < b <;> simp only [adjacentSlabs, h, ite_true, ite_false, List.length_cons] <;> omega

private theorem adjacentSlabs_position (xs : List ℝ) (hSorted : xs.Pairwise (· ≤ ·)) :
    ∀ slab ∈ (adjacentSlabs xs).out, slab.1 < slab.2 ∧ slab.1 ∈ xs ∧ slab.2 ∈ xs ∧
      ∀ t ∈ xs, t ≤ slab.1 ∨ slab.2 ≤ t := by
  induction xs with
  | nil => simp [adjacentSlabs]
  | cons a tail ih =>
    cases tail with
    | nil => simp [adjacentSlabs]
    | cons b tail =>
      obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hSorted
      have keep (ab : ℝ × ℝ) (h : ab ∈ (adjacentSlabs (b :: tail)).out) :
          ab.1 < ab.2 ∧ ab.1 ∈ a :: b :: tail ∧ ab.2 ∈ a :: b :: tail ∧
            ∀ t ∈ a :: b :: tail, t ≤ ab.1 ∨ ab.2 ≤ t := by
        obtain ⟨hAB, hLeft, hRight, hGap⟩ := ih hTail ab h
        refine ⟨hAB, List.mem_cons_of_mem _ hLeft, List.mem_cons_of_mem _ hRight, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inl (hFirst _ hLeft)
        · exact hGap t ht
      intro slab hSlab
      by_cases hAB : a < b
      · simp only [adjacentSlabs, ite_eq_left hAB, List.mem_cons] at hSlab
        rcases hSlab with rfl | hSlab
        · refine ⟨hAB, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact Or.inl le_rfl
          · rcases List.mem_cons.mp ht with rfl | ht
            · exact Or.inr le_rfl
            · exact Or.inr ((List.pairwise_cons.mp hTail).1 t ht)
        · exact keep slab hSlab
      · exact keep slab (by simpa only [adjacentSlabs, ite_eq_right hAB] using hSlab)

private theorem adjacentSlabs_separated (xs : List ℝ) (hSorted : xs.Pairwise (· ≤ ·)) :
    (adjacentSlabs xs).out.Pairwise (fun a b => a.2 ≤ b.1) := by
  induction xs with
  | nil => simp [adjacentSlabs]
  | cons a tail ih =>
    cases tail with
    | nil => simp [adjacentSlabs]
    | cons b tail =>
      have hTail := (List.pairwise_cons.mp hSorted).2
      by_cases h : a < b
      · simp only [adjacentSlabs, ite_eq_left h, List.pairwise_cons]
        refine ⟨?_, ih hTail⟩
        intro slab hSlab
        have hMem := (adjacentSlabs_position (b :: tail) hTail slab hSlab).2.1
        rcases List.mem_cons.mp hMem with he | he
        · exact le_of_eq he.symm
        · exact (List.pairwise_cons.mp hTail).1 _ he
      · simpa only [adjacentSlabs, ite_eq_right h] using ih hTail

private theorem adjacentSlabs_cover (xs : List ℝ) (hSorted : xs.Pairwise (· ≤ ·)) :
    ∀ lo ∈ xs, ∀ hi ∈ xs, lo < hi → ∀ x ∈ Set.Icc lo hi,
      ∃ slab ∈ (adjacentSlabs xs).out, x ∈ Set.Icc slab.1 slab.2 := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b tail =>
      obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hSorted
      intro lo hLo hi hHi hRange x hX
      have haLo : a ≤ lo := by
        rcases List.mem_cons.mp hLo with rfl | hLo
        · exact le_rfl
        · exact hFirst _ hLo
      have hax := haLo.trans hX.1
      have hAb := hFirst b List.mem_cons_self
      have stay (hx : b ≤ x) (hBr : b < hi) :
          ∃ slab ∈ (adjacentSlabs (a :: b :: tail)).out, x ∈ Set.Icc slab.1 slab.2 := by
        have hHiTail : hi ∈ b :: tail := by
          rcases List.mem_cons.mp hHi with he | he
          · exact (hBr.not_ge (he.symm ▸ hAb)).elim
          · exact he
        obtain ⟨slab, hSlab, hIn⟩ := ih hTail b List.mem_cons_self hi hHiTail hBr x ⟨hx, hX.2⟩
        refine ⟨slab, ?_, hIn⟩
        by_cases hab : a < b
        · simp only [adjacentSlabs, ite_eq_left hab]
          exact List.mem_cons_of_mem _ hSlab
        · simpa only [adjacentSlabs, ite_eq_right hab] using hSlab
      by_cases hx : x ≤ b
      · by_cases hab : a < b
        · exact ⟨(a,b), by simp [adjacentSlabs, hab], hax, hx⟩
        · have hEq : a = b := hAb.antisymm (le_of_not_gt hab)
          exact stay (hEq ▸ hax) (hEq ▸ haLo.trans_lt hRange)
      · exact stay (lt_of_not_ge hx).le ((lt_of_not_ge hx).trans_le hX.2)

private def markLE (a b : ℝ) : Bool := decide (a ≤ b)

private def retainedMarks (marks : List ℝ) (lo hi : ℝ) : List ℝ :=
  lo :: hi :: marks.filter (fun x => decide (lo ≤ x ∧ x ≤ hi))

def prepareSlabMarks (marks : List ℝ) (lo hi : ℝ) : Counted (List (ℝ × ℝ)) :=
  let sorted := Cost.sort markLE 8 (retainedMarks marks lo hi)
  let slabs := adjacentSlabs sorted.out
  ⟨slabs.out, 12 * marks.length + sorted.steps + slabs.steps + 12⟩

private theorem retainedMarks_length (marks : List ℝ) (lo hi : ℝ) :
    (retainedMarks marks lo hi).length ≤ marks.length + 2 := by
  simp only [retainedMarks, List.length_cons]
  have h := List.length_filter_le (fun x => decide (lo ≤ x ∧ x ≤ hi)) marks
  omega

theorem prepareSlabMarks_size (marks : List ℝ) (lo hi : ℝ) :
    (prepareSlabMarks marks lo hi).out.length ≤ marks.length + 2 := by
  let rows := retainedMarks marks lo hi
  let sorted := Cost.sort markLE 8 rows
  have hLength : sorted.out.length = rows.length := (Cost.sort_perm markLE 8 rows).length_eq
  exact (adjacentSlabs_budget sorted.out).1.trans (hLength.trans_le (retainedMarks_length marks lo hi))

theorem prepareSlabMarks_steps (marks : List ℝ) (lo hi : ℝ) :
    (prepareSlabMarks marks lo hi).steps ≤ 128 * ((marks.length + 3) * ((marks.length + 2).log2 + 2)) + 16 := by
  let rows := retainedMarks marks lo hi
  let sorted := Cost.sort markLE 8 rows
  let capacity := (marks.length + 3) * ((marks.length + 2).log2 + 2)
  have hLength : sorted.out.length = rows.length := (Cost.sort_perm markLE 8 rows).length_eq
  have hBound : rows.length ≤ marks.length + 2 := retainedMarks_length marks lo hi
  have hPos : 0 < rows.length := by simp [rows, retainedMarks]
  have hLog : rows.length.log2 ≤ (marks.length + 2).log2 :=
    (Nat.le_log2 (by omega : marks.length + 2 ≠ 0)).mpr ((Nat.log2_self_le hPos.ne').trans hBound)
  have hCap : (rows.length.log2 + 2) * max 1 rows.length ≤ capacity := by
    change (rows.length.log2 + 2) * max 1 rows.length ≤ (marks.length + 3) * ((marks.length + 2).log2 + 2)
    rw [Nat.mul_comm (marks.length + 3)]
    exact Nat.mul_le_mul (Nat.add_le_add_right hLog 2) (Nat.max_le.mpr ⟨by omega, hBound.trans (Nat.le_succ _)⟩)
  have hSort : sorted.steps ≤ 104 * capacity := (Cost.sort_steps_log markLE 8 rows).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hCap)
  have hSlabs := (adjacentSlabs_budget sorted.out).2
  rw [hLength] at hSlabs
  have hEnough : marks.length + 3 ≤ capacity := Nat.le_mul_of_pos_right _ (by omega)
  change 12 * marks.length + sorted.steps + (adjacentSlabs sorted.out).steps + 12 ≤ 128 * capacity + 16
  omega

theorem prepareSlabMarks_correct (marks : List ℝ) {lo hi : ℝ} (hRange : lo < hi) :
    (∀ ab ∈ (prepareSlabMarks marks lo hi).out, lo ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ hi ∧
      ∀ t ∈ marks, t ≤ ab.1 ∨ ab.2 ≤ t) ∧
    (∀ x ∈ Set.Icc lo hi, ∃ ab ∈ (prepareSlabMarks marks lo hi).out, x ∈ Set.Icc ab.1 ab.2) := by
  let rows := retainedMarks marks lo hi
  let sorted := Cost.sort markLE 8 rows
  have hPerm : sorted.out.Perm rows := Cost.sort_perm markLE 8 rows
  have hSorted : sorted.out.Pairwise (· ≤ ·) := by
    apply (Cost.sort_pairwise markLE 8 rows ?_ ?_).imp
    · simp [markLE]
    · intro a b c ha hb
      exact decide_eq_true (le_trans (of_decide_eq_true ha) (of_decide_eq_true hb) : a ≤ c)
    · intro a b
      rcases le_total a b with h | h <;> simp [markLE, h]
  have hWithin : ∀ t ∈ sorted.out, lo ≤ t ∧ t ≤ hi := by
    intro t ht
    have h := hPerm.mem_iff.mp ht
    simp only [rows, retainedMarks, List.mem_cons, List.mem_filter, decide_eq_true_eq] at h
    rcases h with rfl | rfl | ⟨_, h⟩
    · exact ⟨le_rfl, hRange.le⟩
    · exact ⟨hRange.le, le_rfl⟩
    · exact h
  constructor
  · intro ab hAB
    obtain ⟨hLt, hL, hR, hG⟩ := adjacentSlabs_position sorted.out hSorted ab hAB
    refine ⟨(hWithin _ hL).1, hLt, (hWithin _ hR).2, ?_⟩
    intro t ht
    by_cases hLo : lo ≤ t
    · by_cases hHi : t ≤ hi
      · exact hG t (hPerm.mem_iff.mpr (by simp [rows, retainedMarks, ht, hLo, hHi]))
      · exact Or.inr ((hWithin _ hR).2.trans (le_of_not_ge hHi))
    · exact Or.inl ((le_of_not_ge hLo).trans (hWithin _ hL).1)
  · exact adjacentSlabs_cover sorted.out hSorted lo (hPerm.mem_iff.mpr (by simp [rows, retainedMarks]))
      hi (hPerm.mem_iff.mpr (by simp [rows, retainedMarks])) hRange

theorem prepareSlabMarks_separated (marks : List ℝ) (lo hi : ℝ) :
    (prepareSlabMarks marks lo hi).out.Pairwise (fun a b => a.2 ≤ b.1) := by
  let rows := retainedMarks marks lo hi
  let sorted := Cost.sort markLE 8 rows
  apply adjacentSlabs_separated
  apply (Cost.sort_pairwise markLE 8 rows ?_ ?_).imp
  · simp [markLE]
  · intro a b c ha hb
    exact decide_eq_true (le_trans (of_decide_eq_true ha) (of_decide_eq_true hb) : a ≤ c)
  · intro a b
    rcases le_total a b with h | h <;> simp [markLE, h]

end ConvexLean.AreaEnvelope
