import ConvexLean.CellGroupCharge
import ConvexLean.CutBuckets

/-! Linear preparation for stable cut-query grouping. -/

namespace ConvexLean.RayGroups

open Cost (Counted)

structure GroupShape where
  width : ℕ
  offset : ℕ
  deriving DecidableEq

def shape (height reach : ℕ) : GroupShape :=
  ⟨2 ^ reach.log2, 2 ^ (height - reach.log2) - 1⟩

def liftShape (g : GroupShape) : GroupShape := ⟨g.width, 2 * g.offset + 1⟩

def table : ℕ → Counted (Array GroupShape)
  | 0 => ⟨#[⟨1, 0⟩], 6⟩
  | h + 1 =>
    let previous := table h
    let side := previous.out.size
    ⟨previous.out.map liftShape ++ Array.replicate side ⟨side, 1⟩,
      previous.steps + 30 * side + 10⟩

theorem table_size (h : ℕ) : (table h).out.size = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [table, ih, Nat.pow_succ, Nat.mul_two]

theorem table_steps (h : ℕ) : (table h).steps ≤ 40 * 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    simp only [table, table_size, Nat.pow_succ, Nat.mul_two]
    have hPos : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
    omega

theorem table_get (h d : ℕ) (hd : d < 2 ^ h) :
    (table h).out[d]'(by rw [table_size]; exact hd) = shape h d := by
  induction h with
  | zero =>
    have he : d = 0 := by change d < 1 at hd; omega
    subst d
    rfl
  | succ h ih =>
    by_cases hLower : d < 2 ^ h
    · have hLog : d.log2 ≤ h := by
        by_cases hZero : d = 0
        · simp [hZero]
        · exact ((Nat.log2_lt hZero).mpr hLower).le
      have hDiff : h + 1 - d.log2 = (h - d.log2) + 1 := by omega
      have hPos : 0 < (2 : ℕ) ^ (h - d.log2) := Nat.pow_pos (by decide)
      simp only [table]
      rw [Array.getElem_append_left (by simpa [table_size] using hLower), Array.getElem_map, ih hLower]
      unfold shape liftShape
      rw [hDiff, Nat.pow_succ, Nat.mul_two]
      congr 1
      change 2 * (2 ^ (h - d.log2) - 1) + 1 = 2 ^ (h - d.log2) + 2 ^ (h - d.log2) - 1
      omega
    · have hdPos : d ≠ 0 := by
        intro he
        rw [he] at hLower
        exact hLower (Nat.pow_pos (by decide))
      have hLog : d.log2 = h := by
        refine le_antisymm ?_ ((Nat.le_log2 hdPos).mpr (Nat.le_of_not_gt hLower))
        exact Nat.le_of_lt_succ ((Nat.log2_lt hdPos).mpr hd)
      simp only [table]
      rw [Array.getElem_append_right (by simpa [table_size] using Nat.le_of_not_gt hLower),
        Array.getElem_replicate, table_size]
      simp [shape, hLog]

def lookup (reach : ℕ) (logTable : Array GroupShape) : GroupShape :=
  if reach = logTable.size then ⟨logTable.size, 0⟩ else logTable.getD reach ⟨1, 0⟩

theorem lookup_correct {h d : ℕ} (hd : d ≤ 2 ^ h) :
    lookup d (table h).out = shape h d := by
  rcases hd.eq_or_lt with he | hd
  · subst d
    simp [lookup, shape, table_size]
  · have hLt : d < (table h).out.size := by simpa [table_size] using hd
    rw [lookup, ite_eq_right hLt.ne, ← Array.getElem_eq_getD (h := hLt)]
    exact table_get h d hd

def groupId (g : GroupShape) (position : ℕ) : ℕ :=
  g.offset + position / g.width

private theorem class_band {h reach position : ℕ} (hr : 0 < reach) (hReach : reach ≤ 2 ^ h) (hX : position < 2 ^ h) :
    2 ^ (h - reach.log2) ≤ groupId (shape h reach) position + 1 ∧
      groupId (shape h reach) position + 1 < 2 ^ (h - reach.log2 + 1) := by
  have hLog : reach.log2 ≤ h :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((Nat.log2_self_le hr.ne').trans hReach)
  have he : h - reach.log2 + reach.log2 = h := Nat.sub_add_cancel hLog
  have hB : position / 2 ^ reach.log2 < 2 ^ (h - reach.log2) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rwa [← Nat.pow_add, he]
  have hPos : 0 < (2 : ℕ) ^ (h - reach.log2) := Nat.pow_pos (by decide)
  change 2 ^ (h - reach.log2) ≤ (2 ^ (h - reach.log2) - 1 + position / 2 ^ reach.log2) + 1 ∧
    (2 ^ (h - reach.log2) - 1 + position / 2 ^ reach.log2) + 1 < 2 ^ (h - reach.log2 + 1)
  have hEq : 2 ^ (h - reach.log2) - 1 + position / 2 ^ reach.log2 + 1 =
      2 ^ (h - reach.log2) + position / 2 ^ reach.log2 := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel hPos]
  rw [hEq, Nat.pow_succ', Nat.two_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hB _⟩

theorem groupId_range {h reach position : ℕ} (hr : 0 < reach) (hReach : reach ≤ 2 ^ h) (hX : position < 2 ^ h) :
    groupId (shape h reach) position < 2 * 2 ^ h := by
  have hBand := (class_band hr hReach hX).2
  rw [Nat.pow_succ'] at hBand
  have hB : 2 ^ (h - reach.log2) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  omega

theorem groupId_class {h reach position : ℕ} (hr : 0 < reach) (hReach : reach ≤ 2 ^ h) (hX : position < 2 ^ h) :
    (groupId (shape h reach) position + 1).log2 = h - reach.log2 := by
  obtain ⟨hLow, hHigh⟩ := class_band hr hReach hX
  have hPos : groupId (shape h reach) position + 1 ≠ 0 := by omega
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hPos).mpr hHigh)) ((Nat.le_log2 hPos).mpr hLow)

theorem groupId_same {h r s x y : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hR : r ≤ 2 ^ h) (hS : s ≤ 2 ^ h) (hx : x < 2 ^ h) (hy : y < 2 ^ h)
    (he : groupId (shape h r) x = groupId (shape h s) y) :
    h - r.log2 = h - s.log2 ∧ x / 2 ^ r.log2 = y / 2 ^ s.log2 := by
  obtain ⟨hLowX, hHiX⟩ := class_band hr hR hx
  obtain ⟨hLowY, hHiY⟩ := class_band hs hS hy
  rw [he] at hLowX hHiX
  have hClass : h - r.log2 = h - s.log2 := by
    rcases lt_trichotomy (h - r.log2) (h - s.log2) with hLt | hEq | hGt
    · have hPow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hLt)
      exact ((hHiX.trans_le hPow).not_ge hLowY).elim
    · exact hEq
    · have hPow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt hGt)
      exact ((hHiY.trans_le hPow).not_ge hLowX).elim
  change 2 ^ (h - r.log2) - 1 + x / 2 ^ r.log2 = 2 ^ (h - s.log2) - 1 + y / 2 ^ s.log2 at he
  rw [hClass] at he
  exact ⟨hClass, Nat.add_left_cancel he⟩

def groupRows {A : Type*} (logTable : Array GroupShape) (position reach : A → ℕ) (xs : List A) :
    Counted (Array (List A)) :=
  let groups := CutSchedule.bucket (2 * logTable.size)
    (fun row => groupId (lookup (reach row) logTable) (position row)) xs
  ⟨groups.out, groups.steps + 24 * xs.length⟩

theorem groupRows_steps {A : Type*} (logTable : Array GroupShape) (position reach : A → ℕ) (xs : List A) :
    (groupRows logTable position reach xs).steps = 36 * xs.length + 8 * logTable.size + 4 := by
  simp only [groupRows, CutSchedule.bucket, CutSchedule.scatter_steps]
  omega

theorem groupRows_lookup {A : Type*} (h : ℕ) (position reach : A → ℕ) (xs : List A) {i : ℕ}
    (hi : i < 2 * 2 ^ h) (hReach : ∀ row ∈ xs, reach row ≤ 2 ^ h) :
    (groupRows (table h).out position reach xs).out.getD i [] =
      xs.filter (fun row => decide (groupId (shape h (reach row)) (position row) = i)) := by
  change (CutSchedule.bucket (2 * (table h).out.size) _ xs).out.getD i [] = _
  rw [table_size, CutSchedule.bucket_get _ _ _ hi]
  apply List.filter_congr
  intro row hr
  rw [lookup_correct (hReach row hr)]

end ConvexLean.RayGroups
