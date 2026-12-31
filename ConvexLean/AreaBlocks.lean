import ConvexLean.AreaEnvelope

/-! Canonical dyadic ranges used to batch the weighted area connections. -/

namespace ConvexLean.AreaBlocks

open Cost (Counted)

structure Block where
  base : Nat
  height : Nat
  deriving DecidableEq

def Block.endAt (b : Block) : Nat := b.base + 2 ^ b.height

def Block.Holds (b : Block) (x : Nat) : Prop := b.base ≤ x ∧ x < b.endAt

abbrev Inside (lo hi base height : Nat) : Prop := lo ≤ base ∧ base + 2 ^ height ≤ hi

abbrev Outside (lo hi base height : Nat) : Prop := hi ≤ base ∨ base + 2 ^ height ≤ lo ∨ hi ≤ lo

def pieces (lo hi base : Nat) : Nat → List Block
  | 0 => if Inside lo hi base 0 then [⟨base, 0⟩] else []
  | h + 1 =>
    if Outside lo hi base (h + 1) then []
    else if Inside lo hi base (h + 1) then [⟨base, h + 1⟩]
    else pieces lo hi base h ++ pieces lo hi (base + 2 ^ h) h

def emit (lo hi base : Nat) : Nat → List Block → Counted (List Block)
  | 0, tail => ⟨if Inside lo hi base 0 then ⟨base, 0⟩ :: tail else tail, 16⟩
  | h + 1, tail =>
    if Outside lo hi base (h + 1) then ⟨tail, 16⟩
    else if Inside lo hi base (h + 1) then ⟨⟨base, h + 1⟩ :: tail, 16⟩
    else
      let right := emit lo hi (base + 2 ^ h) h tail
      let left := emit lo hi base h right.out
      ⟨left.out, left.steps + right.steps + 16⟩

theorem emit_out (lo hi base h : Nat) (tail : List Block) :
    (emit lo hi base h tail).out = pieces lo hi base h ++ tail := by
  induction h generalizing base tail with
  | zero =>
    by_cases h : Inside lo hi base 0
    · simp only [emit, pieces, ite_eq_left h, List.singleton_append]
    · simp only [emit, pieces, ite_eq_right h, List.nil_append]
  | succ h ih =>
    by_cases hO : Outside lo hi base (h + 1)
    · simp only [emit, pieces, ite_eq_left hO, List.nil_append]
    by_cases hI : Inside lo hi base (h + 1)
    · simp only [emit, pieces, ite_eq_right hO, ite_eq_left hI, List.singleton_append]
    · simp only [emit, pieces, ite_eq_right hO, ite_eq_right hI, ih, List.append_assoc]

private def internal (base width x : Nat) : Nat := if base < x ∧ x < base + width then 1 else 0

private def boundary (lo hi base width : Nat) : Nat := internal base width lo + internal base width hi

private theorem internal_split (base width x : Nat) :
    internal base width x + internal (base + width) width x ≤ internal base (2 * width) x := by
  unfold internal
  split <;> split <;> split <;> omega

private theorem boundary_split (lo hi base width : Nat) :
    boundary lo hi base width + boundary lo hi (base + width) width ≤ boundary lo hi base (2 * width) := by
  have hLo := internal_split base width lo
  have hHi := internal_split base width hi
  unfold boundary
  omega

private theorem boundary_pos {lo hi base h : Nat} (hO : ¬ Outside lo hi base h) (hI : ¬ Inside lo hi base h) :
    0 < boundary lo hi base (2 ^ h) := by
  unfold Outside at hO
  unfold Inside at hI
  unfold boundary internal
  split <;> split <;> omega

theorem emit_steps (lo hi base h : Nat) (tail : List Block) :
    (emit lo hi base h tail).steps ≤ 16 + 32 * h * boundary lo hi base (2 ^ h) := by
  induction h generalizing base tail with
  | zero => simp [emit]
  | succ h ih =>
    by_cases hO : Outside lo hi base (h + 1)
    · simp only [emit, ite_eq_left hO]; omega
    by_cases hI : Inside lo hi base (h + 1)
    · simp only [emit, ite_eq_right hO, ite_eq_left hI]; omega
    have hl := ih base (emit lo hi (base + 2 ^ h) h tail).out
    have hr := ih (base + 2 ^ h) tail
    have h₁ := boundary_split lo hi base (2 ^ h)
    rw [Nat.mul_comm 2 (2 ^ h), ← Nat.pow_succ] at h₁
    rw [Nat.succ_eq_add_one] at h₁
    have h₂ := Nat.mul_le_mul_left (32 * h) h₁
    have h₃ := boundary_pos hO hI
    rw [Nat.mul_add] at h₂
    simp only [emit, ite_eq_right hO, ite_eq_right hI, Nat.mul_succ, Nat.add_mul]
    omega

theorem emit_steps_linear (lo hi base h : Nat) (tail : List Block) :
    (emit lo hi base h tail).steps ≤ 64 * h + 16 := by
  have hBound : boundary lo hi base (2 ^ h) ≤ 2 := by unfold boundary internal; split <;> split <;> omega
  have h := (emit_steps lo hi base h tail).trans (Nat.add_le_add_left (Nat.mul_le_mul_left (32 * h) hBound) 16)
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm] using h

theorem pieces_length (lo hi base h : Nat) :
    (pieces lo hi base h).length ≤ 1 + h * boundary lo hi base (2 ^ h) := by
  induction h generalizing base with
  | zero =>
    by_cases h : Inside lo hi base 0
    · simp only [pieces, ite_eq_left h, List.length_singleton]; omega
    · simp only [pieces, ite_eq_right h, List.length_nil]; omega
  | succ h ih =>
    by_cases hO : Outside lo hi base (h + 1)
    · simp only [pieces, ite_eq_left hO, List.length_nil]; omega
    by_cases hI : Inside lo hi base (h + 1)
    · simp only [pieces, ite_eq_right hO, ite_eq_left hI, List.length_singleton]; omega
    have h₁ := boundary_split lo hi base (2 ^ h)
    rw [Nat.mul_comm 2 (2 ^ h), ← Nat.pow_succ] at h₁
    rw [Nat.succ_eq_add_one] at h₁
    have h₂ := Nat.mul_le_mul_left h h₁
    have h₃ := boundary_pos hO hI
    have hl := ih base
    have hr := ih (base + 2 ^ h)
    rw [Nat.mul_add] at h₂
    simp only [pieces, ite_eq_right hO, ite_eq_right hI, List.length_append, Nat.succ_mul]
    omega

theorem pieces_inside {lo hi base h : Nat} {b : Block} (hb : b ∈ pieces lo hi base h) :
    base ≤ b.base ∧ b.endAt ≤ base + 2 ^ h ∧ lo ≤ b.base ∧ b.endAt ≤ hi := by
  induction h generalizing base with
  | zero =>
    by_cases h : Inside lo hi base 0
    · have he : b = ⟨base, 0⟩ := by simpa only [pieces, ite_eq_left h, List.mem_singleton] using hb
      subst b
      exact ⟨le_rfl, le_rfl, h⟩
    · simp [pieces, h] at hb
  | succ h ih =>
    by_cases hO : Outside lo hi base (h + 1)
    · simp [pieces, hO] at hb
    by_cases hI : Inside lo hi base (h + 1)
    · have he : b = ⟨base, h + 1⟩ := by simpa only [pieces, ite_eq_right hO, ite_eq_left hI, List.mem_singleton] using hb
      subst b
      exact ⟨le_rfl, le_rfl, hI⟩
    · have hm : b ∈ pieces lo hi base h ∨ b ∈ pieces lo hi (base + 2 ^ h) h := by simpa [pieces, hO, hI] using hb
      rcases hm with hm | hm
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hm
        refine ⟨h₁, ?_, h₃, h₄⟩
        rw [Nat.pow_succ]
        omega
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hm
        refine ⟨by omega, ?_, h₃, h₄⟩
        rw [Nat.pow_succ]
        omega

theorem pieces_partition {lo hi base h x : Nat} (hx : (⟨base, h⟩ : Block).Holds x)
    (hxRange : lo ≤ x ∧ x < hi) : ∃! b, b ∈ pieces lo hi base h ∧ b.Holds x := by
  induction h generalizing base with
  | zero =>
    have hBase : x = base := by simp [Block.Holds, Block.endAt] at hx; omega
    have hI : Inside lo hi base 0 := by change lo ≤ base ∧ base + 1 ≤ hi; omega
    simp only [pieces, ite_eq_left hI, List.mem_singleton]
    exact ⟨⟨base, 0⟩, ⟨rfl, hx⟩, fun b hb => hb.1⟩
  | succ h ih =>
    have hBase : base ≤ x ∧ x < base + 2 ^ (h + 1) := hx
    have hO : ¬ Outside lo hi base (h + 1) := by intro he; rcases he with he | he | he <;> omega
    by_cases hI : Inside lo hi base (h + 1)
    · simp only [pieces, ite_eq_right hO, ite_eq_left hI, List.mem_singleton]
      exact ⟨⟨base, h + 1⟩, ⟨rfl, hx⟩, fun b hb => hb.1⟩
    simp only [pieces, ite_eq_right hO, ite_eq_right hI, List.mem_append]
    by_cases hLeft : x < base + 2 ^ h
    · obtain ⟨b, ⟨hb, hbx⟩, hUnique⟩ := ih (base := base) ⟨hBase.1, hLeft⟩
      refine ⟨b, ⟨Or.inl hb, hbx⟩, fun u hu => hUnique u ⟨?_, hu.2⟩⟩
      rcases hu.1 with h | h
      · exact h
      · exact (hLeft.not_ge ((pieces_inside h).1.trans hu.2.1)).elim
    · have hxRight : (⟨base + 2 ^ h, h⟩ : Block).Holds x := by
        change (base + 2 ^ h ≤ x) ∧ (x < base + 2 ^ h + 2 ^ h)
        rw [Nat.pow_succ] at hBase
        omega
      obtain ⟨b, ⟨hb, hbx⟩, hUnique⟩ := ih hxRight
      refine ⟨b, ⟨Or.inr hb, hbx⟩, fun u hu => hUnique u ⟨?_, hu.2⟩⟩
      rcases hu.1 with h | h
      · exact (hLeft (hu.2.2.trans_le (pieces_inside h).2.1)).elim
      · exact h

def ancestors (x base : Nat) : Nat → List Block
  | 0 => [⟨base, 0⟩]
  | h + 1 => ⟨base, h + 1⟩ ::
    if x < base + 2 ^ h then ancestors x base h else ancestors x (base + 2 ^ h) h

theorem ancestors_length (x base h : Nat) : (ancestors x base h).length = h + 1 := by
  induction h generalizing base with
  | zero => rfl
  | succ h ih => by_cases hx : x < base + 2 ^ h <;> simp [ancestors, hx, ih]

theorem ancestor_holds {x base h : Nat} (hx : (⟨base, h⟩ : Block).Holds x)
    {b : Block} (hb : b ∈ ancestors x base h) : b.Holds x := by
  induction h generalizing base with
  | zero =>
    have h : b = ⟨base, 0⟩ := by simpa [ancestors] using hb
    exact h.symm ▸ hx
  | succ h ih =>
    simp only [ancestors, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hx
    · have hBase : base ≤ x ∧ x < base + 2 ^ (h + 1) := hx
      by_cases hLeft : x < base + 2 ^ h
      · exact ih ⟨hBase.1, hLeft⟩ (by simpa [hLeft] using hb)
      · have hxRight : (⟨base + 2 ^ h, h⟩ : Block).Holds x := by
          change (base + 2 ^ h ≤ x) ∧ (x < base + 2 ^ h + 2 ^ h)
          rw [Nat.pow_succ] at hBase
          omega
        exact ih hxRight (by simpa [hLeft] using hb)

theorem piece_in_ancestors {lo hi x base h : Nat} {b : Block} (hb : b ∈ pieces lo hi base h)
    (hx : b.Holds x) : b ∈ ancestors x base h := by
  induction h generalizing base with
  | zero =>
    by_cases hI : Inside lo hi base 0
    · simpa only [pieces, ancestors, ite_eq_left hI] using hb
    · simp [pieces, hI] at hb
  | succ h ih =>
    by_cases hO : Outside lo hi base (h + 1)
    · simp [pieces, hO] at hb
    by_cases hI : Inside lo hi base (h + 1)
    · have he : b = ⟨base, h + 1⟩ := by simpa only [pieces, ite_eq_right hO, ite_eq_left hI, List.mem_singleton] using hb
      simp [he, ancestors]
    have hm : b ∈ pieces lo hi base h ∨ b ∈ pieces lo hi (base + 2 ^ h) h := by
      simpa [pieces, hO, hI] using hb
    rcases hm with hm | hm
    · have hLeft := hx.2.trans_le (pieces_inside hm).2.1
      simp [ancestors, hLeft, ih hm]
    · have hRight : ¬ x < base + 2 ^ h := not_lt_of_ge ((pieces_inside hm).1.trans hx.1)
      simp [ancestors, hRight, ih hm]

theorem interval_stabs_unique {lo hi x base h : Nat} (hx : (⟨base, h⟩ : Block).Holds x)
    (hRange : lo ≤ x ∧ x < hi) : ∃! b, b ∈ pieces lo hi base h ∧ b ∈ ancestors x base h := by
  obtain ⟨b, hb, hUnique⟩ := pieces_partition hx hRange
  exact ⟨b, ⟨hb.1, piece_in_ancestors hb.1 hb.2⟩,
    fun u hu => hUnique u ⟨hu.1, ancestor_holds hx hu.2⟩⟩

abbrev Key := Block × Block

def writeKeys (lo hi x timeBase timeHeight keyBase keyHeight : Nat) : List Key :=
  (pieces lo hi timeBase timeHeight).product (ancestors x keyBase keyHeight)

def queryKeys (time lo hi timeBase timeHeight keyBase keyHeight : Nat) : List Key :=
  (ancestors time timeBase timeHeight).product (pieces lo hi keyBase keyHeight)

theorem matching_keys_iff {start stop x time lo hi timeBase timeHeight keyBase keyHeight : Nat}
    (hTime : (⟨timeBase, timeHeight⟩ : Block).Holds time) (hKey : (⟨keyBase, keyHeight⟩ : Block).Holds x) :
    (∃! key, key ∈ writeKeys start stop x timeBase timeHeight keyBase keyHeight ∧
      key ∈ queryKeys time lo hi timeBase timeHeight keyBase keyHeight) ↔
      (start ≤ time ∧ time < stop) ∧ lo ≤ x ∧ x < hi := by
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hW, hQ⟩, _⟩
    obtain ⟨huP, hvA⟩ := List.mem_product.mp hW
    obtain ⟨huA, hvP⟩ := List.mem_product.mp hQ
    have hu := pieces_inside huP
    have hv := pieces_inside hvP
    have ht := ancestor_holds hTime huA
    have hx := ancestor_holds hKey hvA
    exact ⟨⟨hu.2.2.1.trans ht.1, ht.2.trans_le hu.2.2.2⟩, hv.2.2.1.trans hx.1, hx.2.trans_le hv.2.2.2⟩
  · rintro ⟨ht, hx⟩
    obtain ⟨u, ⟨huP, huA⟩, hU⟩ := interval_stabs_unique hTime ht
    obtain ⟨v, ⟨hvP, hvA⟩, hV⟩ := interval_stabs_unique hKey hx
    refine ⟨(u, v), ⟨List.mem_product.mpr ⟨huP, hvA⟩, List.mem_product.mpr ⟨huA, hvP⟩⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hW, hQ⟩
    obtain ⟨huP, hvA⟩ := List.mem_product.mp hW
    obtain ⟨huA, hvP⟩ := List.mem_product.mp hQ
    exact Prod.ext (hU u' ⟨huP, huA⟩) (hV v' ⟨hvP, hvA⟩)

def emitAncestors (x base : Nat) : Nat → Counted (List Block)
  | 0 => ⟨[⟨base, 0⟩], 10⟩
  | h + 1 =>
    let child := if x < base + 2 ^ h then emitAncestors x base h else emitAncestors x (base + 2 ^ h) h
    ⟨⟨base, h + 1⟩ :: child.out, child.steps + 12⟩

theorem emitAncestors_spec (x base h : Nat) : (emitAncestors x base h).out = ancestors x base h ∧
    (emitAncestors x base h).steps = 12 * h + 10 := by
  induction h generalizing base with
  | zero => exact ⟨rfl, rfl⟩
  | succ h ih =>
    by_cases hX : x < base + 2 ^ h <;> simp [emitAncestors, ancestors, hX, ih, Nat.mul_succ,
      Nat.add_comm, Nat.add_left_comm]

theorem pieces_length_linear (lo hi base h : Nat) : (pieces lo hi base h).length ≤ 2 * h + 1 := by
  have hB : boundary lo hi base (2 ^ h) ≤ 2 := by unfold boundary internal; split <;> split <;> omega
  have hh := Nat.mul_le_mul_left h hB
  have hLen := pieces_length lo hi base h
  omega

def runWriteKeys (lo hi x timeBase timeHeight keyBase keyHeight : Nat) : Counted (List Key) :=
  let ts := emit lo hi timeBase timeHeight []
  let keys := emitAncestors x keyBase keyHeight
  ⟨ts.out.product keys.out, ts.steps + keys.steps + 16 * ts.out.length * keys.out.length +
    8 * ts.out.length + 8 * keys.out.length + 8⟩

def runQueryKeys (time lo hi timeBase timeHeight keyBase keyHeight : Nat) : Counted (List Key) :=
  let times := emitAncestors time timeBase timeHeight
  let ks := emit lo hi keyBase keyHeight []
  ⟨times.out.product ks.out, times.steps + ks.steps + 16 * times.out.length * ks.out.length +
    8 * times.out.length + 8 * ks.out.length + 8⟩

theorem runWriteKeys_out (lo hi x timeBase timeHeight keyBase keyHeight : Nat) :
    (runWriteKeys lo hi x timeBase timeHeight keyBase keyHeight).out =
      writeKeys lo hi x timeBase timeHeight keyBase keyHeight := by
  simp [runWriteKeys, writeKeys, emit_out, (emitAncestors_spec _ _ _).1]

theorem runQueryKeys_out (time lo hi timeBase timeHeight keyBase keyHeight : Nat) :
    (runQueryKeys time lo hi timeBase timeHeight keyBase keyHeight).out =
      queryKeys time lo hi timeBase timeHeight keyBase keyHeight := by
  simp [runQueryKeys, queryKeys, emit_out, (emitAncestors_spec _ _ _).1]

theorem runWriteKeys_steps (lo hi x timeBase timeHeight keyBase keyHeight : Nat) :
    (runWriteKeys lo hi x timeBase timeHeight keyBase keyHeight).steps ≤
      128 * (timeHeight + 1) * (keyHeight + 1) := by
  have hEmit := emit_steps_linear lo hi timeBase timeHeight []
  have hLen := pieces_length_linear lo hi timeBase timeHeight
  simp only [runWriteKeys, emit_out, List.append_nil, (emitAncestors_spec _ _ _).1,
    (emitAncestors_spec _ _ _).2, ancestors_length]
  have hMul := Nat.mul_le_mul_right (keyHeight + 1) (Nat.mul_le_mul_left 16 hLen)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one] at hMul ⊢
  omega

theorem runQueryKeys_steps (time lo hi timeBase timeHeight keyBase keyHeight : Nat) :
    (runQueryKeys time lo hi timeBase timeHeight keyBase keyHeight).steps ≤
      128 * (timeHeight + 1) * (keyHeight + 1) := by
  have hEmit := emit_steps_linear lo hi keyBase keyHeight []
  have hLen := pieces_length_linear lo hi keyBase keyHeight
  simp only [runQueryKeys, emit_out, List.append_nil, (emitAncestors_spec _ _ _).1,
    (emitAncestors_spec _ _ _).2, ancestors_length]
  have hMul := Nat.mul_le_mul_left (16 * (timeHeight + 1)) hLen
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one] at hMul ⊢
  rw [Nat.mul_left_comm timeHeight 2 keyHeight] at hMul
  omega

end ConvexLean.AreaBlocks
