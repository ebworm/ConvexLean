import ConvexLean.MeetingTree
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.Nat.Log

/-! A leaf-oriented AVL status for the kinetic order. All rotations rebuild
    their adjacent-pair caches locally and preserve the order of the leaves. -/
noncomputable section
namespace ConvexLean.BalancedStatus

open MeetingTree (Tree join)
open Cost (Counted)

variable {n : Nat}

def height (t : Tree n) : Nat := t.root.height
def size (t : Tree n) : Nat := t.root.count

@[simp] theorem height_nil : height (MeetingTree.Tree.nil : Tree n) = 0 := rfl
@[simp] theorem height_leaf (u : Fin n) : height (.leaf u) = 1 := rfl
@[simp] theorem height_join (P : Input n) (a b : Tree n) :
    height (join P a b) = max (height a) (height b) + 1 := rfl

@[simp] theorem size_nil : size (MeetingTree.Tree.nil : Tree n) = 0 := rfl
@[simp] theorem size_leaf (u : Fin n) : size (.leaf u) = 1 := rfl
@[simp] theorem size_join (P : Input n) (a b : Tree n) : size (join P a b) = size a + size b := rfl

@[simp] theorem lines_join (P : Input n) (a b : Tree n) :
    (join P a b).lines = a.lines ++ b.lines := rfl

inductive Balanced (P : Input n) : Tree n → Prop
  | nil : Balanced P .nil
  | leaf (u : Fin n) : Balanced P (.leaf u)
  | join : Balanced P a → Balanced P b → 0 < height a → 0 < height b →
      height a ≤ height b + 1 → height b ≤ height a + 1 → Balanced P (MeetingTree.join P a b)

theorem Balanced.valid {P : Input n} {t : Tree n} (h : Balanced P t) : MeetingTree.Valid P t := by
  induction h with
  | nil => exact .nil
  | leaf u => exact .leaf u
  | join _ _ _ _ _ _ ha hb => exact .join ha hb

theorem Balanced.height_zero {P : Input n} {t : Tree n} (h : Balanced P t) :
    height t = 0 ↔ t = .nil := by
  cases h with
  | nil => simp
  | leaf u => simp
  | @join a b _ _ _ _ _ _ =>
    have hHeight : height (MeetingTree.join P a b) ≠ 0 := by simp
    have hShape : MeetingTree.join P a b ≠ .nil := by simp [MeetingTree.join]
    simp [hHeight, hShape]

theorem Balanced.size_eq {P : Input n} {t : Tree n} (h : Balanced P t) : size t = t.lines.length := by
  induction h with
  | nil => rfl
  | leaf u => rfl
  | join _ _ _ _ _ _ ha hb => simp [ha, hb]

private theorem leaves_pow_height {P : Input n} {t : Tree n} (h : Balanced P t) (hPos : 0 < height t) :
    2 ^ (height t / 2) ≤ size t := by
  induction h with
  | nil => simp at hPos
  | leaf u => simp
  | @join a b ha hb hPosA hPosB hAB hBA ihA ihB =>
    let k := (max (height a) (height b) + 1) / 2
    have hk : k - 1 + 1 = k := by dsimp [k]; omega
    have hka : k - 1 ≤ height a / 2 := by dsimp [k]; omega
    have hkb : k - 1 ≤ height b / 2 := by dsimp [k]; omega
    have hra := (Nat.pow_le_pow_right (by decide : 0 < 2) hka).trans (ihA hPosA)
    have hrb := (Nat.pow_le_pow_right (by decide : 0 < 2) hkb).trans (ihB hPosB)
    change 2 ^ k ≤ size a + size b
    calc
      2 ^ k = 2 ^ (k - 1) * 2 := (congrArg (2 ^ ·) hk).symm.trans (Nat.pow_succ _ _)
      _ ≤ size a + size b := by omega

/-- An AVL status has logarithmic height in its actual number of leaves. -/
theorem Balanced.height_log {P : Input n} {t : Tree n} (h : Balanced P t) :
    height t ≤ 2 * (size t).log2 + 1 := by
  by_cases hz : height t = 0
  · omega
  have hPow := leaves_pow_height h (Nat.pos_of_ne_zero hz)
  have hSize : size t ≠ 0 := (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hPow).ne'
  have hLog := (Nat.le_log2 hSize).mpr hPow
  omega

private def rotateRight (P : Input n) (left right : Tree n) : Tree n :=
  match left with
  | .branch ll lr _ =>
    if height lr ≤ height ll then join P ll (join P lr right)
    else
      match lr with
      | .branch lrl lrr _ => join P (join P ll lrl) (join P lrr right)
      | _ => join P left right
  | _ => join P left right

private def rotateLeft (P : Input n) (left right : Tree n) : Tree n :=
  match right with
  | .branch rl rr _ =>
    if height rl ≤ height rr then join P (join P left rl) rr
    else
      match rl with
      | .branch rll rlr _ => join P (join P left rll) (join P rlr rr)
      | _ => join P left right
  | _ => join P left right

def balance (P : Input n) (a b : Tree n) : Tree n :=
  if height a = 0 then b
  else if height b = 0 then a
  else if height b + 1 < height a then rotateRight P a b
  else if height a + 1 < height b then rotateLeft P a b
  else join P a b

structure Repair (P : Input n) (a b result : Tree n) : Prop where
  balanced : Balanced P result
  lines : result.lines = a.lines ++ b.lines
  height_lower : max (height a) (height b) ≤ height result
  height_upper : height result ≤ max (height a) (height b) + 1

private theorem rotateRight_spec {P : Input n} {a b : Tree n} (ha : Balanced P a) (hb : Balanced P b)
    (hPos : 0 < height b) (hHeavy : height b + 1 < height a) (hNear : height a ≤ height b + 2) :
    Repair P a b (rotateRight P a b) := by
  cases ha with
  | nil => simp at hHeavy
  | leaf u => simp at hHeavy
  | @join ll lr hll hlr hLP hRP hLR hRL =>
    simp only [height_join] at hHeavy hNear
    by_cases hSingle : height lr ≤ height ll
    · change Repair P (join P ll lr) b (if height lr ≤ height ll then join P ll (join P lr b) else _)
      rw [ite_eq_left hSingle]
      have hr := Balanced.join hlr hb hRP hPos (by omega) (by omega)
      have hRoot := Balanced.join hll hr hLP (by simp) (by simp only [height_join]; omega)
        (by simp only [height_join]; omega)
      exact ⟨hRoot, by simp [List.append_assoc], by simp only [height_join]; omega,
        by simp only [height_join]; omega⟩
    · cases hlr with
      | nil => simp at hSingle
      | leaf u => simp at hSingle; omega
      | @join rl rr hrl hrr hRlP hRrP hRlRr hRrRl =>
        let lr := join P rl rr
        change Repair P (join P ll lr) b
          (if height lr ≤ height ll then join P ll (join P lr b) else join P (join P ll rl) (join P rr b))
        rw [ite_eq_right hSingle]
        simp only [height_join] at hLR hRL hSingle hHeavy hNear
        have hLeft := Balanced.join hll hrl hLP hRlP (by omega) (by omega)
        have hRight := Balanced.join hrr hb hRrP hPos (by omega) (by omega)
        have hRoot := Balanced.join hLeft hRight (by simp) (by simp)
          (by simp only [height_join]; omega) (by simp only [height_join]; omega)
        exact ⟨hRoot, by simp [lr, List.append_assoc], by simp only [lr, height_join]; omega,
          by simp only [lr, height_join]; omega⟩

private theorem rotateLeft_spec {P : Input n} {a b : Tree n} (ha : Balanced P a) (hb : Balanced P b)
    (hPos : 0 < height a) (hHeavy : height a + 1 < height b) (hNear : height b ≤ height a + 2) :
    Repair P a b (rotateLeft P a b) := by
  cases hb with
  | nil => simp at hHeavy
  | leaf u => simp at hHeavy
  | @join rl rr hrl hrr hLP hRP hLR hRL =>
    simp only [height_join] at hHeavy hNear
    by_cases hSingle : height rl ≤ height rr
    · change Repair P a (join P rl rr) (if height rl ≤ height rr then join P (join P a rl) rr else _)
      rw [ite_eq_left hSingle]
      have hl := Balanced.join ha hrl hPos hLP (by omega) (by omega)
      have hRoot := Balanced.join hl hrr (by simp) hRP (by simp only [height_join]; omega)
        (by simp only [height_join]; omega)
      exact ⟨hRoot, by simp [List.append_assoc], by simp only [height_join]; omega,
        by simp only [height_join]; omega⟩
    · cases hrl with
      | nil => simp at hSingle
      | leaf u => simp at hSingle; omega
      | @join ll lr hll hlr hLlP hLrP hLlLr hLrLl =>
        let rl := join P ll lr
        change Repair P a (join P rl rr)
          (if height rl ≤ height rr then join P (join P a rl) rr else join P (join P a ll) (join P lr rr))
        rw [ite_eq_right hSingle]
        simp only [height_join] at hLR hRL hSingle hHeavy hNear
        have hLeft := Balanced.join ha hll hPos hLlP (by omega) (by omega)
        have hRight := Balanced.join hlr hrr hLrP hRP (by omega) (by omega)
        have hRoot := Balanced.join hLeft hRight (by simp) (by simp)
          (by simp only [height_join]; omega) (by simp only [height_join]; omega)
        exact ⟨hRoot, by simp [rl, List.append_assoc], by simp only [rl, height_join]; omega,
          by simp only [rl, height_join]; omega⟩

/-- A one- or two-rotation repair handles a height difference of at most
    two. Its caches are recomputed using the same constant-size summaries. -/
theorem balance_spec {P : Input n} {a b : Tree n} (ha : Balanced P a) (hb : Balanced P b)
    (hAB : height a ≤ height b + 2) (hBA : height b ≤ height a + 2) :
    Repair P a b (balance P a b) := by
  by_cases hNilA : height a = 0
  · rw [balance, ite_eq_left hNilA]
    have he := ha.height_zero.mp hNilA
    subst a
    exact ⟨hb, rfl, by simp, by simp⟩
  by_cases hNilB : height b = 0
  · rw [balance, ite_eq_right hNilA, ite_eq_left hNilB]
    have he := hb.height_zero.mp hNilB
    subst b
    exact ⟨ha, by simp [Tree.lines], by simp, by simp⟩
  have hPosA : 0 < height a := Nat.pos_of_ne_zero hNilA
  have hPosB : 0 < height b := Nat.pos_of_ne_zero hNilB
  by_cases hHeavyA : height b + 1 < height a
  · simpa only [balance, ite_eq_right hNilA, ite_eq_right hNilB, ite_eq_left hHeavyA] using
      rotateRight_spec ha hb hPosB hHeavyA hAB
  by_cases hHeavyB : height a + 1 < height b
  · simpa only [balance, ite_eq_right hNilA, ite_eq_right hNilB, ite_eq_right hHeavyA, ite_eq_left hHeavyB] using
      rotateLeft_spec ha hb hPosA hHeavyB hBA
  rw [balance, ite_eq_right hNilA, ite_eq_right hNilB, ite_eq_right hHeavyA, ite_eq_right hHeavyB]
  exact ⟨.join ha hb hPosA hPosB (Nat.le_of_not_gt hHeavyA) (Nat.le_of_not_gt hHeavyB), rfl,
    by simp, by simp⟩

theorem balance_height_insert {P : Input n} {a b a' b' : Tree n}
    (ha : 0 < height a) (hb : 0 < height b)
    (hAB : height a ≤ height b + 1) (hBA : height b ≤ height a + 1)
    (ha' : height a ≤ height a' ∧ height a' ≤ height a + 1)
    (hb' : height b ≤ height b' ∧ height b' ≤ height b + 1)
    (hResult : Repair P a' b' (balance P a' b')) :
    height (join P a b) ≤ height (balance P a' b') ∧
      height (balance P a' b') ≤ height (join P a b) + 1 := by
  have hu := hResult.height_upper
  have hl := hResult.height_lower
  simp only [height_join]
  refine ⟨?_, by omega⟩
  by_cases hHeavyA : height b' + 1 < height a'
  · omega
  by_cases hHeavyB : height a' + 1 < height b'
  · omega
  rw [balance, ite_eq_right (show height a' ≠ 0 by omega), ite_eq_right (show height b' ≠ 0 by omega),
    ite_eq_right hHeavyA, ite_eq_right hHeavyB, height_join]
  omega

private theorem balance_height_erase {P : Input n} {a b a' b' : Tree n}
    (ha : 0 < height a) (hb : 0 < height b)
    (hAB : height a ≤ height b + 1) (hBA : height b ≤ height a + 1)
    (ha' : height a' ≤ height a ∧ height a ≤ height a' + 1)
    (hb' : height b' ≤ height b ∧ height b ≤ height b' + 1)
    (same : height a' = height a ∨ height b' = height b)
    (hResult : Repair P a' b' (balance P a' b')) :
    height (balance P a' b') ≤ height (join P a b) ∧
      height (join P a b) ≤ height (balance P a' b') + 1 := by
  have hu := hResult.height_upper
  have hl := hResult.height_lower
  simp only [height_join]
  refine ⟨by omega, ?_⟩
  by_cases hNilA : height a' = 0
  · rw [balance, ite_eq_left hNilA]
    omega
  by_cases hNilB : height b' = 0
  · rw [balance, ite_eq_right hNilA, ite_eq_left hNilB]
    omega
  by_cases hHeavyA : height b' + 1 < height a'
  · omega
  by_cases hHeavyB : height a' + 1 < height b'
  · omega
  rw [balance, ite_eq_right hNilA, ite_eq_right hNilB, ite_eq_right hHeavyA, ite_eq_right hHeavyB, height_join]
  omega

private theorem insert_left {α : Type} (xs ys : List α) (u : α) (i : Nat) (hi : i ≤ xs.length) :
    (xs ++ ys).insertIdx i u = xs.insertIdx i u ++ ys := by
  induction xs generalizing i with
  | nil =>
    have h : i = 0 := by simpa using hi
    subst i
    rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.insertIdx_succ_cons]
      exact congrArg (a :: ·) (ih i (by simpa using hi))

private theorem insert_right {α : Type} (xs ys : List α) (u : α) (i : Nat) (hi : xs.length < i) :
    (xs ++ ys).insertIdx i u = xs ++ ys.insertIdx (i - xs.length) u := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, List.insertIdx_succ_cons, List.length_cons, Nat.succ_sub_succ]
      exact congrArg (a :: ·) (ih i (by simpa using hi))

/-- Insert at a rank in the current line order. Each recursive level
    accesses the cached child size and performs one local repair. -/
def insertAt (P : Input n) (u : Fin n) : Tree n → Nat → Counted (Tree n)
  | .nil, _ => ⟨.leaf u, 16⟩
  | .leaf v, i =>
    ⟨if i = 0 then join P (.leaf u) (.leaf v) else join P (.leaf v) (.leaf u), 64⟩
  | .branch a b _, i =>
    if i ≤ size a then
      let changed := insertAt P u a i
      ⟨balance P changed.out b, changed.steps + 256⟩
    else
      let changed := insertAt P u b (i - size a)
      ⟨balance P a changed.out, changed.steps + 256⟩

theorem insertAt_spec {P : Input n} {u : Fin n} {t : Tree n} (h : Balanced P t) (i : Nat)
    (hi : i ≤ size t) :
    let out := (insertAt P u t i).out
    Balanced P out ∧ out.lines = t.lines.insertIdx i u ∧
      height t ≤ height out ∧ height out ≤ height t + 1 := by
  induction h generalizing i with
  | nil =>
    have he : i = 0 := by simpa using hi
    subst i
    exact ⟨.leaf u, rfl, by simp [insertAt], by simp [insertAt]⟩
  | leaf v =>
    have hSize : i ≤ 1 := hi
    cases i with
    | zero => exact ⟨.join (.leaf u) (.leaf v) (by simp) (by simp) (by simp) (by simp),
        rfl, by simp [insertAt], by simp [insertAt]⟩
    | succ i =>
      have he : i = 0 := by omega
      subst i
      exact ⟨.join (.leaf v) (.leaf u) (by simp) (by simp) (by simp) (by simp), rfl,
        by simp [insertAt], by simp [insertAt]⟩
  | @join a b ha hb hPosA hPosB hAB hBA ihA ihB =>
    by_cases hLeft : i ≤ size a
    · obtain ⟨hn, hLines, hLower, hUpper⟩ := ihA i hLeft
      have fixed := balance_spec hn hb (by omega) (by omega)
      have hHeight := balance_height_insert hPosA hPosB hAB hBA ⟨hLower, hUpper⟩
        ⟨le_rfl, Nat.le_succ _⟩ fixed
      simp only [MeetingTree.join, insertAt, ite_eq_left hLeft, MeetingTree.Tree.lines]
      refine ⟨fixed.balanced, ?_, hHeight⟩
      rw [fixed.lines, hLines, insert_left]
      simpa [← ha.size_eq] using hLeft
    · have hi' : i - size a ≤ size b := by simp only [size_join] at hi; omega
      obtain ⟨hn, hLines, hLower, hUpper⟩ := ihB _ hi'
      have fixed := balance_spec ha hn (by omega) (by omega)
      have hHeight := balance_height_insert hPosA hPosB hAB hBA ⟨le_rfl, Nat.le_succ _⟩
        ⟨hLower, hUpper⟩ fixed
      simp only [MeetingTree.join, insertAt, ite_eq_right hLeft, MeetingTree.Tree.lines]
      refine ⟨fixed.balanced, ?_, hHeight⟩
      rw [fixed.lines, hLines, insert_right, ha.size_eq]
      simpa [← ha.size_eq] using (Nat.lt_of_not_ge hLeft)

/-- Erase a rank in the current line order and locally repair every ancestor. -/
def eraseAt (P : Input n) : Tree n → Nat → Counted (Tree n)
  | .nil, _ => ⟨.nil, 16⟩
  | .leaf _, _ => ⟨.nil, 16⟩
  | .branch a b _, i =>
    if i < size a then
      let changed := eraseAt P a i
      ⟨balance P changed.out b, changed.steps + 256⟩
    else
      let changed := eraseAt P b (i - size a)
      ⟨balance P a changed.out, changed.steps + 256⟩

theorem eraseAt_spec {P : Input n} {t : Tree n} (h : Balanced P t) (i : Nat) (hi : i < size t) :
    let out := (eraseAt P t i).out
    Balanced P out ∧ out.lines = t.lines.eraseIdx i ∧
      height out ≤ height t ∧ height t ≤ height out + 1 := by
  induction h generalizing i with
  | nil => simp at hi
  | leaf u =>
    have hi' : i < 1 := hi
    have he : i = 0 := by omega
    subst i
    exact ⟨.nil, rfl, by simp [eraseAt], by simp [eraseAt]⟩
  | @join a b ha hb hPosA hPosB hAB hBA ihA ihB =>
    by_cases hLeft : i < size a
    · obtain ⟨hn, hLines, hUpper, hLower⟩ := ihA i hLeft
      have fixed := balance_spec hn hb (by omega) (by omega)
      have hHeight := balance_height_erase hPosA hPosB hAB hBA ⟨hUpper, hLower⟩
        ⟨le_rfl, Nat.le_succ _⟩ (Or.inr rfl) fixed
      simp only [MeetingTree.join, eraseAt, ite_eq_left hLeft, MeetingTree.Tree.lines]
      refine ⟨fixed.balanced, ?_, hHeight⟩
      rw [fixed.lines, hLines, List.eraseIdx_append_of_lt_length (ha.size_eq ▸ hLeft)]
    · have hi' : i - size a < size b := by simp only [size_join] at hi; omega
      obtain ⟨hn, hLines, hUpper, hLower⟩ := ihB _ hi'
      have fixed := balance_spec ha hn (by omega) (by omega)
      have hHeight := balance_height_erase hPosA hPosB hAB hBA ⟨le_rfl, Nat.le_succ _⟩
        ⟨hUpper, hLower⟩ (Or.inl rfl) fixed
      simp only [MeetingTree.join, eraseAt, ite_eq_right hLeft, MeetingTree.Tree.lines]
      refine ⟨fixed.balanced, ?_, hHeight⟩
      rw [fixed.lines, hLines, List.eraseIdx_append_of_length_le (ha.size_eq ▸ Nat.le_of_not_gt hLeft),
        ha.size_eq]

theorem insertAt_steps {P : Input n} {u : Fin n} {t : Tree n} (h : Balanced P t) (i : Nat) :
    (insertAt P u t i).steps ≤ 256 * height t + 64 := by
  induction h generalizing i with
  | nil => simp [insertAt]
  | leaf v => simp [insertAt]
  | @join a b ha hb _ _ _ _ ihA ihB =>
    by_cases hLeft : i ≤ size a
    · have hc := ihA i
      simp only [MeetingTree.join, insertAt, ite_eq_left hLeft]
      change (insertAt P u a i).steps + 256 ≤ 256 * (max (height a) (height b) + 1) + 64
      omega
    · have hc := ihB (i - size a)
      simp only [MeetingTree.join, insertAt, ite_eq_right hLeft]
      change (insertAt P u b (i - size a)).steps + 256 ≤ 256 * (max (height a) (height b) + 1) + 64
      omega

theorem eraseAt_steps {P : Input n} {t : Tree n} (h : Balanced P t) (i : Nat) :
    (eraseAt P t i).steps ≤ 256 * height t + 64 := by
  induction h generalizing i with
  | nil => simp [eraseAt]
  | leaf v => simp [eraseAt]
  | @join a b ha hb _ _ _ _ ihA ihB =>
    by_cases hLeft : i < size a
    · have hc := ihA i
      simp only [MeetingTree.join, eraseAt, ite_eq_left hLeft]
      change (eraseAt P a i).steps + 256 ≤ 256 * (max (height a) (height b) + 1) + 64
      omega
    · have hc := ihB (i - size a)
      simp only [MeetingTree.join, eraseAt, ite_eq_right hLeft]
      change (eraseAt P b (i - size a)).steps + 256 ≤ 256 * (max (height a) (height b) + 1) + 64
      omega

theorem insertAt_steps_log {P : Input n} {u : Fin n} {t : Tree n} (h : Balanced P t) (i : Nat) :
    (insertAt P u t i).steps ≤ 512 * (size t).log2 + 320 := by
  have hc := insertAt_steps (u := u) h i
  have hl := h.height_log
  omega

theorem eraseAt_steps_log {P : Input n} {t : Tree n} (h : Balanced P t) (i : Nat) :
    (eraseAt P t i).steps ≤ 512 * (size t).log2 + 320 := by
  have hc := eraseAt_steps h i
  have hl := h.height_log
  omega

/-- Find the size of a true prefix by testing the last vertex of the left
    child. The supplied charge is the cost of one predicate evaluation. -/
def rank (test : Fin n → Bool) (charge : Nat) : Tree n → Counted Nat
  | .nil => ⟨0, 8⟩
  | .leaf u => ⟨if test u then 1 else 0, charge + 16⟩
  | .branch a b _ =>
    match a.root.last with
    | none =>
      let rest := rank test charge b
      ⟨rest.out, rest.steps + (charge + 32)⟩
    | some u =>
      if test u then
        let rest := rank test charge b
        ⟨size a + rest.out, rest.steps + (charge + 32)⟩
      else
        let rest := rank test charge a
        ⟨rest.out, rest.steps + (charge + 32)⟩

/-- The test is prefix-closed on the current bottom-to-top leaf order. -/
theorem rank_spec {P : Input n} {t : Tree n} (h : Balanced P t) (test : Fin n → Bool) (charge : Nat)
    (ordered : t.lines.Pairwise fun a b => test b = true → test a = true) :
    (rank test charge t).out = t.lines.countP test := by
  induction h with
  | nil => rfl
  | leaf u => cases ht : test u <;> simp [rank, MeetingTree.Tree.lines, ht]
  | @join a b ha hb hPosA hPosB _ _ ihA ihB =>
    obtain ⟨hLa, hLb, hCross⟩ := List.pairwise_append.mp ordered
    have haLast := (MeetingTree.root_spec ha.valid).2.1
    have haNonempty : a.lines ≠ [] := by
      intro he
      have hf : size a = 0 := by simp [ha.size_eq, he]
      have hp := leaves_pow_height ha hPosA
      rw [hf] at hp
      exact (Nat.pow_pos (by decide)).not_ge hp
    let last := a.lines.getLast haNonempty
    have hl : a.lines.getLast? = some last := List.getLast?_eq_some_getLast _
    have hc := haLast.trans hl
    by_cases ht : test last = true
    · have hAll : ∀ u ∈ a.lines, test u = true := by
        obtain ⟨pre, hEq⟩ := List.getLast?_eq_some_iff.mp hl
        rw [hEq] at hLa ⊢
        intro u hu
        rcases List.mem_append.mp hu with hp | hp
        · exact (List.pairwise_append.mp hLa).2.2 u hp last (by simp) ht
        · exact (List.mem_singleton.mp hp).symm ▸ ht
      have hCount := List.countP_eq_length.mpr hAll
      change (rank test charge (.branch a b (MeetingTree.combine P a.root b.root))).out =
        (a.lines ++ b.lines).countP test
      simp [rank, hc, ht, List.countP_append, ihB hLb, hCount, ha.size_eq]
    · have hAll : ∀ u ∈ b.lines, ¬ test u = true :=
        fun u hu huTrue => ht (hCross last (List.mem_of_getLast? hl) u hu huTrue)
      have hCount := List.countP_eq_zero.mpr hAll
      change (rank test charge (.branch a b (MeetingTree.combine P a.root b.root))).out =
        (a.lines ++ b.lines).countP test
      simp [rank, hc, ht, List.countP_append, ihA hLa, hCount]

theorem rank_steps {P : Input n} {t : Tree n} (h : Balanced P t)
    (test : Fin n → Bool) (charge : Nat) :
    (rank test charge t).steps ≤ (charge + 32) * height t + 8 := by
  induction h with
  | nil => simp [rank]
  | leaf u => simp [rank]
  | @join a b ha hb _ _ _ _ ihA ihB =>
    have hA := Nat.mul_le_mul_left (charge + 32) (Nat.le_max_left (height a) (height b))
    have hB := Nat.mul_le_mul_left (charge + 32) (Nat.le_max_right (height a) (height b))
    change (rank test charge (.branch a b (MeetingTree.combine P a.root b.root))).steps ≤
      (charge + 32) * (max (height a) (height b) + 1) + 8
    cases hLast : a.root.last with
    | none => simp only [rank, hLast, Nat.mul_succ]; omega
    | some u =>
      cases ht : test u <;> simp only [rank, hLast, ht, Bool.false_eq_true, ite_false, ite_true, Nat.mul_succ] <;> omega

theorem rank_steps_log {P : Input n} {t : Tree n} (h : Balanced P t)
    (test : Fin n → Bool) (charge : Nat) :
    (rank test charge t).steps ≤ (charge + 32) * (2 * (size t).log2 + 1) + 8 :=
  (rank_steps h test charge).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.height_log) _)

/-- Read a line at a rank using the same cached subtree sizes. -/
def atRank : Tree n → Nat → Counted (Option (Fin n))
  | .nil, _ => ⟨none, 8⟩
  | .leaf u, i => ⟨if i = 0 then some u else none, 16⟩
  | .branch a b _, i =>
    if i < size a then
      let result := atRank a i
      ⟨result.out, result.steps + 24⟩
    else
      let result := atRank b (i - size a)
      ⟨result.out, result.steps + 24⟩

theorem atRank_spec {P : Input n} {t : Tree n} (h : Balanced P t) (i : Nat) :
    (atRank t i).out = t.lines[i]? := by
  induction h generalizing i with
  | nil => simp [atRank, MeetingTree.Tree.lines]
  | leaf u => cases i <;> simp [atRank, MeetingTree.Tree.lines]
  | @join a b ha hb _ _ _ _ ihA ihB =>
    change (atRank (.branch a b (MeetingTree.combine P a.root b.root)) i).out = (a.lines ++ b.lines)[i]?
    by_cases hi : i < size a
    · simp only [atRank, ite_eq_left hi, ihA]
      exact (List.getElem?_append_left (ha.size_eq ▸ hi)).symm
    · rw [atRank, ite_eq_right hi]
      simp only [ihB, ha.size_eq]
      exact (List.getElem?_append_right (ha.size_eq ▸ Nat.le_of_not_gt hi)).symm

theorem atRank_steps {P : Input n} {t : Tree n} (h : Balanced P t) (i : Nat) :
    (atRank t i).steps ≤ 24 * height t + 8 := by
  induction h generalizing i with
  | nil => simp [atRank]
  | leaf u => simp [atRank]
  | @join a b ha hb _ _ _ _ ihA ihB =>
    change (atRank (.branch a b (MeetingTree.combine P a.root b.root)) i).steps ≤
      24 * (max (height a) (height b) + 1) + 8
    by_cases hi : i < size a
    · have hChild := ihA i
      simp only [atRank, ite_eq_left hi, Nat.mul_succ]
      omega
    · have hChild := ihB (i - size a)
      simp only [atRank, ite_eq_right hi, Nat.mul_succ]
      omega

theorem atRank_steps_log {P : Input n} {t : Tree n} (h : Balanced P t) (i : Nat) :
    (atRank t i).steps ≤ 48 * (size t).log2 + 32 := by
  have hc := atRank_steps h i
  have hl := h.height_log
  omega

end ConvexLean.BalancedStatus

namespace ConvexLean.BalancedStatus

open MeetingTree (Tree)

variable {n : ℕ}

/-- Changing the implementation of a prefix test preserves the rank when
    the tests agree. Its charge factor scales the rank search. -/
theorem rank_test_ref (alt ref : Fin n → Bool) (hTest : ∀ u, alt u = ref u)
    (altFee refFee k : ℕ) (hk : 1 ≤ k) (hFee : altFee+16 ≤ k*(refFee+16)) (t : Tree n) :
    (rank alt altFee t).out = (rank ref refFee t).out ∧
      (rank alt altFee t).steps ≤ k*(rank ref refFee t).steps := by
  have hEq : alt = ref := funext hTest
  subst alt
  have hExtra : altFee+32 ≤ k*refFee+k*32 := by
    have h16 : 16 ≤ k*16 := by omega
    rw [Nat.mul_add] at hFee
    omega
  induction t with
  | nil => simp only [rank, true_and]; omega
  | leaf u => simp only [rank, true_and]; exact hFee
  | branch a b metadata ihA ihB =>
    cases hLast : a.root.last with
    | none =>
      simp only [rank, hLast, ihB.1, true_and, Nat.mul_add]
      exact Nat.add_le_add ihB.2 hExtra
    | some u =>
      by_cases h : ref u = true
      · simp only [rank, hLast, ite_eq_left h, ihB.1, true_and, Nat.mul_add]
        exact Nat.add_le_add ihB.2 hExtra
      · simp only [rank, hLast, ite_eq_right h, ihA.1, true_and, Nat.mul_add]
        exact Nat.add_le_add ihA.2 hExtra

end ConvexLean.BalancedStatus

namespace ConvexLean.BalancedStatus

open MeetingTree (Tree join Valid)
open Cost (Counted)

variable {n : ℕ}

private abbrev Rebuild (n : ℕ) := Tree n → Tree n → Counted (Tree n)

private structure RebuildSpec (P : Input n) (rebuild : Rebuild n) : Prop where
  out : ∀ {a b}, Valid P a → Valid P b → (rebuild a b).out = join P a b
  steps : ∀ a b, (rebuild a b).steps ≤ 4200000

private def unchanged (t : Tree n) : Counted (Tree n) := ⟨t, 0⟩

private def joinEdited (rebuild : Rebuild n) (a b : Counted (Tree n)) : Counted (Tree n) :=
  let t := rebuild a.out b.out
  ⟨t.out, a.steps + b.steps + t.steps + 8⟩

private structure CacheEdit (P : Input n) (new : Counted (Tree n)) (old : Tree n) (charge : ℕ) : Prop where
  out : new.out = old
  valid : Valid P old
  steps : new.steps ≤ charge

private theorem cacheKeep (P : Input n) (t : Tree n) (ht : Valid P t) : CacheEdit P (unchanged t) t 0 :=
  ⟨rfl, ht, le_rfl⟩

private theorem cacheJoin {P : Input n} {rebuild : Rebuild n} (h : RebuildSpec P rebuild)
    {a b : Counted (Tree n)} {x y : Tree n} {feeA feeB : ℕ}
    (ha : CacheEdit P a x feeA) (hb : CacheEdit P b y feeB) :
    CacheEdit P (joinEdited rebuild a b) (join P x y) (feeA + feeB + 4200008) := by
  refine ⟨?_, .join ha.valid hb.valid, ?_⟩
  · change (rebuild a.out b.out).out = join P x y
    rw [ha.out, hb.out]
    exact h.out ha.valid hb.valid
  · have hFee := h.steps a.out b.out
    change a.steps + b.steps + (rebuild a.out b.out).steps + 8 ≤ _
    have := ha.steps
    have := hb.steps
    omega

private def rotateRightWith (rebuild : Rebuild n) (left right : Tree n) : Counted (Tree n) :=
  let keep := unchanged
  let joinC := joinEdited rebuild
  match left with
  | .branch ll lr _ =>
    if height lr ≤ height ll then joinC (keep ll) (joinC (keep lr) (keep right))
    else
      match lr with
      | .branch lrl lrr _ => joinC (joinC (keep ll) (keep lrl)) (joinC (keep lrr) (keep right))
      | _ => joinC (keep left) (keep right)
  | _ => joinC (keep left) (keep right)

private def rotateLeftWith (rebuild : Rebuild n) (left right : Tree n) : Counted (Tree n) :=
  let keep := unchanged
  let joinC := joinEdited rebuild
  match right with
  | .branch rl rr _ =>
    if height rl ≤ height rr then joinC (joinC (keep left) (keep rl)) (keep rr)
    else
      match rl with
      | .branch rll rlr _ => joinC (joinC (keep left) (keep rll)) (joinC (keep rlr) (keep rr))
      | _ => joinC (keep left) (keep right)
  | _ => joinC (keep left) (keep right)

private theorem editLimit {P : Input n} {new : Counted (Tree n)} {old : Tree n} {charge limit : ℕ}
    (h : CacheEdit P new old charge) (hFee : charge ≤ limit) : CacheEdit P new old limit :=
  ⟨h.out, h.valid, h.steps.trans hFee⟩

private theorem rotateRightWith_ref {P : Input n} {rebuild : Rebuild n} (h : RebuildSpec P rebuild)
    (a b : Tree n) (ha : Valid P a) (hb : Valid P b) :
    CacheEdit P (rotateRightWith rebuild a b) (rotateRight P a b) 12600024 := by
  have keepB := cacheKeep P b hb
  cases ha with
  | nil => exact editLimit (cacheJoin h (cacheKeep P _ .nil) keepB) (by decide)
  | leaf u => exact editLimit (cacheJoin h (cacheKeep P _ (.leaf u)) keepB) (by decide)
  | @join ll lr hll hlr =>
    have keepLL := cacheKeep P ll hll
    have keepLR := cacheKeep P lr hlr
    by_cases hSingle : height lr ≤ height ll
    · simp only [rotateRightWith, rotateRight, join, ite_eq_left hSingle]
      exact editLimit (cacheJoin h keepLL (cacheJoin h keepLR keepB)) (by decide)
    · cases hlr with
      | nil =>
        simp only [rotateRightWith, rotateRight, join, ite_eq_right hSingle]
        exact editLimit (cacheJoin h (cacheKeep P _ (.join hll .nil)) keepB) (by decide)
      | leaf u =>
        simp only [rotateRightWith, rotateRight, join, ite_eq_right hSingle]
        exact editLimit (cacheJoin h (cacheKeep P _ (.join hll (.leaf u))) keepB) (by decide)
      | @join lrl lrr hrl hrr =>
        have hCond : ¬ height (.branch lrl lrr (MeetingTree.combine P lrl.root lrr.root)) ≤ height ll := hSingle
        simp only [rotateRightWith, rotateRight, join, ite_eq_right hCond]
        exact cacheJoin h (cacheJoin h keepLL (cacheKeep P lrl hrl)) (cacheJoin h (cacheKeep P lrr hrr) keepB)

private theorem rotateLeftWith_ref {P : Input n} {rebuild : Rebuild n} (h : RebuildSpec P rebuild)
    (a b : Tree n) (ha : Valid P a) (hb : Valid P b) :
    CacheEdit P (rotateLeftWith rebuild a b) (rotateLeft P a b) 12600024 := by
  have keepA := cacheKeep P a ha
  cases hb with
  | nil => exact editLimit (cacheJoin h keepA (cacheKeep P _ .nil)) (by decide)
  | leaf u => exact editLimit (cacheJoin h keepA (cacheKeep P _ (.leaf u))) (by decide)
  | @join rl rr hrl hrr =>
    have keepRL := cacheKeep P rl hrl
    have keepRR := cacheKeep P rr hrr
    by_cases hSingle : height rl ≤ height rr
    · simp only [rotateLeftWith, rotateLeft, join, ite_eq_left hSingle]
      exact editLimit (cacheJoin h (cacheJoin h keepA keepRL) keepRR) (by decide)
    · cases hrl with
      | nil =>
        simp only [rotateLeftWith, rotateLeft, join, ite_eq_right hSingle]
        exact editLimit (cacheJoin h keepA (cacheKeep P _ (.join .nil hrr))) (by decide)
      | leaf u =>
        simp only [rotateLeftWith, rotateLeft, join, ite_eq_right hSingle]
        exact editLimit (cacheJoin h keepA (cacheKeep P _ (.join (.leaf u) hrr))) (by decide)
      | @join rll rlr hll hlr =>
        have hCond : ¬ height (.branch rll rlr (MeetingTree.combine P rll.root rlr.root)) ≤ height rr := hSingle
        simp only [rotateLeftWith, rotateLeft, join, ite_eq_right hCond]
        exact cacheJoin h (cacheJoin h keepA (cacheKeep P rll hll)) (cacheJoin h (cacheKeep P rlr hlr) keepRR)

private def balanceWith (rebuild : Rebuild n) (a b : Tree n) : Counted (Tree n) :=
  if height a = 0 then unchanged b
  else if height b = 0 then unchanged a
  else if height b + 1 < height a then rotateRightWith rebuild a b
  else if height a + 1 < height b then rotateLeftWith rebuild a b
  else joinEdited rebuild (unchanged a) (unchanged b)

private theorem balanceWith_ref {P : Input n} {rebuild : Rebuild n} (h : RebuildSpec P rebuild)
    (a b : Tree n) (ha : Valid P a) (hb : Valid P b) :
    CacheEdit P (balanceWith rebuild a b) (balance P a b) 12600024 := by
  by_cases hzA : height a = 0
  · simp only [balanceWith, balance, ite_eq_left hzA]
    exact editLimit (cacheKeep P b hb) (by decide)
  by_cases hzB : height b = 0
  · simp only [balanceWith, balance, ite_eq_right hzA, ite_eq_left hzB]
    exact editLimit (cacheKeep P a ha) (by decide)
  by_cases hR : height b + 1 < height a
  · simp only [balanceWith, balance, ite_eq_right hzA, ite_eq_right hzB, ite_eq_left hR]
    exact rotateRightWith_ref h a b ha hb
  by_cases hL : height a + 1 < height b
  · simp only [balanceWith, balance, ite_eq_right hzA, ite_eq_right hzB, ite_eq_right hR, ite_eq_left hL]
    exact rotateLeftWith_ref h a b ha hb
  simp only [balanceWith, balance, ite_eq_right hzA, ite_eq_right hzB, ite_eq_right hR, ite_eq_right hL]
  exact editLimit (cacheJoin h (cacheKeep P a ha) (cacheKeep P b hb)) (by decide)


private def balanceEdited (rebuild : Rebuild n) (a b : Counted (Tree n)) : Counted (Tree n) :=
  let result := balanceWith rebuild a.out b.out
  ⟨result.out, a.steps + b.steps + result.steps + 24⟩

private theorem balanceEdited_ref {P : Input n} {rebuild : Rebuild n} (h : RebuildSpec P rebuild)
    {a b : Counted (Tree n)} {x y : Tree n} {feeA feeB : ℕ}
    (ha : CacheEdit P a x feeA) (hb : CacheEdit P b y feeB) :
    CacheEdit P (balanceEdited rebuild a b) (balance P x y) (feeA + feeB + 12600048) := by
  let result := balanceWith rebuild a.out b.out
  have hResult : CacheEdit P result (balance P x y) 12600024 := by
    dsimp only [result]
    rw [ha.out, hb.out]
    exact balanceWith_ref h x y ha.valid hb.valid
  refine ⟨hResult.out, hResult.valid, ?_⟩
  change a.steps + b.steps + result.steps + 24 ≤ _
  have := ha.steps
  have := hb.steps
  have := hResult.steps
  omega

def insertAtWith (rebuild : Tree n → Tree n → Counted (Tree n)) (u : Fin n) : Tree n → Nat → Counted (Tree n)
  | .nil, _ => ⟨.leaf u, 16⟩
  | .leaf v, i =>
    if i = 0 then joinEdited rebuild (unchanged (.leaf u)) (unchanged (.leaf v))
    else joinEdited rebuild (unchanged (.leaf v)) (unchanged (.leaf u))
  | .branch a b _, i =>
    if i ≤ size a then balanceEdited rebuild (insertAtWith rebuild u a i) (unchanged b)
    else balanceEdited rebuild (unchanged a) (insertAtWith rebuild u b (i-size a))

private theorem insertAtWith_cache_ref {P : Input n} {rebuild : Rebuild n} (h : RebuildSpec P rebuild) (u : Fin n)
    {t : Tree n} (ht : Valid P t) (i : ℕ) :
    CacheEdit P (insertAtWith rebuild u t i) (insertAt P u t i).out (100000*(insertAt P u t i).steps) := by
  induction ht generalizing i with
  | nil => exact ⟨rfl, .leaf u, by change 16 ≤ 100000*16; decide⟩
  | leaf v =>
    by_cases hi : i = 0
    · simp only [insertAtWith, insertAt, ite_eq_left hi]
      exact editLimit (cacheJoin h (cacheKeep P _ (.leaf u)) (cacheKeep P _ (.leaf v))) (by decide)
    · simp only [insertAtWith, insertAt, ite_eq_right hi]
      exact editLimit (cacheJoin h (cacheKeep P _ (.leaf v)) (cacheKeep P _ (.leaf u))) (by decide)
  | @join a b ha hb ihA ihB =>
    by_cases hLeft : i ≤ size a
    · simp only [insertAtWith, insertAt, MeetingTree.join, ite_eq_left hLeft]
      exact editLimit (balanceEdited_ref h (ihA i) (cacheKeep P b hb)) (by simp only [Nat.mul_add]; omega)
    · simp only [insertAtWith, insertAt, MeetingTree.join, ite_eq_right hLeft]
      exact editLimit (balanceEdited_ref h (cacheKeep P a ha) (ihB (i-size a))) (by simp only [Nat.mul_add]; omega)

theorem insertAtWith_ref {P : Input n} (rebuild : Tree n → Tree n → Counted (Tree n))
    (hOut : ∀ {a b}, Valid P a → Valid P b → (rebuild a b).out = join P a b)
    (hFee : ∀ a b, (rebuild a b).steps ≤ 4200000) (u : Fin n) {t : Tree n} (ht : Valid P t) (i : ℕ) :
    (insertAtWith rebuild u t i).out = (insertAt P u t i).out ∧
      Valid P (insertAt P u t i).out ∧ (insertAtWith rebuild u t i).steps ≤ 100000*(insertAt P u t i).steps := by
  have h := insertAtWith_cache_ref ⟨hOut,hFee⟩ u ht i
  exact ⟨h.out,h.valid,h.steps⟩

def eraseAtWith (rebuild : Tree n → Tree n → Counted (Tree n)) : Tree n → Nat → Counted (Tree n)
  | .nil, _ | .leaf _, _ => ⟨.nil, 16⟩
  | .branch a b _, i =>
    if i < size a then balanceEdited rebuild (eraseAtWith rebuild a i) (unchanged b)
    else balanceEdited rebuild (unchanged a) (eraseAtWith rebuild b (i-size a))

private theorem eraseAtWith_cache_ref {P : Input n} {rebuild : Rebuild n} (h : RebuildSpec P rebuild)
    {t : Tree n} (ht : Valid P t) (i : ℕ) :
    CacheEdit P (eraseAtWith rebuild t i) (eraseAt P t i).out (100000*(eraseAt P t i).steps) := by
  induction ht generalizing i with
  | nil => exact ⟨rfl, .nil, by change 16 ≤ 100000*16; decide⟩
  | leaf _ => exact ⟨rfl, .nil, by change 16 ≤ 100000*16; decide⟩
  | @join a b ha hb ihA ihB =>
    by_cases hLeft : i < size a
    · simp only [eraseAtWith, eraseAt, MeetingTree.join, ite_eq_left hLeft]
      exact editLimit (balanceEdited_ref h (ihA i) (cacheKeep P b hb)) (by simp only [Nat.mul_add]; omega)
    · simp only [eraseAtWith, eraseAt, MeetingTree.join, ite_eq_right hLeft]
      exact editLimit (balanceEdited_ref h (cacheKeep P a ha) (ihB (i-size a))) (by simp only [Nat.mul_add]; omega)

theorem eraseAtWith_ref {P : Input n} (rebuild : Tree n → Tree n → Counted (Tree n))
    (hOut : ∀ {a b}, Valid P a → Valid P b → (rebuild a b).out = join P a b)
    (hFee : ∀ a b, (rebuild a b).steps ≤ 4200000) {t : Tree n} (ht : Valid P t) (i : ℕ) :
    (eraseAtWith rebuild t i).out = (eraseAt P t i).out ∧
      Valid P (eraseAt P t i).out ∧ (eraseAtWith rebuild t i).steps ≤ 100000*(eraseAt P t i).steps := by
  have h := eraseAtWith_cache_ref ⟨hOut,hFee⟩ ht i
  exact ⟨h.out,h.valid,h.steps⟩

end ConvexLean.BalancedStatus