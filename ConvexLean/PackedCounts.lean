import Init.Data.Nat.Div.Lemmas
import Init.Omega

/-! Positional arithmetic for the two-copy count accumulator in Lemma 8.3.
The least significant digit comes first. Digit extraction below states the
mathematical specification of division and remainder. -/

namespace ConvexLean.PackedCounts

def pack (base : Nat) (digits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | width + 1 => digits 0 + base * pack base (fun i => digits (i + 1)) width

theorem pack_congr (base width : Nat) {f g : Nat → Nat}
    (h : ∀ i < width, f i = g i) : pack base f width = pack base g width := by
  induction width generalizing f g with
  | zero => rfl
  | succ width ih =>
    rw [pack, pack, h 0 (by omega)]
    rw [ih (fun i hi => h (i + 1) (by omega))]

theorem pack_add (base width : Nat) (f g : Nat → Nat) :
    pack base (fun i => f i + g i) width = pack base f width + pack base g width := by
  induction width generalizing f g with
  | zero => rfl
  | succ width ih =>
    simp only [pack, ih, Nat.mul_add]
    omega

theorem pack_scale (base width scale : Nat) (f : Nat → Nat) :
    pack base (fun i => scale * f i) width = scale * pack base f width := by
  induction width generalizing f with
  | zero => simp [pack]
  | succ width ih =>
    simp only [pack, ih, Nat.mul_add]
    rw [Nat.mul_left_comm base scale]

theorem pack_split (base pre post : Nat) (digits : Nat → Nat) :
    pack base digits (pre + post) =
      pack base digits pre + base ^ pre * pack base (fun i => digits (pre + i)) post := by
  induction pre generalizing digits with
  | zero => simp [pack]
  | succ pre ih =>
    simp only [Nat.succ_add, pack, ih, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc]
    simp only [Nat.succ_eq_add_one, Nat.add_assoc]

/-- Digits individually below the radix produce a word below the next power. -/
theorem pack_lt_pow (base width : Nat) (digits : Nat → Nat)
    (h : ∀ i < width, digits i < base) : pack base digits width < base ^ width := by
  induction width generalizing digits with
  | zero => exact Nat.zero_lt_succ 0
  | succ width ih =>
    have ht := ih (fun i => digits (i + 1)) (fun i hi => h (i + 1) (by omega))
    have hhead := h 0 (by omega)
    have hmul := Nat.mul_le_mul_left base (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hmul
    rw [pack, Nat.pow_succ']
    omega

theorem pack_mod_prefix (base pre post : Nat) (digits : Nat → Nat)
    (h : ∀ i < pre, digits i < base) :
    pack base digits (pre + post) % base ^ pre = pack base digits pre := by
  rw [pack_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt_pow base pre digits h)]

theorem pack_div_prefix (base pre post : Nat) (digits : Nat → Nat) (hb : 0 < base)
    (h : ∀ i < pre, digits i < base) :
    pack base digits (pre + post) / base ^ pre =
      pack base (fun i => digits (pre + i)) post := by
  rw [pack_split, Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
    Nat.div_eq_of_lt (pack_lt_pow base pre digits h), Nat.zero_add]

theorem pack_digit (base width i : Nat) (digits : Nat → Nat) (hb : 0 < base)
    (h : ∀ j < width, digits j < base) (hi : i < width) :
    (pack base digits width / base ^ i) % base = digits i := by
  obtain ⟨rest, hwidth⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  have hd := h i hi
  have hh (j : Nat) (hj : j < i) := h j (by omega)
  rw [show width = i + (rest + 1) by omega, pack_div_prefix _ _ _ _ hb hh,
    pack, Nat.add_mul_mod_self_left]
  simpa using Nat.mod_eq_of_lt hd

theorem pack_snoc (base width : Nat) (digits : Nat → Nat) :
    pack base digits (width + 1) = pack base digits width + base ^ width * digits width := by
  rw [pack_split]
  simp [pack]

/-- Multiplication by the radix shifts the length of every count in a lane.
    The old top digit must vanish to prevent overflow into the next lane. -/
theorem pack_shift (base width : Nat) (digits : Nat → Nat) (htop : digits width = 0) :
    pack base (fun i => if i = 0 then 0 else digits (i - 1)) (width + 1) =
      base * pack base digits (width + 1) := by
  rw [pack_snoc base width digits, htop, Nat.mul_zero, Nat.add_zero, pack]
  simp

theorem pack_length_shift (base width marks : Nat) (digits : Nat → Nat → Nat)
    (htop : ∀ i < marks, digits i width = 0) :
    pack (base ^ (width + 1))
        (fun i => pack base (fun j => if j = 0 then 0 else digits i (j - 1)) (width + 1)) marks =
      base * pack (base ^ (width + 1)) (fun i => pack base (digits i) (width + 1)) marks := by
  rw [← pack_scale]
  exact pack_congr _ _ fun i hi => pack_shift base width (digits i) (htop i hi)

theorem pack_pos_iff (base width : Nat) (digits : Nat → Nat) (hb : 0 < base) :
    0 < pack base digits width ↔ ∃ i, i < width ∧ 0 < digits i := by
  induction width generalizing digits with
  | zero => simp [pack]
  | succ width ih =>
    constructor
    · intro h
      by_cases hfirst : digits 0 = 0
      · have htail : 0 < pack base (fun i => digits (i + 1)) width := by
          apply Nat.pos_of_ne_zero
          intro hz
          simp [pack, hfirst, hz] at h
        obtain ⟨i, hi, hp⟩ := (ih _).mp htail
        exact ⟨i + 1, by omega, hp⟩
      · exact ⟨0, Nat.zero_lt_succ _, Nat.pos_of_ne_zero hfirst⟩
    · rintro ⟨i, hi, hp⟩
      cases i with
      | zero =>
        rw [pack]
        omega
      | succ i =>
        have hp' := (ih (fun j => digits (j + 1))).mpr ⟨i, by omega, hp⟩
        have hmul := Nat.mul_pos hb hp'
        rw [pack]
        omega

/-- Power comparisons recover the largest occupied length slot. -/
theorem pack_threshold_iff (base width k : Nat) (digits : Nat → Nat) (hb : 0 < base)
    (hbound : ∀ i < width, digits i < base) (hk : k ≤ width) :
    base ^ k ≤ pack base digits width ↔ ∃ i, k ≤ i ∧ i < width ∧ 0 < digits i := by
  obtain ⟨post, hwidth⟩ := Nat.exists_eq_add_of_le hk
  have hpre := pack_lt_pow base k digits (fun i hi => hbound i (by omega))
  let higher := pack base (fun i => digits (k + i)) post
  have he : pack base digits width = pack base digits k + base ^ k * higher := by
    rw [hwidth, pack_split]
  have hpos : base ^ k ≤ pack base digits width ↔ 0 < higher := by
    constructor
    · intro h
      apply Nat.pos_of_ne_zero
      intro hz
      rw [he, hz, Nat.mul_zero, Nat.add_zero] at h
      omega
    · intro h
      have hm := Nat.mul_le_mul_left (base ^ k) h
      rw [Nat.mul_one] at hm
      rw [he]
      omega
  rw [hpos, pack_pos_iff _ _ _ hb]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨k + i, by omega, by omega, hp⟩
  · rintro ⟨i, hki, hi, hp⟩
    exact ⟨i - k, by omega, by simpa only [Nat.add_sub_of_le hki] using hp⟩

/-- The paper's radix exceeds its per-digit upper bound. The premise on
    `bits` holds for the chosen ceiling of the logarithm of `2*n`. -/
theorem walk_bound_lt_radix (n marks U bits : Nat) (hmarks : marks ≤ n ^ 3)
    (hbits : 0 < bits) (hn : 2 * n ≤ 2 ^ bits) :
    marks * (2 * n) ^ (4 * U) < 2 ^ (16 * (U + 1) * bits) := by
  have hn' : n ≤ 2 ^ bits := by omega
  have hr := Nat.le_trans hmarks (Nat.pow_le_pow_left hn' 3)
  have hR := Nat.pow_le_pow_left hn (4 * U)
  have he : bits * (3 + 4 * U) < 16 * (U + 1) * bits := by
    rw [Nat.mul_comm bits]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hbits
  calc
    marks * (2 * n) ^ (4 * U) ≤ (2 ^ bits) ^ 3 * (2 ^ bits) ^ (4 * U) :=
      Nat.mul_le_mul hr hR
    _ = 2 ^ (bits * (3 + 4 * U)) := by rw [Nat.pow_mul 2 bits (3 + 4 * U), Nat.pow_add]
    _ < 2 ^ (16 * (U + 1) * bits) := Nat.pow_lt_pow_right (by decide) he

end ConvexLean.PackedCounts
