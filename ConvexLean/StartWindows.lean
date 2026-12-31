import ConvexLean.DriverCorrectness
import Mathlib.Data.Finset.Max

/-! Rank windows and the fixed dense-offset argument of Lemma 8.1. -/
noncomputable section
namespace ConvexLean.StartWindows

variable {n : Nat}

/-- Horizontal rank with value zero outside the reference chain. Every use
    of `rankAt` in the density conclusion is within the valid index range. -/
def rankAt {a n : Nat} (ranks : Fin (a + 1) → Fin n) (i : Nat) : Nat :=
  if hi : i < a + 1 then (ranks ⟨i, hi⟩).val else 0

/-- One offset works for all scales. Maximize the excess rank over the
    per-edge budget and start immediately after that position. -/
theorem exists_dense_offset {a n d U limit : Nat} (ranks : Fin (a + 1) → Fin n)
    (hU : 32 ≤ U) (hLong : U / 2 ≤ a) (hBudget : n ≤ d * U) (hLimit : limit ≤ U / 8) :
    ∃ i, 0 < i ∧ i ≤ U / 8 ∧ i + 2 * limit ≤ a ∧
      ∀ t, 1 ≤ t → t ≤ limit → rankAt ranks (i + 2 * t) ≤ rankAt ranks (i - 1) + 64 * d * t := by
  let first : Fin (a + 1) := ⟨0, by omega⟩
  let score (j : Fin (a + 1)) : ℤ := (ranks j).val - (16 * d * j.val : Nat)
  obtain ⟨j, _, hMax⟩ := (Finset.univ : Finset (Fin (a + 1))).exists_max_image score
    ⟨first, Finset.mem_univ _⟩
  let i := j.val + 1
  have hFirst := hMax first (Finset.mem_univ first)
  have hJRank := (ranks j).isLt
  have hSpend : 16 * d * j.val < n := by
    change ((ranks first).val : ℤ) - ((16 * d * 0 : Nat) : ℤ) ≤
      (ranks j).val - ((16 * d * j.val : Nat) : ℤ) at hFirst
    simp only [Nat.mul_zero, Nat.cast_zero, sub_zero] at hFirst
    omega
  have hComparison : d * (16 * j.val) < d * U := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm] using hSpend.trans_le hBudget
  have hSmall : 16 * j.val < U := by
    by_contra! hNo
    exact hComparison.not_ge (Nat.mul_le_mul_left d hNo)
  have hi : i ≤ U / 8 := by dsimp [i]; omega
  have hEnd : i + 2 * limit ≤ a := by omega
  refine ⟨i, by dsimp [i]; omega, hi, hEnd, ?_⟩
  intro t ht hscale
  let k : Fin (a + 1) := ⟨i + 2 * t, by omega⟩
  have hk : k.val = j.val + (2 * t + 1) := by dsimp [k, i]; omega
  have hCompare := hMax k (Finset.mem_univ k)
  change ((ranks k).val : ℤ) - ((16 * d * k.val : Nat) : ℤ) ≤
    (ranks j).val - ((16 * d * j.val : Nat) : ℤ) at hCompare
  rw [hk, Nat.mul_add, Nat.cast_add] at hCompare
  have hScale : 16 * d * (2 * t + 1) ≤ 64 * d * t := by
    calc
      _ ≤ 16 * d * (4 * t) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hDense : (ranks k).val ≤ (ranks j).val + 64 * d * t := by omega
  have hj' : rankAt ranks (i - 1) = (ranks j).val := by
    have hIdx : i - 1 = j.val := by simp [i]
    rw [hIdx]
    simp [rankAt, j.isLt]
  have hk' : rankAt ranks (i + 2 * t) = (ranks k).val := by
    have hIdx : i + 2 * t < a + 1 := by omega
    simp [rankAt, hIdx, k]
  rw [hj', hk']
  exact hDense

/-- A mark's window is its own block and the following block, shortened
    automatically when the rank set ends. -/
def window (rank : Fin n → Nat) (width : Nat) (p : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => rank p / width ≤ rank v / width ∧ rank v / width ≤ rank p / width + 1

private theorem div_span {width start finish : Nat} (hWidth : 0 < width)
    (hOrder : start ≤ finish) (hSpan : finish ≤ start + width) :
    start / width ≤ finish / width ∧ finish / width ≤ start / width + 1 := by
  refine ⟨Nat.div_le_div_right hOrder, ?_⟩
  by_contra! hTooFar
  have hFar : (start / width + 2) * width ≤ finish :=
    (Nat.le_div_iff_mul_le hWidth).mp (by omega)
  have hMod := Nat.mod_lt start hWidth
  have hEq := Nat.mod_add_div start width
  rw [Nat.mul_comm width] at hEq
  simp only [Nat.add_mul, Nat.succ_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_add] at hFar
  omega

theorem mem_window_of_span (rank : Fin n → Nat) {p v : Fin n} {width : Nat}
    (hWidth : 0 < width) (hlo : rank p ≤ rank v) (hhi : rank v ≤ rank p + width) :
    v ∈ window rank width p := by
  simpa [window] using div_span hWidth hlo hhi

/-- Agreement outside the half-open interval `[i, i + span)`, recording
    equal lengths so both chains use the same position set. -/
def AgreesOutside {α : Type} (i span : Nat) (current reference : List α) : Prop :=
  current.length = reference.length ∧
    ∀ k, k < i ∨ i + span ≤ k → current[k]? = reference[k]?

theorem AgreesOutside.refl {α : Type} (i span : Nat) (xs : List α) : AgreesOutside i span xs xs :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem splice_outside {α : Type} {pre old new post : List α} (hLen : new.length = old.length)
    {k : Nat} (hOutside : k < pre.length ∨ pre.length + old.length ≤ k) :
    (pre ++ new ++ post)[k]? = (pre ++ old ++ post)[k]? := by
  rcases hOutside with hBefore | hAfter
  · have hn : k < (pre ++ new).length := by simp; omega
    have ho : k < (pre ++ old).length := by simp; omega
    rw [List.getElem?_append_left hn, List.getElem?_append_left ho,
      List.getElem?_append_left hBefore, List.getElem?_append_left hBefore]
  · have hn : (pre ++ new).length ≤ k := by simpa [hLen] using hAfter
    have ho : (pre ++ old).length ≤ k := by simpa using hAfter
    rw [List.getElem?_append_right hn, List.getElem?_append_right ho]
    simp [hLen]

theorem AgreesOutside.replace {α : Type} {i span : Nat} {pre old new post reference : List α}
    (h : AgreesOutside i span (pre ++ old ++ post) reference) (hLen : new.length = old.length)
    (hBefore : i ≤ pre.length) (hAfter : pre.length + old.length ≤ i + 2 * span) :
    AgreesOutside i (2 * span) (pre ++ new ++ post) reference := by
  constructor
  · simpa [List.length_append, hLen] using h.1
  · intro k hk
    have hPrev : k < i ∨ i + span ≤ k := by omega
    have hPiece : k < pre.length ∨ pre.length + old.length ≤ k := by omega
    exact (splice_outside hLen hPiece).trans (h.2 k hPrev)

theorem endpoint_unchanged {α : Type} {i t j : Nat} {current reference : List α}
    (h : AgreesOutside i t current reference) (hj : i ≤ j) :
    current[j + t]? = reference[j + t]? := h.2 _ (Or.inr (by omega))

theorem internal_next_position {i t j k : Nat} (hj : i ≤ j) (hEnd : j < i + t) (hk : k < t) :
    i ≤ j + k ∧ j + k < i + 2 * t := by omega

theorem rank_le_of_positions {α : Type} {rank : α → Nat} {current : List α}
    (hRanked : current.Pairwise fun a b => rank a ≤ rank b) {i j : Nat} (hij : i ≤ j)
    {u v : α} (hu : current[i]? = some u) (hv : current[j]? = some v) : rank u ≤ rank v := by
  obtain ⟨hi, hu⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨hj, hv⟩ := List.getElem?_eq_some_iff.mp hv
  have hlt : i ≤ j := hij
  rcases lt_or_eq_of_le hlt with hlt | rfl
  · have h := (List.pairwise_iff_getElem.mp hRanked) i j hi hj hlt
    simpa [hu, hv] using h
  · exact le_of_eq (congrArg rank (hu.symm.trans hv))

/-- The entire segment after the currently hit position is available in
    the mark's two-block window. Both landmark ranks come from the original
    optimum by the agreement invariant. -/
theorem piece_in_window (rank : Fin n → Nat) {i t j k width : Nat}
    {current reference : List (Fin n)} {p z left right : Fin n}
    (hAgree : AgreesOutside i t current reference)
    (hRanked : current.Pairwise fun a b => rank a ≤ rank b)
    (hPos : 0 < i) (hj : i ≤ j) (hjEnd : j < i + t) (hk : j ≤ k) (hkEnd : k ≤ j + t)
    (hp : current[j]? = some p) (hz : current[k]? = some z)
    (hLeft : reference[i - 1]? = some left) (hRight : reference[i + 2 * t]? = some right)
    (hWidth : 0 < width) (hDense : rank right ≤ rank left + width) : z ∈ window rank width p := by
  have hLeft' := (hAgree.2 (i - 1) (Or.inl (by omega))).trans hLeft
  have hRight' := (hAgree.2 (i + 2 * t) (Or.inr (by omega))).trans hRight
  have hL := rank_le_of_positions hRanked (by omega : i - 1 ≤ j) hLeft' hp
  have hP := rank_le_of_positions hRanked hk hp hz
  have hR := rank_le_of_positions hRanked (by omega : k ≤ i + 2 * t) hz hRight'
  exact mem_window_of_span rank hWidth hP (by omega)

end ConvexLean.StartWindows
