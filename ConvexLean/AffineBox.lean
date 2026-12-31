import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-! Interpolation of a separately affine expression on a finite unit box. -/

namespace ConvexLean.AffineBox

open scoped BigOperators

variable {I J : Type*} [DecidableEq I]

def SeparatelyAffine (f : (I → ℝ) → ℝ) : Prop :=
  ∀ (x : I → ℝ) (i : I) (t : ℝ), f (Function.update x i t) =
    (1 - t) * f (Function.update x i 0) + t * f (Function.update x i 1)

theorem SeparatelyAffine.mul_const {f : (I → ℝ) → ℝ} (h : SeparatelyAffine f) (c : ℝ) :
    SeparatelyAffine (fun x => c * f x) := by
  intro x i t
  dsimp only
  rw [h x i t]
  ring

theorem SeparatelyAffine.add {f g : (I → ℝ) → ℝ}
    (hf : SeparatelyAffine f) (hg : SeparatelyAffine g) : SeparatelyAffine (fun x => f x + g x) := by
  intro x i t
  dsimp only
  rw [hf x i t, hg x i t]
  ring

theorem SeparatelyAffine.sub {f g : (I → ℝ) → ℝ}
    (hf : SeparatelyAffine f) (hg : SeparatelyAffine g) : SeparatelyAffine (fun x => f x - g x) := by
  intro x i t
  dsimp only
  rw [hf x i t, hg x i t]
  ring

theorem product (s : Finset I) : SeparatelyAffine (fun x => ∏ j ∈ s, x j) := by
  intro x i t
  dsimp only
  by_cases hi : i ∈ s
  · have hp (r : ℝ) : (∏ j ∈ s, Function.update x i r j) = r * ∏ j ∈ s.erase i, x j := by
      rw [← Finset.mul_prod_erase s _ hi, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl (fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
    rw [hp, hp, hp]
    ring
  · have hp (r : ℝ) : (∏ j ∈ s, Function.update x i r j) = ∏ j ∈ s, x j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      exact Function.update_of_ne hji _ _
    rw [hp, hp, hp]
    ring

theorem sum (s : Finset J) (f : J → (I → ℝ) → ℝ) (h : ∀ j ∈ s, SeparatelyAffine (f j)) :
    SeparatelyAffine (fun x => ∑ j ∈ s, f j x) := by
  intro x i t
  calc
    _ = ∑ j ∈ s, ((1 - t) * f j (Function.update x i 0) + t * f j (Function.update x i 1)) :=
      Finset.sum_congr rfl fun j hj => h j hj x i t
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Checking all zero-one choices suffices for a separately affine inequality. -/
theorem nonpos_of_corners [Fintype I] {f : (I → ℝ) → ℝ} (hf : SeparatelyAffine f)
    (hc : ∀ x, (∀ i, x i = 0 ∨ x i = 1) → f x ≤ 0)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : f x ≤ 0 := by
  have aux (s : Finset I) : ∀ y : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) →
      (∀ i, i ∉ s → y i = 0 ∨ y i = 1) → f y ≤ 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun y _ hy => hc y (fun i => hy i (by simp))
    | @insert a s ha ih =>
      intro y hy hOuter
      have hEndpoint (t : ℝ) (ht : t = 0 ∨ t = 1) : f (Function.update y a t) ≤ 0 := by
        apply ih
        · intro j
          by_cases hj : j = a
          · subst j
            rw [Function.update_self]
            rcases ht with rfl | rfl
            · exact ⟨le_rfl, zero_le_one⟩
            · exact ⟨zero_le_one, le_rfl⟩
          · simpa [Function.update_of_ne hj] using hy j
        · intro j hj
          by_cases he : j = a
          · subst j
            simpa using ht
          · rw [Function.update_of_ne he]
            exact hOuter j (by simp [hj, he])
      have hRep := hf y a (y a)
      rw [Function.update_eq_self] at hRep
      rw [hRep]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy a).2) (hEndpoint 0 (Or.inl rfl)))
        (mul_nonpos_of_nonneg_of_nonpos (hy a).1 (hEndpoint 1 (Or.inr rfl)))
  exact aux Finset.univ x hx (fun i hi => (hi (Finset.mem_univ i)).elim)

end ConvexLean.AffineBox
