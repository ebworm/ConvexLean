import ConvexLean.Projection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Extend an input while preserving its points and general position. -/

namespace ConvexLean.InputPadding

noncomputable section

open scoped BigOperators

variable {n : ℕ}

def farX (P : Input n) : ℝ := (∑ i : Fin n, |(P.pt i).1|) + 1

def farPoint (P : Input n) : Point :=
  (farX P, (∑ ij : Fin n × Fin n, |height (P.pt ij.1) (P.pt ij.2) (farX P)|) + 1)

private theorem below_farX (P : Input n) (i : Fin n) : (P.pt i).1 < farX P := by
  have h := Finset.single_le_sum (f := fun i : Fin n => |(P.pt i).1|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  unfold farX
  linarith only [h, le_abs_self (P.pt i).1]

private theorem below_farPoint (P : Input n) (a b : Fin n) :
    height (P.pt a) (P.pt b) (farX P) < (farPoint P).2 := by
  have h := Finset.single_le_sum (f := fun ij : Fin n × Fin n =>
    |height (P.pt ij.1) (P.pt ij.2) (farX P)|) (fun j _ => abs_nonneg _) (Finset.mem_univ (a, b))
  unfold farPoint
  linarith only [h, le_abs_self (height (P.pt a) (P.pt b) (farX P))]

private theorem far_turn (P : Input n) {a b : Fin n} (hab : a ≠ b) :
    orient (P.pt a) (P.pt b) (farPoint P) ≠ 0 := by
  by_cases h : (P.pt b).1 = (P.pt a).1
  · have hy : (P.pt b).2 ≠ (P.pt a).2 := fun he => hab ((P.distinct (Prod.ext h he)).symm)
    have hx : (farPoint P).1 ≠ (P.pt a).1 := (below_farX P a).ne'
    unfold orient
    rw [h, sub_self, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero (sub_ne_zero.mpr hy) (sub_ne_zero.mpr hx)
  · rw [orient_eq_height h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr (below_farPoint P a b).ne')

def adjoin (P : Input n) : Input (n + 1) where
  pt := Fin.lastCases (farPoint P) P.pt
  distinct := by
    intro a b he
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast b =>
        have h := congrArg Prod.fst he
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact ((below_farX P b).ne' h).elim
    | cast a =>
      cases b using Fin.lastCases with
      | last =>
        have h := congrArg Prod.fst he
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact ((below_farX P a).ne h).elim
      | cast b =>
        simp only [Fin.lastCases_castSucc] at he
        exact congrArg Fin.castSucc (P.distinct he)

@[simp] theorem adjoin_point (P : Input n) (i : Fin n) : (adjoin P).pt i.castSucc = P.pt i := by simp [adjoin]

@[simp] theorem adjoin_last (P : Input n) : (adjoin P).pt (Fin.last n) = farPoint P := by simp [adjoin]

theorem adjoin_generalPosition (P : Input n) (hGP : Projection.GeneralPosition P) :
    Projection.GeneralPosition (adjoin P) := by
  intro a b c hab hac hbc
  cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> cases c using Fin.lastCases
  all_goals first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim | skip
  all_goals simp only [adjoin_point, adjoin_last]
  · rw [orient_cycle]
    exact far_turn P (fun h => hbc (congrArg Fin.castSucc h))
  · rw [orient_swap_last, neg_ne_zero]
    exact far_turn P (fun h => hac (congrArg Fin.castSucc h))
  · exact far_turn P (fun h => hab (congrArg Fin.castSucc h))
  · exact hGP _ _ _ (fun h => hab (congrArg Fin.castSucc h))
      (fun h => hac (congrArg Fin.castSucc h)) (fun h => hbc (congrArg Fin.castSucc h))

structure Extended (P : Input n) (m : ℕ) where
  input : Input m
  embed : Fin n ↪ Fin m
  points : ∀ a, input.pt (embed a) = P.pt a
  generalPosition : Projection.GeneralPosition input

def extend (P : Input n) (hGP : Projection.GeneralPosition P) : (t : ℕ) → Extended P (n + t)
  | 0 => ⟨P, Function.Embedding.refl _, fun _ => rfl, hGP⟩
  | t + 1 =>
    let smaller := extend P hGP t
    ⟨adjoin smaller.input, smaller.embed.trans Fin.castSuccEmb,
      by
        intro a
        change (adjoin smaller.input).pt (smaller.embed a).castSucc = P.pt a
        rw [adjoin_point, smaller.points],
      adjoin_generalPosition smaller.input smaller.generalPosition⟩

end
end ConvexLean.InputPadding
