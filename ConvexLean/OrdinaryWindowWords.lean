import ConvexLean.OrdinaryInitialWords
import ConvexLean.OrdinaryWordAgenda

/-! Use the integer event agenda in every window of the ordinary solver. -/
namespace ConvexLean.OrdinaryWindowWords

open Cost (Counted)
open StartWindows (wordBits)

noncomputable section

variable {n : ℕ}

def runInteger (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Counted (List (Fin n)) :=
  let d := EmptySparseWords.integerCoordinatesRun x y
  let result := OrdinaryInitialWords.runWithWindows P d.out (EmptySparseWords.integerCoordinates_realizes P x y hxy)
    (OrdinaryWordAgenda.window d.out)
  ⟨result.out, d.steps + result.steps + 4⟩

theorem runInteger_ref (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (runInteger P x y hxy).out = (OrdinaryInitialWords.runInteger P x y hxy).out ∧
      (runInteger P x y hxy).steps ≤ 100000 * (OrdinaryInitialWords.runInteger P x y hxy).steps := by
  let d := EmptySparseWords.integerCoordinatesRun x y
  let hd := EmptySparseWords.integerCoordinates_realizes P x y hxy
  let new := OrdinaryInitialWords.runWithWindows P d.out hd (OrdinaryWordAgenda.window d.out)
  let old := OrdinaryInitialWords.run P d.out hd
  have h := OrdinaryInitialWords.runWithWindows_ref P d.out hd (OrdinaryWordAgenda.window d.out) 100000
    (by decide) (OrdinaryWordAgenda.window_ref P d.out hd)
  have hSteps : new.steps ≤ 100000 * old.steps := h.2
  refine ⟨h.1, ?_⟩
  change d.steps + new.steps + 4 ≤ 100000 * (d.steps + old.steps + 4)
  omega

theorem runInteger_out (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    (runInteger P x y hxy).out = (FastOrdinary.run P .shortWords).out :=
  (runInteger_ref P x y hxy).1.trans (OrdinaryInitialWords.runInteger_out P x y hxy)

theorem runInteger_optimal (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Optimal P (runInteger P x y hxy).out :=
  (runInteger_out P x y hxy).symm ▸ FastOrdinary.run_optimal P .shortWords

theorem runInteger_paper (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    ((runInteger P x y hxy).steps : ℝ) ≤ (100000 * (44215200 * FastOrdinary.selectionFactor + 63181464)) *
      ShortStarts.paperRate (n + 1) (wordBits n) := by
  have hSteps : ((runInteger P x y hxy).steps : ℝ) ≤ 100000 * ((OrdinaryInitialWords.runInteger P x y hxy).steps : ℝ) := by
    exact_mod_cast (runInteger_ref P x y hxy).2
  apply hSteps.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (OrdinaryInitialWords.runInteger_paper P x y hxy)
    (show (0 : ℝ) ≤ 100000 by norm_num)

end
end ConvexLean.OrdinaryWindowWords
