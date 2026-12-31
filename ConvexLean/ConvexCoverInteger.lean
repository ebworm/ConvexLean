import ConvexLean.ConvexCoverWords
import ConvexLean.OrdinaryCompleteComplexity

namespace ConvexLean.ConvexCover

open Cost StartWindows

noncomputable section

variable {n : Nat}

theorem Compact.readsInteger {P : Input n} {xs : Polygon n} (B : Compact P xs)
    (x y : Fin n → ℤ) (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) (i : Fin xs.length) :
    ((x ∘ B.origin) i : ℝ) = (B.input.pt i).1 ∧ ((y ∘ B.origin) i : ℝ) = (B.input.pt i).2 := by
  rw [B.reads]
  exact hxy _

/-- Each greedy round runs the actual integer solver on its compacted
    input, keeping the original integer coordinates through the index map. -/
def integerOracle (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Oracle P where
  choose xs hx :=
    let B := compact P xs hx
    let best := OrdinaryCutSolver.runInteger B.input (x ∘ B.origin) (y ∘ B.origin) (B.readsInteger x y hxy)
    ⟨best.out.map B.origin,best.steps+16*xs.length+8⟩
  correct xs hx := (compact P xs hx).lift_optimal (OrdinaryCutSolver.runInteger_optimal _ _ _ _)

def solveInteger (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Counted (List (Polygon n)) :=
  solve (integerOracle P x y hxy)

theorem solveInteger_covers (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    Covers P Finset.univ ((solveInteger P x y hxy).out.map List.toFinset) :=
  solve_covers (integerOracle P x y hxy)

theorem solveInteger_harmonic (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) :
    ((solveInteger P x y hxy).out.length : ℚ) ≤
      (minimum P : ℚ)*harmonic (maximum (integerOracle P x y hxy)) :=
  solve_harmonic (integerOracle P x y hxy)

private def integerSolverFactor : ℝ :=
  500000*(100000*(44215200*FastOrdinary.selectionFactor+63181464))

def integerCoverFactor : ℝ := 8*integerSolverFactor+200

private theorem integerSolverFactor_nonneg : 0 ≤ integerSolverFactor := by
  norm_num [integerSolverFactor,FastOrdinary.selectionFactor]

private theorem shifted_short_profile (r : Nat) (hr : 0 < r) :
    ShortStarts.paperRate (r+1) (wordBits r) ≤ 8*profile .shortWords r := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hCmp : ((r+1 : ℕ) : ℝ) ≤ 2*(r : ℝ) := by push_cast; linarith
  have hPow : ((r+1 : ℕ) : ℝ)^(7/3 : ℝ) ≤ 8*(r : ℝ)^(7/3 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hCmp (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ (r : ℝ))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hE := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (7/3 : ℝ) ≤ 3)
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl,Real.rpow_natCast,show (2 : ℝ)^3 = 8 by norm_num] using hE
  simpa only [profile_short,ShortStarts.paperRate,mul_assoc] using mul_le_mul_of_nonneg_right hPow
    (Real.rpow_nonneg (by positivity : 0 ≤ (wordBits r : ℝ)) (5/3))

private theorem square_le_short_profile (r : Nat) (hr : 0 < r) : (r : ℝ)^2 ≤ profile .shortWords r := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hBits : (1 : ℝ) ≤ wordBits r := by exact_mod_cast wordBits_pos r
  have hPoint := Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (2 : ℝ) ≤ 7/3)
  have hWord := Real.one_le_rpow hBits (by norm_num : (0 : ℝ) ≤ 5/3)
  rw [profile_short,ShortStarts.paperRate,Real.rpow_two] at *
  simpa using mul_le_mul hPoint hWord (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (r : ℝ)^(7/3 : ℝ))

private theorem setup_short_profile (r : Nat) (hr : 0 < r) :
    ((16*r+8+roundOverhead r : Nat) : ℝ) ≤ 200*profile .shortWords r := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (r : ℝ) ≤ (r : ℝ)^2 := by nlinarith [sq_nonneg ((r : ℝ)-1)]
  have hSq : ((r : ℝ)+1)^2 ≤ 4*(r : ℝ)^2 := by
    have hS : (r : ℝ)+1 ≤ 2*(r : ℝ) := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ)+1) hS 2]
  calc
    _ ≤ 200*(r : ℝ)^2 := by unfold roundOverhead; push_cast; nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (square_le_short_profile r hr) (by norm_num)

private theorem integer_round (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (xs : Polygon n) (hx : xs.Nodup) (hr : 0 < xs.length) :
    ((((integerOracle P x y hxy).choose xs hx).steps+roundOverhead xs.length : Nat) : ℝ) ≤
      integerCoverFactor*profile .shortWords xs.length := by
  let B := compact P xs hx
  have hSolve := OrdinaryCutSolver.runInteger_paper B.input (x ∘ B.origin) (y ∘ B.origin) (B.readsInteger x y hxy)
  have hShift := mul_le_mul_of_nonneg_left (shifted_short_profile xs.length hr) integerSolverFactor_nonneg
  have hWork := hSolve.trans hShift
  have hSetup := setup_short_profile xs.length hr
  change (((OrdinaryCutSolver.runInteger B.input (x ∘ B.origin) (y ∘ B.origin) (B.readsInteger x y hxy)).steps+
      16*xs.length+8+roundOverhead xs.length : Nat) : ℝ) ≤ _
  rw [show ∀ a b c d : Nat, a+b+c+d = a+(b+c+d) by intros; omega,Nat.cast_add]
  calc
    _ ≤ integerSolverFactor*(8*profile .shortWords xs.length)+200*profile .shortWords xs.length := add_le_add hWork hSetup
    _ = _ := by unfold integerCoverFactor; ring

def integerRate (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) : Rate (integerOracle P x y hxy) := by
  let base := fastRate P .shortWords
  let scale := integerCoverFactor/(coverFactor .shortWords)
  have hCover : 0 < coverFactor .shortWords := by norm_num [coverFactor,solverFactor,FastOrdinary.selectionFactor]
  have hScale : 0 ≤ scale := div_nonneg (by unfold integerCoverFactor; linarith [integerSolverFactor_nonneg]) hCover.le
  have hFee (r : Nat) : scale*base.fee r = integerCoverFactor*profile .shortWords r := by
    change (integerCoverFactor/coverFactor .shortWords)*(coverFactor .shortWords*profile .shortWords r) = _
    rw [← mul_assoc,div_mul_cancel₀ _ hCover.ne']
  refine ⟨fun r => scale*base.fee r,fun r => mul_nonneg hScale (base.nonneg r),?_,?_⟩
  · intro r m hr hm
    calc
      _ ≤ scale*((r : ℝ)*(base.fee m/m)) := mul_le_mul_of_nonneg_left (base.scaled hr hm) hScale
      _ = _ := by ring
  · intro xs hx hr
    rw [hFee]
    exact integer_round P x y hxy xs hx hr

theorem solveInteger_steps (P : Input n) (x y : Fin n → ℤ)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2) (hn : 0 < n) :
    ((solveInteger P x y hxy).steps : ℝ) ≤
      2+(minimum P : ℝ)*(integerCoverFactor*ShortStarts.paperRate n (wordBits n)) := by
  have h := solve_weighted_steps (integerOracle P x y hxy) (integerRate P x y hxy) hn
  have hCover : 0 < coverFactor .shortWords := by norm_num [coverFactor,solverFactor,FastOrdinary.selectionFactor]
  change _ ≤ 2+(minimum P : ℝ)*(integerCoverFactor*profile .shortWords n)
  change _ ≤ 2+(minimum P : ℝ)*((integerCoverFactor/coverFactor .shortWords)*(coverFactor .shortWords*profile .shortWords n)) at h
  have hScale : (integerCoverFactor/coverFactor .shortWords)*(coverFactor .shortWords*profile .shortWords n) =
      integerCoverFactor*profile .shortWords n := by rw [← mul_assoc,div_mul_cancel₀ _ hCover.ne']
  rwa [hScale] at h

end
end ConvexLean.ConvexCover
