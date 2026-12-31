import ConvexLean.ConvexCoverRuntime

/-! Geometric subsolver charges telescope over the polygons removed by the greedy cover. -/

noncomputable section

namespace ConvexLean.ConvexCover

open Cost StartWindows

variable {n : ℕ}

private def pointExp : TestMethod → ℝ
  | .packed => 2
  | .shortWords => 7/3

private def wordExp : TestMethod → ℝ
  | .packed => 2
  | .shortWords => 5/3

def solverFactor : TestMethod → ℝ
  | .packed => 656000000*FastOrdinary.selectionFactor+3500
  | .shortWords => 22107600*FastOrdinary.selectionFactor+3500

def coverFactor (method : TestMethod) : ℝ := 8*solverFactor method+200

def profile (method : TestMethod) (r : ℕ) : ℝ :=
  (r : ℝ)^(pointExp method)*(wordBits r : ℝ)^(wordExp method)

theorem profile_packed (r : ℕ) :
    profile .packed r = PackedCounts.PackedStarts.paperRate r (wordBits r) := by
  simp only [profile,pointExp,wordExp,PackedCounts.PackedStarts.paperRate,Real.rpow_two]

theorem profile_short (r : ℕ) :
    profile .shortWords r = ShortStarts.paperRate r (wordBits r) := rfl

private theorem pointExp_bounds (method : TestMethod) : 2 ≤ pointExp method ∧ pointExp method ≤ 3 := by
  cases method <;> norm_num [pointExp]

private theorem wordExp_nonneg (method : TestMethod) : 0 ≤ wordExp method := by
  cases method <;> norm_num [wordExp]

private theorem solverFactor_nonneg (method : TestMethod) : 0 ≤ solverFactor method := by
  cases method <;> norm_num [solverFactor,FastOrdinary.selectionFactor]

private theorem coverFactor_nonneg (method : TestMethod) : 0 ≤ coverFactor method :=
  add_nonneg (mul_nonneg (by norm_num) (solverFactor_nonneg _)) (by norm_num)

private theorem wordBits_mono {r n : ℕ} (hr : 0 < r) (h : r ≤ n) : wordBits r ≤ wordBits n := by
  have hr' : 2*r-1 ≠ 0 := by omega
  have hn' : 2*n-1 ≠ 0 := by omega
  have hLe : 2*r-1 ≤ 2*n-1 := by omega
  exact Nat.succ_le_succ ((Nat.le_log2 hn').mpr ((Nat.log2_self_le hr').trans hLe))

private theorem profile_nonneg (method : TestMethod) (r : ℕ) : 0 ≤ profile method r :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)

private def perPoint (method : TestMethod) (r : ℕ) : ℝ :=
  coverFactor method * ((r : ℝ)^(pointExp method-1)*(wordBits r : ℝ)^(wordExp method))

private theorem perPoint_mono (method : TestMethod) {r n : ℕ} (hr : 0 < r) (h : r ≤ n) :
    perPoint method r ≤ perPoint method n := by
  have hP : 0 ≤ pointExp method-1 := by linarith [(pointExp_bounds method).1]
  have hW : (wordBits r : ℝ) ≤ (wordBits n : ℝ) := by exact_mod_cast wordBits_mono hr h
  have hR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.rpow_le_rpow (by positivity) hR hP)
      (Real.rpow_le_rpow (by positivity) hW (wordExp_nonneg _))
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
    (coverFactor_nonneg _)

private theorem rate_factor (method : TestMethod) {r : ℕ} (hr : 0 < r) :
    coverFactor method * profile method r = (r : ℝ)*perPoint method r := by
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have hSplit : (r : ℝ)^(pointExp method) = (r : ℝ)*(r : ℝ)^(pointExp method-1) := by
    conv_lhs => rw [show pointExp method = 1+(pointExp method-1) by ring]
    rw [Real.rpow_add hR,Real.rpow_one]
  simp only [profile,perPoint,hSplit]
  ring

private theorem shifted_profile_le (method : TestMethod) {r : ℕ} (hr : 0 < r) :
    ((r+1 : ℕ) : ℝ)^(pointExp method)*(wordBits r : ℝ)^(wordExp method) ≤
      8*profile method r := by
  have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hRel : ((r+1 : ℕ) : ℝ) ≤ 2*(r : ℝ) := by push_cast; linarith
  have hP := pointExp_bounds method
  have hL : ((r+1 : ℕ) : ℝ)^(pointExp method) ≤ 8*(r : ℝ)^(pointExp method) := by
    refine (Real.rpow_le_rpow (by positivity) hRel (by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ (r : ℝ))]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl,Real.rpow_natCast,show (2 : ℝ)^3 = 8 by norm_num]
      using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hP.2
  calc
    _ ≤ (8*(r : ℝ)^(pointExp method))*(wordBits r : ℝ)^(wordExp method) :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by positivity) _)
    _ = _ := by simp only [profile,mul_assoc]

private theorem square_le_profile (method : TestMethod) {r : ℕ} (hr : 0 < r) :
    (r : ℝ)^2 ≤ profile method r := by
  have hR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hW : (1 : ℝ) ≤ (wordBits r : ℝ) := by exact_mod_cast wordBits_pos r
  have hP := Real.rpow_le_rpow_of_exponent_le hR (pointExp_bounds method).1
  rw [Real.rpow_two] at hP
  have hB := Real.one_le_rpow hW (wordExp_nonneg method)
  simpa only [profile,mul_one] using
    mul_le_mul hP hB zero_le_one (Real.rpow_nonneg (by positivity) _)

private theorem setup_le_square {r : ℕ} (hr : 0 < r) :
    ((16*r+8+roundOverhead r : ℕ) : ℝ) ≤ 200*(r : ℝ)^2 := by
  have hR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hS : (r : ℝ)+1 ≤ 2*(r : ℝ) := by linarith
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ)+1) hS 2
  have hRS : (r : ℝ) ≤ (r : ℝ)^2 := by nlinarith [sq_nonneg ((r : ℝ)-1)]
  unfold roundOverhead
  push_cast
  nlinarith

attribute [local irreducible] FastOrdinary.run

private theorem step_profile (method : TestMethod) {r : ℕ} (P : Input r) (hr : 0 < r) :
    ((FastOrdinary.run P method).steps : ℝ) ≤
      8*solverFactor method*profile method r := by
  have hL := mul_le_mul_of_nonneg_left (shifted_profile_le method hr) (solverFactor_nonneg method)
  have hRate : ((FastOrdinary.run P method).steps : ℝ) ≤
      solverFactor method * (((r+1 : ℕ) : ℝ)^(pointExp method)*(wordBits r : ℝ)^(wordExp method)) := by
    cases method with
    | packed => simpa only [solverFactor,pointExp,wordExp,Real.rpow_two,PackedCounts.PackedStarts.paperRate]
        using FastOrdinary.run_packed_steps P
    | shortWords => exact FastOrdinary.run_short_steps P
  calc
    _ ≤ _ := hRate.trans hL
    _ = _ := by ring

private theorem fast_round (P : Input n) (method : TestMethod) (xs : Polygon n) (hx : xs.Nodup)
    (hr : 0 < xs.length) :
    ((((fastOracle P method).choose xs hx).steps+roundOverhead xs.length : ℕ) : ℝ) ≤
      coverFactor method * profile method xs.length := by
  let B := compact P xs hx
  have hSolver := step_profile method B.input hr
  have hSetup := (setup_le_square hr).trans
    (mul_le_mul_of_nonneg_left (square_le_profile method hr) (by norm_num : (0 : ℝ) ≤ 200))
  have hEq : ((fastOracle P method).choose xs hx).steps+roundOverhead xs.length =
      (FastOrdinary.run B.input method).steps+(16*xs.length+8+roundOverhead xs.length) := by
    change (FastOrdinary.run B.input method).steps+16*xs.length+8+roundOverhead xs.length = _
    omega
  rw [hEq,Nat.cast_add,coverFactor,add_mul]
  exact add_le_add hSolver hSetup

def fastRate (P : Input n) (method : TestMethod) : Rate (fastOracle P method) where
  fee r := coverFactor method * profile method r
  nonneg r := mul_nonneg (coverFactor_nonneg _) (profile_nonneg _ _)
  scaled {r n} hr h := by
    have hn := hr.trans_le h
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [rate_factor method hr,rate_factor method hn,mul_div_cancel_left₀ _ hnR]
    exact mul_le_mul_of_nonneg_left (perPoint_mono method hr h) (by positivity)
  round := fast_round P method

theorem fastSolve_steps (P : Input n) (method : TestMethod) (hn : 0 < n) :
    ((fastSolve P method).steps : ℝ) ≤ 2+(minimum P : ℝ)*(coverFactor method * profile method n) :=
  solve_weighted_steps (fastOracle P method) (fastRate P method) hn

theorem fastSolve_packed_steps (P : Input n) (hn : 0 < n) :
    ((fastSolve P .packed).steps : ℝ) ≤ 2+(minimum P : ℝ)*(coverFactor .packed *
      PackedCounts.PackedStarts.paperRate n (wordBits n)) := by
  simpa only [profile_packed] using fastSolve_steps P .packed hn

theorem fastSolve_short_steps (P : Input n) (hn : 0 < n) :
    ((fastSolve P .shortWords).steps : ℝ) ≤ 2+(minimum P : ℝ)*(coverFactor .shortWords *
      ShortStarts.paperRate n (wordBits n)) := by
  simpa only [profile_short] using fastSolve_steps P .shortWords hn

end ConvexLean.ConvexCover
