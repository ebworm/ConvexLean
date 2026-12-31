import ConvexLean.PackedWordSize
import ConvexLean.PackedDivisionCost

/-! Bound the live arithmetic operands of both exact-field division passes. -/
noncomputable section
namespace ConvexLean.PackedCounts

structure DivisionFrame where
  multiple : ℝ
  quotient : ℝ
  remainder : ℝ

def descendFrames : ℕ → ℝ → ℝ → ℝ → List DivisionFrame
  | 0, multiple, quotient, remainder => [⟨multiple, quotient, remainder⟩]
  | fuel+1, multiple, quotient, remainder =>
    let half := multiple/2
    let lower := if half ≤ remainder then
      descendFrames fuel half (quotient+quotient+1) (remainder-half)
      else descendFrames fuel half (quotient+quotient) remainder
    ⟨multiple, quotient, remainder⟩ :: lower

theorem descendFrames_bound (fuel : ℕ) (divisor quotient remainder dividend : ℝ)
    (hd : 1 ≤ divisor) (hq : 0 ≤ quotient) (hr : 0 ≤ remainder)
    (hSum : (divisor*2^fuel)*quotient+remainder = dividend) :
    ∀ frame ∈ descendFrames fuel (divisor*2^fuel) quotient remainder,
      1 ≤ frame.multiple ∧ frame.multiple ≤ divisor*2^fuel ∧
        0 ≤ frame.quotient ∧ frame.quotient ≤ dividend ∧
        0 ≤ frame.remainder ∧ frame.remainder ≤ dividend := by
  induction fuel generalizing quotient remainder with
  | zero =>
    intro frame hf
    have hf' : frame = ⟨divisor*2^0,quotient,remainder⟩ := by simpa [descendFrames] using hf
    subst frame
    simp only [pow_zero, mul_one] at hSum ⊢
    have hMul := mul_le_mul_of_nonneg_right hd hq
    exact ⟨hd, le_rfl, hq, by linarith, hr, by linarith⟩
  | succ fuel ih =>
    let small := divisor*(2:ℝ)^fuel
    let large := divisor*(2:ℝ)^(fuel+1)
    have hDouble : large = small*2 := by simp only [large, small, pow_succ, mul_assoc]
    have hHalf : large/2 = small := by rw [hDouble]; ring
    have hSmall : 1 ≤ small := by
      have hp : 1 ≤ (2 : ℝ)^fuel := one_le_pow₀ (by norm_num)
      simpa only [small, one_mul] using mul_le_mul hd hp zero_le_one (zero_le_one.trans hd)
    have hLarge : 1 ≤ large := by linarith
    have hOrder : small ≤ large := by linarith
    intro frame hf
    change frame ∈ descendFrames (fuel+1) large quotient remainder at hf
    simp only [descendFrames, hHalf, List.mem_cons] at hf
    change large*quotient+remainder = dividend at hSum
    rcases hf with he | hTail
    · subst frame
      have hMul := mul_le_mul_of_nonneg_right hLarge hq
      exact ⟨hLarge, le_rfl, hq, by linarith, hr, by linarith⟩
    · by_cases hTake : small ≤ remainder
      · rw [ite_eq_left hTake] at hTail
        have hQ' : 0 ≤ quotient+quotient+1 := by linarith
        have hR' : 0 ≤ remainder-small := sub_nonneg.mpr hTake
        have hSum' : small*(quotient+quotient+1)+(remainder-small) = dividend := by
          rw [← hSum, hDouble]
          ring
        obtain ⟨ha,hb,hc,he,hf,hg⟩ := ih (quotient+quotient+1) (remainder-small) hQ' hR' hSum' frame hTail
        exact ⟨ha,hb.trans hOrder,hc,he,hf,hg⟩
      · rw [ite_eq_right hTake] at hTail
        have hQ' : 0 ≤ quotient+quotient := by linarith
        have hSum' : small*(quotient+quotient)+remainder = dividend := by
          rw [← hSum, hDouble]
          ring
        obtain ⟨ha,hb,hc,he,hf,hg⟩ := ih (quotient+quotient) remainder hQ' hr hSum' frame hTail
        exact ⟨ha,hb.trans hOrder,hc,he,hf,hg⟩

def divideFrames (fuel : ℕ) (dividend divisor : ℝ) : List DivisionFrame :=
  let peak := doubleUntil dividend fuel divisor
  descendFrames peak.1 peak.2 0 dividend

theorem divideFrames_bound (fuel : ℕ) (dividend divisor : ℝ) (hDivisor : 1 ≤ divisor)
    (hDividend : 0 ≤ dividend) (hFuel : dividend < divisor*2^fuel) :
    ∀ value ∈ divideFrames fuel dividend divisor,
      1 ≤ value.multiple ∧ value.multiple ≤ max divisor (2*dividend) ∧
        0 ≤ value.quotient ∧ value.quotient ≤ dividend ∧
        0 ≤ value.remainder ∧ value.remainder ≤ dividend := by
  let peak := doubleUntil dividend fuel divisor
  have hp := doubleUntil_spec dividend divisor fuel hFuel
  have hMultiple : peak.2 = divisor*2^peak.1 := hp.2.1
  have hPeak : peak.2 ≤ max divisor (2*dividend) := doubleUntil_peak_le dividend divisor fuel
  have hPeak' : divisor*2^peak.1 ≤ max divisor (2*dividend) := by rw [← hMultiple]; exact hPeak
  intro frame hf
  change frame ∈ descendFrames peak.1 peak.2 0 dividend at hf
  rw [hMultiple] at hf
  obtain ⟨ha,hb,hc,he,hf,hg⟩ := descendFrames_bound peak.1 divisor 0 dividend dividend hDivisor (by norm_num)
    hDividend (by ring) _ hf
  exact ⟨ha,hb.trans hPeak',hc,he,hf,hg⟩

/-- The field decoder actually returns the natural quotient and remainder.
    All descending frames fit the same bound as the doubling peak. -/
theorem divideRun_bounds (fuel dividend divisor : ℕ) (hPos : 0 < divisor)
    (hFuel : dividend < divisor*2^fuel) :
    (fieldDivideRun fuel dividend divisor).out = (((dividend/divisor : ℕ) : ℝ), ((dividend%divisor : ℕ) : ℝ)) ∧
      ∀ frame ∈ divideFrames fuel dividend divisor,
        1 ≤ frame.multiple ∧ frame.multiple ≤ max (divisor : ℝ) (2*(dividend : ℝ)) ∧
          0 ≤ frame.quotient ∧ frame.quotient ≤ dividend ∧
          0 ≤ frame.remainder ∧ frame.remainder ≤ dividend := by
  rw [fieldDivideRun_out]
  refine ⟨fieldDivide_nat_spec fuel dividend divisor hPos hFuel, ?_⟩
  have hdNat : 1 ≤ divisor := hPos
  have hd : (1 : ℝ) ≤ divisor := by exact_mod_cast hdNat
  exact divideFrames_bound fuel dividend divisor hd (by positivity) (by exact_mod_cast hFuel)

def middleFrames (fuel : ℕ) (packed high low : ℝ) : List DivisionFrame :=
  let reduced := fieldDivideRun fuel packed high
  divideFrames fuel packed high ++ divideFrames fuel reduced.out.2 low

theorem middleFrames_bound (fuel packed high low : ℕ) (hh : 0 < high) (hl : 0 < low)
    (hFuel : packed < 2^fuel) :
    ∀ frame ∈ middleFrames fuel packed high low,
      frame.multiple ≤ max (max (high : ℝ) low) (2*(packed : ℝ)) ∧
        0 ≤ frame.quotient ∧ frame.quotient ≤ packed ∧ 0 ≤ frame.remainder ∧ frame.remainder ≤ packed := by
  have highFuel : packed < high*2^fuel := hFuel.trans_le (Nat.le_mul_of_pos_left _ hh)
  have lowFuel : packed%high < low*2^fuel :=
    ((Nat.mod_le packed high).trans_lt hFuel).trans_le (Nat.le_mul_of_pos_left _ hl)
  obtain ⟨hOutput,hHigh⟩ := divideRun_bounds fuel packed high hh highFuel
  have hRemainder : (fieldDivideRun fuel packed high).out.2 = ((packed%high : ℕ) : ℝ) := congrArg Prod.snd hOutput
  have hSmall : ((packed%high : ℕ) : ℝ) ≤ packed := by exact_mod_cast Nat.mod_le packed high
  have hLow := (divideRun_bounds fuel (packed%high) low hl lowFuel).2
  intro frame hf
  unfold middleFrames at hf
  dsimp only at hf
  rw [hRemainder] at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨_,hA,hB,hC,hD,hE⟩ := hHigh _ hf
    exact ⟨hA.trans (max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)), hB,hC,hD,hE⟩
  · obtain ⟨_,hA,hB,hC,hD,hE⟩ := hLow _ hf
    have hTwice : 2*((packed%high : ℕ) : ℝ) ≤ 2*(packed : ℝ) := by linarith
    exact ⟨hA.trans (max_le ((le_max_right _ _).trans (le_max_left _ _)) (hTwice.trans (le_max_right _ _))),
      hB,hC.trans hSmall,hD,hE.trans hSmall⟩

def middleDoublingPeak (fuel : ℕ) (packed high low : ℝ) : ℝ :=
  let remainder := (fieldDivideRun fuel packed high).out.2
  max (doubleUntil packed fuel high).2 (doubleUntil remainder fuel low).2

theorem middleDoublingPeak_bound (fuel packed high low : ℕ) (hh : 0 < high)
    (hFuel : packed < 2^fuel) :
    middleDoublingPeak fuel packed high low ≤ max (max (high : ℝ) low) (2*(packed : ℝ)) := by
  have highFuel : packed < high*2^fuel := hFuel.trans_le (Nat.le_mul_of_pos_left _ hh)
  have hFirst := (divideRun_bounds fuel packed high hh highFuel).1
  have hRemainder : (fieldDivideRun fuel packed high).out.2 = ((packed%high : ℕ) : ℝ) := congrArg Prod.snd hFirst
  have hSmall : ((packed%high : ℕ) : ℝ) ≤ packed := by exact_mod_cast Nat.mod_le packed high
  unfold middleDoublingPeak
  dsimp only
  rw [hRemainder]
  refine max_le ((doubleUntil_peak_le _ _ _).trans ?_) ((doubleUntil_peak_le _ _ _).trans ?_)
  · exact max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  · have hTwice : 2*((packed%high : ℕ) : ℝ) ≤ 2*(packed : ℝ) := by linarith
    exact max_le ((le_max_right _ _).trans (le_max_left _ _)) (hTwice.trans (le_max_right _ _))

end ConvexLean.PackedCounts
