import ConvexLean.PackedRunWidths
import ConvexLean.PackedDecoderWidths

/-! The width bound for the measured batch's actual decoder arguments. -/
noncomputable section
namespace ConvexLean.PackedCounts

open Cost (Counted)

variable {n r U : ℕ}

def measuredDecoderArgs (P : Input n) (marks : Fin r → Mark n) (U b : ℕ) : ℕ × ℝ × ℝ × ℝ :=
  let bits := 16*(U+1)*b
  let width := 4*U+1
  let base := fieldPower 2 bits
  let radix := fieldPower base.out width
  let high := fieldPower radix.out r
  let low := fieldPower radix.out (r-1)
  let layout := batchEventsRun P (Directions.schedule P) marks
  let swept := arraySweep base.out radix.out r layout.out
  (bits*width*(2*r-1), swept.out, high.out, low.out)

theorem measuredDecoderArgs_out (P : Input n) (marks : Fin r → Mark n) (U b : ℕ) :
    let args := measuredDecoderArgs P marks U b
    (measuredBatchWord P (Directions.schedule P) marks U b).out = (fieldMiddleRun args.1 args.2.1 args.2.2.1 args.2.2.2).out := rfl

theorem measuredDecoderArgs_fit (P : Input n) (marks : Fin r → Mark n) (b : ℕ)
    (hx : Function.Injective fun i => (P.pt i).1) (hU : ChainBound P U)
    (hr0 : 0 < r) (hr : r ≤ n^3) (hb : 0 < b) (hlog : 2*n ≤ 2^b) :
    let args := measuredDecoderArgs P marks U b
    let cap : ℝ := 2^(args.1+1)
    middleDoublingPeak args.1 args.2.1 args.2.2.1 args.2.2.2 < cap ∧
      ∀ frame ∈ middleFrames args.1 args.2.1 args.2.2.1 args.2.2.2,
        frame.multiple < cap ∧ frame.quotient < cap ∧ frame.remainder < cap := by
  let bits := 16*(U+1)*b
  let width := bits*(4*U+1)
  let fuel := width*(2*r-1)
  let high := (2:ℕ)^(width*r)
  let low := (2:ℕ)^(width*(r-1))
  let layout := (batchEventsRun P (Directions.schedule P) marks).out
  have hAll : (batchEventsRun P (Directions.schedule P) marks).out = layout ++ [] := by simp [layout]
  obtain ⟨_, packed,hPacked,hValue⟩ := measured_prefix_registers (U := U) P marks (marks ⟨0,hr0⟩).point
    b hx hU hr0 hr hb hlog hAll
  have hValue' : packed < 2^fuel := hValue
  have hPacked' : (arraySweep ((2:ℝ)^bits) (((2:ℝ)^bits)^(4*U+1)) r layout).out = packed := hPacked
  have hHigh : (high : ℝ) = (((2:ℝ)^bits)^(4*U+1))^r := by
    simp only [high, width, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  have hLow : (low : ℝ) = (((2:ℝ)^bits)^(4*U+1))^(r-1) := by
    simp only [low, width, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  have hArgs : measuredDecoderArgs P marks U b = (fuel, (packed : ℝ), (high : ℝ), (low : ℝ)) := by
    simp only [measuredDecoderArgs, fieldPower_out]
    change (fuel, (arraySweep ((2:ℝ)^bits) (((2:ℝ)^bits)^(4*U+1)) r layout).out,
      (((2:ℝ)^bits)^(4*U+1))^r, (((2:ℝ)^bits)^(4*U+1))^(r-1)) = _
    rw [hPacked', hHigh, hLow]
  have hHighPos : 0 < high := by dsimp [high]; positivity
  have hLowPos : 0 < low := by dsimp [low]; positivity
  have hHighExponent : width*r ≤ fuel := Nat.mul_le_mul_left width (by omega : r ≤ 2*r-1)
  have hLowExponent : width*(r-1) ≤ fuel := Nat.mul_le_mul_left width (by omega : r-1 ≤ 2*r-1)
  have hHighNat : high ≤ 2^fuel := Nat.pow_le_pow_right (by decide) hHighExponent
  have hLowNat : low ≤ 2^fuel := Nat.pow_le_pow_right (by decide) hLowExponent
  have hHighR : (high : ℝ) ≤ 2^fuel := by exact_mod_cast hHighNat
  have hLowR : (low : ℝ) ≤ 2^fuel := by exact_mod_cast hLowNat
  have hPackedR : (packed : ℝ) < 2^fuel := by exact_mod_cast hValue'
  have hNext : (2:ℝ)^fuel < 2^(fuel+1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
  have hTwice : 2*(packed : ℝ) < 2^(fuel+1) := by
    rw [pow_succ, mul_comm (2 : ℝ) (packed : ℝ)]
    exact mul_lt_mul_of_pos_right hPackedR (by norm_num)
  have hMax : max (max (high : ℝ) low) (2*(packed : ℝ)) < 2^(fuel+1) :=
    max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hHighR.trans_lt hNext,hLowR.trans_lt hNext⟩,hTwice⟩
  rw [hArgs]
  refine ⟨(middleDoublingPeak_bound fuel packed high low hHighPos hValue').trans_lt hMax, ?_⟩
  intro frame h
  obtain ⟨ha,_,hb,_,hc⟩ := middleFrames_bound fuel packed high low hHighPos hLowPos hValue' frame h
  exact ⟨ha.trans_lt hMax,hb.trans_lt (hPackedR.trans hNext),hc.trans_lt (hPackedR.trans hNext)⟩

end ConvexLean.PackedCounts

namespace ConvexLean.FastOrdinary

open StartWindows (wordBits wordBits_pos wordBits_bound inRun startDriver intervalSelector SelectsGlobal)
open CrossingBound (pairSlopes)
open PackedCounts (Mark DivisionFrame listMarks measuredDecoderArgs middleDoublingPeak middleFrames)
open PackedCounts.PackedStarts (prepared_targets_length targetMarks)

variable {n : ℕ}

/-- Every decoded batch used by the actual packed test obeys the selected-run
    bit budget during both division passes, including tested sublists. -/
theorem ranked_packed_tested_decoder_fit (Q : Input n) (hx : Function.Injective fun i => (Q.pt i).1)
    {triangle : List (Fin n)} (hTriangle : (OrdinaryPrecheck.run Q).out = .hasTriangle triangle)
    (tag : Bool) (xs : List (Mark n)) :
    let U := (Estimate.estimate Q).out
    let marks := packedTargetMarks Q tag
    0 < marks.length → xs ∈ (PackedCounts.traceBatch (inRun Q tag) marks U (wordBits n)).2 →
      let args := measuredDecoderArgs (inRun Q tag) (listMarks xs) U (wordBits n)
      let cap : ℝ := 2^packedRunBits n
      middleDoublingPeak args.1 args.2.1 args.2.2.1 args.2.2.2 < cap ∧
        ∀ frame ∈ middleFrames args.1 args.2.1 args.2.2.1 args.2.2.2,
          frame.multiple < cap ∧ frame.quotient < cap ∧ frame.remainder < cap := by
  let U := (Estimate.estimate Q).out
  let marks := packedTargetMarks Q tag
  let select := fun tag => intervalSelector (inRun Q tag)
  let sorted := fun tag => RayRank.sortedMarks (pairSlopes (inRun Q tag))
  have hxTag (tag : Bool) : Function.Injective fun i => ((inRun Q tag).pt i).1 := by
    simpa only [StartWindows.inRun_x] using hx
  have hGlobal (tag : Bool) : SelectsGlobal (inRun Q tag) (select tag) :=
    StartWindows.fastWindowSelector_selectsGlobal _ (hxTag tag)
  obtain ⟨s, hSize, hPosition, hOptimal⟩ := OrdinaryPrecheck.triangle_outcome_maximum Q hTriangle
  obtain ⟨hEstimate, _, hSizeU⟩ := Estimate.estimate_bounds Q hx hSize hPosition hOptimal
  have hU : 0 < U := by change 3 ≤ U at hEstimate; omega
  have hUn : U ≤ n := hSizeU.trans (by simpa using s.card_le_univ)
  dsimp only
  intro hPos hTrace
  obtain ⟨hr0, hSub⟩ := PackedCounts.traceBatch_sublist (inRun Q tag) marks U (wordBits n) hPos xs hTrace
  have hCard : xs.length ≤ n^3 := hSub.length_le.trans (prepared_targets_length Q select sorted hGlobal tag)
  have hExp := selected_trialExponent_lt Q hx hU hUn tag xs.length hSub.length_le
  let args := measuredDecoderArgs (inRun Q tag) (listMarks xs) U (wordBits n)
  have hFuel : args.1+1 ≤ packedRunBits n := Nat.succ_le_iff.mpr hExp
  have hCap : (2:ℝ)^(args.1+1) ≤ 2^packedRunBits n := pow_le_pow_right₀ (by norm_num) hFuel
  obtain ⟨hPeak, hFrames⟩ := PackedCounts.measuredDecoderArgs_fit (U := U) (inRun Q tag) (listMarks xs)
    (wordBits n) (hxTag tag) (ShortMark.inRun_chainBound Q tag (Estimate.estimate_chainBound Q hx)) hr0 hCard
    (wordBits_pos n) (wordBits_bound n)
  refine ⟨hPeak.trans_le hCap, ?_⟩
  intro f hf
  obtain ⟨hA,hB,hC⟩ := hFrames f hf
  exact ⟨hA.trans_le hCap,hB.trans_le hCap,hC.trans_le hCap⟩

end ConvexLean.FastOrdinary
