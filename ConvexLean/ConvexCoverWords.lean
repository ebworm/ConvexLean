import ConvexLean.ConvexCoverRates
import ConvexLean.OrdinaryWordCoverage

/-! A shrinking greedy subproblem keeps the original coordinate word budget. -/

noncomputable section

namespace ConvexLean.ConvexCover

open StartWindows (wordBits wordBits_bound)
open GeometricWordSize WordArithmetic
open OrdinaryWordCoverage (registers registers_fit envelope)

variable {n : ℕ}

theorem compact_count_le {xs : Polygon n} (hx : xs.Nodup) : xs.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hx]
  exact xs.toFinset.card_le_univ.trans_eq (Fintype.card_fin n)

theorem compact_origin_address {P : Input n} {xs : Polygon n} (B : Compact P xs) (i : Fin xs.length) :
    (B.origin i).val < 2^wordBits n :=
  (B.origin i).isLt.trans_le ((by omega : n ≤ 2*n).trans (wordBits_bound n))

theorem compact_integer_registers (P : Input n) (xs : Polygon n) (hx : xs.Nodup)
    (x y : Fin n → ℤ) (degree : ℕ) (hn : 0 < n)
    (hxy : ∀ i, (x i : ℝ) = (P.pt i).1 ∧ (y i : ℝ) = (P.pt i).2)
    (hX : ∀ i, |x i| ≤ (n : ℤ)^degree) (hY : ∀ i, |y i| ≤ (n : ℤ)^degree) :
    let B := compact P xs hx
    ∃ d : Coordinates xs.length, d.Realizes B.input ∧ ∀ a b : Operand xs.length,
      (∀ z ∈ registers d.fraction a.formula ++ registers d.fraction b.formula,
        |z| < (2 : ℤ)^envelope n degree) ∧
      let A := a.formula.eval d.fraction
      let B := b.formula.eval d.fraction
      |A.num*B.den| < (2 : ℤ)^envelope n degree ∧
      |B.num*A.den| < (2 : ℤ)^envelope n degree := by
  let B := compact P xs hx
  let m := wordBits n*degree+1
  let C : ℤ := (n : ℤ)^degree
  have hC : 1 ≤ C := one_le_pow₀ (by exact_mod_cast hn)
  have hData (i : Fin xs.length) : ((x ∘ B.origin) i : ℝ) = (B.input.pt i).1 ∧
      ((y ∘ B.origin) i : ℝ) = (B.input.pt i).2 := by
    rw [B.reads]
    exact hxy _
  obtain ⟨d,hd,hInputs⟩ := integer_sources B.input (x ∘ B.origin) (y ∘ B.origin) C hC hData
    (fun i => hX (B.origin i)) (fun i => hY (B.origin i))
  have hnB : n ≤ 2^wordBits n := (by omega : n ≤ 2*n).trans (wordBits_bound n)
  have hnZ : (n : ℤ) ≤ 2^wordBits n := by exact_mod_cast hnB
  have hC' : C ≤ (2 : ℤ)^(wordBits n*degree) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by exact_mod_cast (Nat.zero_le n)) hnZ degree
  have hInit : 2*C ≤ (2 : ℤ)^m := by
    calc
      _ ≤ 2*(2 : ℤ)^(wordBits n*degree) := mul_le_mul_of_nonneg_left hC' (by norm_num)
      _ = _ := by rw [show m = wordBits n*degree+1 from rfl,pow_succ,mul_comm]
  have hBig : 2 ≤ 2*C := by omega
  have hCap : heightBound (2*C) 16 ≤ (2 : ℤ)^((m+1)*2^16) := by
    rw [heightBound_closed]
    calc
      _ ≤ 2^(2^16-1) * ((2 : ℤ)^m)^(2^16) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) hInit _) (by positivity)
      _ = 2^(2^16-1 + m*2^16) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := by apply pow_le_pow_right₀ (by norm_num); rw [Nat.add_mul,Nat.one_mul]; omega
  have hWidth : 2*((m+1)*2^16) < envelope n degree := by
    change FastOrdinary.comparisonBits n degree < _
    unfold envelope
    omega
  have hWiden {z : ℤ} {u : ℕ} (hZ : |z| ≤ 2^u) (hU : u < envelope n degree) :
      |z| < 2^envelope n degree := hZ.trans_lt (pow_lt_pow_right₀ (by norm_num) hU)
  refine ⟨d,hd,fun a b => ⟨?_,?_⟩⟩
  · intro z hz
    have hRead (c : Operand xs.length) (hz' : z ∈ registers d.fraction c.formula) :
        |z| < (2 : ℤ)^envelope n degree :=
      hWiden (((registers_fit (by omega) d.fraction hInputs c.formula (c.literalsFit hBig) z hz').trans
        (heightBound_mono (by omega) c.depth_le)).trans hCap) (by omega)
    exact (List.mem_append.mp hz).elim (hRead a) (hRead b)
  · obtain ⟨hAB,hBA⟩ := Fraction.sideProducts_fit ((a.wordBound hBig hInputs).mono hCap)
      ((b.wordBound hBig hInputs).mono hCap)
    rw [← pow_mul,Nat.mul_comm _ 2] at hAB hBA
    exact ⟨hWiden hAB hWidth,hWiden hBA hWidth⟩

end ConvexLean.ConvexCover
