import ConvexLean.StartSelection
import ConvexLean.PaperRates

/-! Integer comparisons for the direct and dyadic start-selection cases.
    The last admissible scale is computed by doubling its current value. -/
noncomputable section
namespace ConvexLean.StartWindows

open Cost (Counted)

inductive TestMethod
  | shortWords
  | packed

def wordBits (n : Nat) : Nat := (2 * n - 1).log2 + 1

theorem wordBits_pos (n : Nat) : 0 < wordBits n := by simp [wordBits]

theorem wordBits_bound (n : Nat) : 2 * n ≤ 2 ^ wordBits n := by
  have h : 2 * n - 1 < 2 ^ wordBits n := Nat.lt_log2_self
  omega

def directCase (method : TestMethod) (n b U : Nat) : Prop :=
  match method with
  | .shortWords => U ^ 3 ≤ 1024 * n * b ^ 2
  | .packed => U ^ 2 ≤ 1024 * n * b

instance (method : TestMethod) (n b U : Nat) : Decidable (directCase method n b U) := by
  cases method <;> unfold directCase <;> infer_instance

def allowedLength (method : TestMethod) (d U t : Nat) : Prop :=
  match method with
  | .shortWords => 8 * t ≤ U
  | .packed => 64 * d * t ^ 2 ≤ U ^ 2

instance (method : TestMethod) (d U t : Nat) : Decidable (allowedLength method d U t) := by
  cases method <;> unfold allowedLength <;> infer_instance

private theorem square_le_iff {u v : Nat} : u ^ 2 ≤ v ^ 2 ↔ u ≤ v := by
  have hu : 0 ≤ (u : ℝ) := by positivity
  have hv : 0 ≤ (v : ℝ) := by positivity
  exact_mod_cast (sq_le_sq₀ hu hv)

theorem allowedLength_limit {method : TestMethod} {d U t : Nat} (hd : 0 < d) (h : allowedLength method d U t) :
    t ≤ U / 8 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
  rw [Nat.mul_comm]
  cases method with
  | shortWords => exact h
  | packed =>
    apply square_le_iff.mp
    calc
      (8 * t) ^ 2 = 64 * t ^ 2 := by rw [Nat.mul_pow]
      _ ≤ 64 * d * t ^ 2 := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left 64 hd)
      _ ≤ U ^ 2 := h

private theorem allowed_index {method : TestMethod} {d U k : Nat} (hd : 0 < d) (h : allowedLength method d U (scale k)) :
    k ≤ U.log2 := by
  have hScale := allowedLength_limit hd h
  have hU : U ≠ 0 := by
    have h4 := scale_ge_four k
    omega
  apply (Nat.le_log2 hU).mpr
  calc
    2 ^ k ≤ scale k := by unfold scale; exact Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ U := hScale.trans (Nat.div_le_self _ _)

private theorem base_allowed {method : TestMethod} {n b d U : Nat}
    (hb : 0 < b) (hd : 0 < d) (hU : U ≤ n) (hdn : d ≤ n)
    (hIndirect : ¬ directCase method n b U) : 32 < U ∧ allowedLength method d U 4 := by
  cases method with
  | shortWords =>
    have hLarge : 1024 * n * b ^ 2 < U ^ 3 := Nat.lt_of_not_ge hIndirect
    have hPosB : 1 ≤ b ^ 2 := Nat.pow_pos hb
    have hOne : 1024 * U ≤ 1024 * n * b ^ 2 := by
      simpa only [Nat.mul_assoc, Nat.mul_one] using Nat.mul_le_mul_left 1024 (Nat.mul_le_mul hU hPosB)
    have hGt : 32 < U := by
      by_contra! hSmall
      have hSquare : U ^ 2 ≤ 1024 := square_le_iff.mpr hSmall
      exact (hOne.trans_lt hLarge).not_ge (Nat.mul_le_mul_right U hSquare)
    exact ⟨hGt, hGt.le⟩
  | packed =>
    have hLarge : 1024 * n * b < U ^ 2 := Nat.lt_of_not_ge hIndirect
    have hOne : 1024 * d ≤ 1024 * n * b := by
      simpa only [Nat.mul_assoc, Nat.mul_one] using Nat.mul_le_mul_left 1024 (Nat.mul_le_mul hdn hb)
    have hD : 1024 ≤ 1024 * d := by simpa using Nat.mul_le_mul_left 1024 hd
    have hGt : 32 < U := by
      by_contra! hSmall
      exact (hD.trans_lt (hOne.trans_lt hLarge)).not_ge (square_le_iff.mpr hSmall)
    refine ⟨hGt, ?_⟩
    change 64 * d * 4 ^ 2 ≤ U ^ 2
    calc
      _ = 1024 * d := by ring
      _ ≤ _ := (hOne.trans_lt hLarge).le

private def extendScale (method : TestMethod) (d U : Nat) : Nat → Nat → Nat → Counted Nat
  | 0, k, _ => ⟨k, 4⟩
  | fuel + 1, k, t =>
    if allowedLength method d U (2 * t) then
      let rest := extendScale method d U fuel (k + 1) (2 * t)
      ⟨rest.out, rest.steps + 24⟩
    else ⟨k, 24⟩

private theorem extendScale_steps (method : TestMethod) (d U fuel k t : Nat) :
    (extendScale method d U fuel k t).steps ≤ 24 * fuel + 4 := by
  induction fuel generalizing k t with
  | zero => simp [extendScale]
  | succ fuel ih =>
    by_cases h : allowedLength method d U (2 * t)
    · have hRest := ih (k + 1) (2 * t)
      simp only [extendScale, ite_eq_left h, Nat.mul_succ]
      omega
    · simp only [extendScale, ite_eq_right h, Nat.mul_succ]
      omega

private theorem extendScale_spec (method : TestMethod) (d U fuel k : Nat) (hd : 0 < d)
    (hStart : allowedLength method d U (scale k)) (hLimit : U.log2 < k + fuel) :
    let last := (extendScale method d U fuel k (scale k)).out
    allowedLength method d U (scale last) ∧ ¬ allowedLength method d U (scale (last + 1)) := by
  induction fuel generalizing k with
  | zero => exact ((allowed_index hd hStart).not_gt (by simpa using hLimit)).elim
  | succ fuel ih =>
    by_cases hNext : allowedLength method d U (2 * scale k)
    · simp only [extendScale, ite_eq_left hNext]
      simpa only [scale_succ] using ih (k + 1) (by simpa only [scale_succ] using hNext) (by omega)
    · simpa only [extendScale, ite_eq_right hNext, scale_succ] using And.intro hStart hNext

def stoppingScale (method : TestMethod) (d U : Nat) : Counted (Option Nat) :=
  if allowedLength method d U 4 then
    let last := extendScale method d U (U.log2 + 1) 0 4
    ⟨some last.out, last.steps + 28⟩
  else ⟨none, 24⟩

theorem stoppingScale_steps (method : TestMethod) (d U : Nat) :
    (stoppingScale method d U).steps ≤ 24 * (U.log2 + 1) + 32 := by
  have h := extendScale_steps method d U (U.log2 + 1) 0 4
  by_cases hBase : allowedLength method d U 4 <;> simp [stoppingScale, hBase] <;> omega

theorem stoppingScale_verified {method : TestMethod} {n b d U : Nat}
    (hb : 0 < b) (hd : 0 < d) (hU : U ≤ n) (hdn : d ≤ n)
    (hIndirect : ¬ directCase method n b U) :
    32 < U ∧ ∃ k, (stoppingScale method d U).out = some k ∧ allowedLength method d U (scale k) ∧
      scale k ≤ U / 8 ∧ ¬ allowedLength method d U (scale (k + 1)) := by
  obtain ⟨hGt, hBase⟩ := base_allowed hb hd hU hdn hIndirect
  let k := (extendScale method d U (U.log2 + 1) 0 4).out
  obtain ⟨hAllow, hNext⟩ := extendScale_spec method d U (U.log2 + 1) 0 hd hBase (by omega)
  exact ⟨hGt, k, by simp [stoppingScale, hBase, k], hAllow, allowedLength_limit hd hAllow, hNext⟩

theorem loadParameter_le {n U : Nat} (hU : 0 < U) (hn : 0 < n) : PaperRates.loadParameter n U ≤ n := by
  unfold PaperRates.loadParameter
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hU).mpr
  rw [Nat.succ_mul]
  have hm : n ≤ n * U := by simpa using Nat.mul_le_mul_left n hU
  omega

end ConvexLean.StartWindows
