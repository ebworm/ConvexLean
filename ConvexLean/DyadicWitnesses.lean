import ConvexLean.Geometry

/-! Distance and rounding estimates for the raised-parabola witness family. -/

namespace ConvexLean.DyadicWitnesses

noncomputable section

def phi (D t : ℝ) : ℝ := t - D ^ 2 / t

def score (D t δ : ℝ) : ℝ := phi D t + δ

theorem phi_diff (D : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    phi D v - phi D u = (v - u) * (1 + D ^ 2 / (u * v)) := by
  unfold phi
  field_simp
  ring

theorem phi_increasing_rate (D : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    v - u ≤ phi D v - phi D u := by
  rw [phi_diff D hu (hu.trans_le huv)]
  have h : 0 ≤ D ^ 2 / (u * v) := div_nonneg (sq_nonneg D) (mul_nonneg hu.le (hu.trans_le huv).le)
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) h]

theorem nonrecord_charge (D : ℝ) {u d δu δd : ℝ} (hu : 0 < u) (hud : u < d) (hδ : 0 ≤ δd)
    (hRecord : score D d δd ≤ score D u δu) : d - u ≤ δu := by
  have h := phi_increasing_rate D hu hud.le
  unfold score at hRecord
  linarith

theorem phi_rounding_rate {D u v : ℝ} (hD : 0 < D) (hMin : 2 * D / 3 ≤ u) (huv : u ≤ v) :
    phi D v - phi D u ≤ (13 / 4) * (v - u) := by
  have hu : 0 < u := by linarith
  have hv := hu.trans_le huv
  have hUV : 0 < u * v := mul_pos hu hv
  have hMin' : 2 * D / 3 ≤ v := hMin.trans huv
  have hMul : (2 * D / 3) * (2 * D / 3) ≤ u * v :=
    mul_le_mul hMin hMin' (by positivity) hu.le
  have hDiv : D ^ 2 / (u * v) ≤ 9 / 4 := (div_le_iff₀ hUV).mpr (by nlinarith)
  rw [phi_diff D hu hv]
  calc
    (v - u) * (1 + D ^ 2 / (u * v)) ≤ (v - u) * (13 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr huv)
    _ = _ := mul_comm _ _

theorem phi_reciprocal {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    phi D (D ^ 2 / d) = -phi D d := by
  have hD2 : D ^ 2 ≠ 0 := by positivity
  unfold phi
  field_simp
  ring

theorem reciprocal_range {D d : ℝ} (hD : 0 < D) (hLow : D ≤ d) (hHigh : d ≤ 3 * D / 2) :
    2 * D / 3 ≤ D ^ 2 / d ∧ D ^ 2 / d ≤ D := by
  have hd := hD.trans_le hLow
  constructor
  · apply (le_div_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left hHigh hD.le
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    simpa [pow_two] using mul_le_mul_of_nonneg_left hLow hD.le

theorem separated_reciprocals {D d d' : ℝ} (hD : 0 < D) (hLow : D ≤ d)
    (hHigh : d' ≤ 3 * D / 2) (hStep : d + 8 ≤ d') :
    32 / 9 ≤ D ^ 2 / d - D ^ 2 / d' := by
  have hd := hD.trans_le hLow
  have hdd' : d ≤ d' := by linarith
  have hd' := hd.trans_le hdd'
  have hProd := mul_pos hd hd'
  have hB := mul_le_mul (hdd'.trans hHigh) hHigh hd'.le (by positivity : 0 ≤ 3 * D / 2)
  have hStep' : 8 ≤ d' - d := by linarith
  have hMale := mul_le_mul_of_nonneg_left hStep' (sq_nonneg D)
  have hIdentity : D ^ 2 / d - D ^ 2 / d' = D ^ 2 * (d' - d) / (d * d') := by
    field_simp <;> ring
  rw [hIdentity]
  apply (le_div_iff₀ hProd).mpr
  nlinarith

theorem matched_turn_positive {D d e δd δe : ℝ} (hD : 0 < D) (hd : 0 < d)
    (he : D ^ 2 / d ≤ e) (hδd : 0 < δd) (hδe : 0 ≤ δe) :
    0 < score D d δd + score D e δe := by
  have h := phi_increasing_rate D (u := D ^ 2 / d) (by positivity) he
  rw [phi_reciprocal hD hd] at h
  unfold score
  linarith

theorem exchanged_turn_negative {D d d' e' δd δe' : ℝ} (hD : 0 < D)
    (hLow : D ≤ d) (hHigh : d' ≤ 3 * D / 2) (hStep : d + 8 ≤ d')
    (heLow : D ^ 2 / d' ≤ e') (heHigh : e' < D ^ 2 / d' + 1)
    (hδd : δd ≤ 1) (hδe' : δe' ≤ 1) :
    score D d δd + score D e' δe' < 0 := by
  have hd := hD.trans_le hLow
  have hdd' : d ≤ d' := by linarith
  have hd' := hd.trans_le hdd'
  have hLeft := phi_increasing_rate D hd hdd'
  have hRight := phi_rounding_rate hD (reciprocal_range hD (hLow.trans hdd') hHigh).1 heLow
  rw [phi_reciprocal hD hd'] at hRight
  unfold score
  linarith

end
end ConvexLean.DyadicWitnesses
