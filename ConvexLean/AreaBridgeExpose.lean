import ConvexLean.AreaBridgeFaceDegree
import ConvexLean.AreaUpperHullPlanarity

/-! An exposed edge passing through an active face has a strictly exposing
upper query, obtained by tilting the current support objective. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private def xAxis : Lift := ((1, 0), 0)
private def yAxis : Lift := ((0, 1), 0)
private def zAxis : Lift := ((0, 0), 1)

private theorem linearLiftEval (f : Lift →ₗ[ℝ] ℝ) (w : Lift) :
    f w = w.1.1 * f xAxis + w.1.2 * f yAxis + w.2 * f zAxis := by
  have h : w.1.1 • xAxis + w.1.2 • yAxis + w.2 • zAxis = w := by
    ext <;> simp [xAxis, yAxis, zAxis, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  conv_lhs => rw [← h]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem positive_normal_query {S : Set Lift} {u v : Lift} (f : Lift →ₗ[ℝ] ℝ)
    (hZ : 0 < f zAxis) (hTie : f (v - u) = 0)
    (hStrict : ∀ w ∈ S, w ≠ u → w ≠ v → f (w - u) < 0) :
    UpperHullEdge S u v := by
  let d := f zAxis
  let q : Point := (f xAxis / d, f yAxis / d)
  have hEval (w : Lift) : f w = d * value q w := by
    rw [linearLiftEval]
    change w.1.1 * f xAxis + w.1.2 * f yAxis + w.2 * d =
      d * (w.2 + w.1.1 * (f xAxis / d) + w.1.2 * (f yAxis / d))
    have hD : d ≠ 0 := hZ.ne'
    field_simp [hD] <;> ring
  have hV : value q v = value q u := by
    have h := hTie
    rw [map_sub, hEval, hEval, sub_eq_zero] at h
    exact mul_left_cancel₀ hZ.ne' h
  refine ⟨q, fun w hw => ?_⟩
  by_cases he : w = u
  · subst w
    simp
  by_cases heV : w = v
  · subst w
    simp [hV]
  have hNeg := hStrict w hw he heV
  rw [map_sub, hEval, hEval, ← mul_sub] at hNeg
  have hLt : value q w < value q u := by
    exact sub_neg.mp (neg_of_mul_neg_right hNeg hZ.le)
  simp [hLt.le, hLt.ne, he, heV]

theorem upperHullEdge_of_supported_exposedIncident {S : Set Lift} {u v : Lift} (q : Point)
    (hTie : value q v = value q u) (hSupport : ∀ w ∈ S, value q w ≤ value q u)
    (hExposed : ExposedIncident S u v) : UpperHullEdge S u v := by
  obtain ⟨f, hF, hStrict⟩ := hExposed
  have hSmall : ∃ t : ℝ, 0 < t ∧ 0 < 1 + t * f zAxis := by
    by_cases hz : 0 ≤ f zAxis
    · exact ⟨1, by norm_num, by linarith⟩
    · have hzNeg := lt_of_not_ge hz
      let t := -(1 / (2 * f zAxis))
      have ht : 0 < t := neg_pos.mpr (div_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by norm_num) hzNeg))
      have hProduct : t * f zAxis = -(1 / 2) := by
        have hzNe := hzNeg.ne
        unfold t
        field_simp [hzNe] <;> ring
      exact ⟨t, ht, by linarith⟩
  obtain ⟨t, ht, hPositive⟩ := hSmall
  let normal := objective q + t • f
  apply positive_normal_query normal
  · change value q zAxis + t * f zAxis > 0
    simpa [zAxis, value] using hPositive
  · change objective q (v - u) + t * f (v - u) = 0
    rw [map_sub, objective_apply, objective_apply, hTie, sub_self, hF, mul_zero, add_zero]
  · intro w hw hu hv
    change objective q (w - u) + t * f (w - u) < 0
    rw [map_sub, objective_apply, objective_apply]
    exact add_neg_of_nonpos_of_neg (sub_nonpos.mpr (hSupport w hw)) (mul_neg_of_pos_of_neg ht (hStrict w hw hu hv))

end ConvexLean.AreaEnvelope
