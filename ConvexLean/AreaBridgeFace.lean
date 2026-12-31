import ConvexLean.AreaExposedEdges

/-! An edge of an active support face is already a hull edge. This lets a
face traversal use the stored hull incidences even at simultaneous events. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem exposedIncident_support_face_iff {S : Set Lift} (hFinite : S.Finite)
    (axis : Lift →ₗ[ℝ] ℝ) (u v : Lift) (hTie : axis (v - u) = 0)
    (hSupport : ∀ w ∈ S, axis (w - u) ≤ 0) :
    ExposedIncident (S ∩ {w | axis (w - u) = 0}) u v ↔ ExposedIncident S u v := by
  constructor
  · rintro ⟨f, hf, hOther⟩
    let outside := S \ {w | axis (w - u) = 0}
    let good := ⋂ w ∈ outside, {t : ℝ | axis (w - u) + t * f (w - u) < 0}
    have hOutside : outside.Finite := hFinite.subset Set.sdiff_subset
    have hOpen : IsOpen good := by
      apply hOutside.isOpen_biInter
      intro w hw
      exact isOpen_lt (by fun_prop : Continuous fun t : ℝ => axis (w - u) + t * f (w - u)) continuous_const
    have hZero : (0 : ℝ) ∈ good := by
      simp only [good, Set.mem_iInter, Set.mem_setOf_eq, zero_mul, add_zero]
      intro w hw
      exact (hSupport w hw.1).lt_of_ne hw.2
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen 0 hZero
    let t := r / 2
    have ht : 0 < t := by positivity
    have htNear : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht]
      dsimp [t]
      linarith
    have hNear := hBall htNear
    simp only [good, Set.mem_iInter, Set.mem_setOf_eq] at hNear
    refine ⟨axis + t • f, ?_, ?_⟩
    · change axis (v - u) + t * f (v - u) = 0
      rw [hTie, hf, mul_zero, add_zero]
    · intro w hw hwu hwv
      change axis (w - u) + t * f (w - u) < 0
      by_cases he : axis (w - u) = 0
      · rw [he, zero_add]
        exact mul_neg_of_pos_of_neg ht (hOther w ⟨hw, he⟩ hwu hwv)
      · exact hNear w ⟨hw, he⟩
  · rintro ⟨f, hf, hOther⟩
    exact ⟨f, hf, fun w hw => hOther w hw.1⟩

end ConvexLean.AreaEnvelope
