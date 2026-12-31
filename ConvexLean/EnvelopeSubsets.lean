import ConvexLean.ExposedSubsets

/-! Strict upper and lower envelope intervals from the coefficient points. -/
namespace ConvexLean.ExposedSubsets

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

def lineValue (P : Input n) (p : Fin n) (t : ℝ) : ℝ := (P.pt p).1 * t + (P.pt p).2

def EnvelopeAt (P : Input n) (S : Finset (Fin n)) (p : Fin n) (upper : Bool) (t : ℝ) : Prop :=
  ∀ q ∈ S, q ≠ p → if upper then lineValue P q t < lineValue P p t else lineValue P p t < lineValue P q t

def AllEnvelope (P : Input n) (S : Finset (Fin n)) : Prop :=
  ∀ p ∈ S, ∃ (upper : Bool) (a b : ℝ), a < b ∧ ∀ t ∈ Set.Ioo a b, EnvelopeAt P S p upper t

theorem envelope_interval {S : Finset (Fin n)} {p : Fin n} {upper : Bool} {t : ℝ} (h : EnvelopeAt P S p upper t) :
    ∃ a b : ℝ, a < b ∧ ∀ x ∈ Set.Ioo a b, EnvelopeAt P S p upper x := by
  have hContinuous (q : Fin n) : Continuous (lineValue P q) := (continuous_const.mul continuous_id).add continuous_const
  have hNear : ∀ᶠ x in 𝓝 t, EnvelopeAt P S p upper x := by
    apply Filter.eventually_all.mpr
    intro q
    classical
    by_cases hq : q ∈ S ∧ q ≠ p
    · cases upper
      · have hAt : lineValue P p t < lineValue P q t := h q hq.1 hq.2
        have he : ∀ᶠ x in 𝓝 t, lineValue P p x < lineValue P q x := (isOpen_lt (hContinuous p) (hContinuous q)).mem_nhds hAt
        exact he.mono (fun _ hx _ _ => hx)
      · have hAt : lineValue P q t < lineValue P p t := h q hq.1 hq.2
        have he : ∀ᶠ x in 𝓝 t, lineValue P q x < lineValue P p x := (isOpen_lt (hContinuous q) (hContinuous p)).mem_nhds hAt
        exact he.mono (fun _ hx _ _ => hx)
    · exact Filter.Eventually.of_forall (fun _ hMem hNe => (hq ⟨hMem, hNe⟩).elim)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨t - ε, t + ε, by linarith, fun x hx => hBall ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem exposure_nonhorizontal {S : Finset (Fin n)} {p : Fin n} {u : Point}
    (h : Exposes P S p u) : ∃ v : Point, v.2 ≠ 0 ∧ Exposes P S p v := by
  by_cases hu : u.2 = 0
  · have hScore (q : Fin n) : Continuous (fun t : ℝ => score (u.1, t) (P.pt q)) := by
      unfold score
      fun_prop
    have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), Exposes P S p (u.1, t) := by
      apply Filter.eventually_all.mpr
      intro q
      classical
      by_cases hq : q ∈ S ∧ q ≠ p
      · have hAt : score (u.1, (0 : ℝ)) (P.pt q) < score (u.1, (0 : ℝ)) (P.pt p) := by
          simpa only [← hu, Prod.mk.eta] using h q hq.1 hq.2
        have he : ∀ᶠ x in 𝓝 (0 : ℝ), score (u.1, x) (P.pt q) < score (u.1, x) (P.pt p) :=
          (isOpen_lt (hScore q) (hScore p)).mem_nhds hAt
        exact he.mono (fun _ hx _ _ => hx)
      · exact Filter.Eventually.of_forall (fun _ hMem hNe => (hq ⟨hMem, hNe⟩).elim)
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
    refine ⟨(u.1, ε / 2), (half_pos hε).ne', hBall ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  · exact ⟨u, hu, h⟩

theorem envelope_of_exposed {S : Finset (Fin n)} (h : AllExposed P S) : AllEnvelope P S := by
  intro p hp
  obtain ⟨u, hu⟩ := h p hp
  obtain ⟨v, hv, hV⟩ := exposure_nonhorizontal hu
  let t := v.1 / v.2
  have hScale (q : Fin n) : score v (P.pt q) = v.2 * lineValue P q t := by
    unfold score lineValue t
    field_simp [hv]
    <;> ring
  by_cases hPos : 0 < v.2
  · obtain ⟨a, b, hab, h⟩ := envelope_interval (P := P) (S := S) (p := p) (upper := true) (t := t) (by
      intro q hq hqp
      have he := hV q hq hqp
      rw [hScale q, hScale p] at he
      exact lt_of_not_ge (fun h => he.not_ge (mul_le_mul_of_nonneg_left h hPos.le)))
    exact ⟨true, a, b, hab, h⟩
  · have hNeg : v.2 < 0 := lt_of_le_of_ne (le_of_not_gt hPos) hv
    obtain ⟨a, b, hab, h⟩ := envelope_interval (P := P) (S := S) (p := p) (upper := false) (t := t) (by
      intro q hq hqp
      have he := hV q hq hqp
      rw [hScale q, hScale p] at he
      exact (mul_lt_mul_left_of_neg hNeg).mp he)
    exact ⟨false, a, b, hab, h⟩

theorem exposed_of_envelope {S : Finset (Fin n)} (h : AllEnvelope P S) : AllExposed P S := by
  intro p hp
  obtain ⟨upper, a, b, hab, h⟩ := h p hp
  let t := (a + b) / 2
  have hAt := h t ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  cases upper
  · refine ⟨(-t, -1), fun q hq hNe => ?_⟩
    have hLt : lineValue P p t < lineValue P q t := hAt q hq hNe
    unfold score lineValue at *
    dsimp
    linarith
  · refine ⟨(t, 1), fun q hq hNe => ?_⟩
    have hLt : lineValue P q t < lineValue P p t := hAt q hq hNe
    unfold score lineValue at *
    dsimp
    simpa only [one_mul, mul_comm t] using hLt

theorem run_maximum_envelope (P : Input n) (method : StartWindows.TestMethod) :
    let out := (FastOrdinary.run P method).out
    AllEnvelope P out.toFinset ∧ ∀ S, AllEnvelope P S → S.card ≤ out.length := by
  have h := run_maximum_exposed P method
  exact ⟨envelope_of_exposed h.1, fun S hS => h.2 S (exposed_of_envelope hS)⟩

end
end ConvexLean.ExposedSubsets
