import ConvexLean.AreaBridgeFace

/-! Within a tied support face, one apex has at most two exposed incident
edges. The tie plane is enforced by the support objective itself. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private theorem supportPlane_span (q : Point) (u a b c : Lift) (hTurn : orient u.1 a.1 b.1 ≠ 0)
    (ha : objective q (a - u) = 0) (hb : objective q (b - u) = 0) (hc : objective q (c - u) = 0) :
    ∃ α β : ℝ, c - u = α • (a - u) + β • (b - u) := by
  let dx (p : Lift) := p.1.1 - u.1.1
  let dy (p : Lift) := p.1.2 - u.1.2
  let det := dx a * dy b - dx b * dy a
  have hDet : det = orient u.1 a.1 b.1 := by unfold det dx dy orient; ring
  have hNe : det ≠ 0 := by rw [hDet]; exact hTurn
  let α := (dx c * dy b - dx b * dy c) / det
  let β := (dx a * dy c - dx c * dy a) / det
  have hx : α * dx a + β * dx b = dx c := by
    dsimp only [α, β]
    field_simp [hNe] <;> unfold det <;> ring
  have hy : α * dy a + β * dy b = dy c := by
    dsimp only [α, β]
    field_simp [hNe] <;> unfold det <;> ring
  have hEval (w : Lift) (hw : objective q (w - u) = 0) : w.2 - u.2 + dx w * q.1 + dy w * q.2 = 0 := by
    simp only [map_sub, objective_apply, value] at hw
    unfold dx dy
    linear_combination hw
  refine ⟨α, β, Prod.ext (Prod.ext hx.symm hy.symm) ?_⟩
  change c.2 - u.2 = α * (a.2 - u.2) + β * (b.2 - u.2)
  linear_combination hEval c hc - α * hEval a ha - β * hEval b hb + q.1 * hx + q.2 * hy

theorem supportFace_no_three_incident {S : Set Lift} (q : Point) (u a b c : Lift)
    (hPlane : ∀ w ∈ S, objective q (w - u) = 0) (hTurn : orient u.1 a.1 b.1 ≠ 0)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hua : a ≠ u) (hub : b ≠ u) (huc : c ≠ u)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hA : ExposedIncident S u a) (hB : ExposedIncident S u b) (hC : ExposedIncident S u c) : False := by
  obtain ⟨α, β, hSpan⟩ := supportPlane_span q u a b c hTurn (hPlane a ha) (hPlane b hb) (hPlane c hc)
  obtain ⟨fa, hAz, hA⟩ := hA
  obtain ⟨fb, hBz, hB⟩ := hB
  obtain ⟨fc, hCz, hC⟩ := hC
  have hEval (f : Lift →ₗ[ℝ] ℝ) : f (c - u) = α * f (a - u) + β * f (b - u) := by
    rw [hSpan, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hα : 0 < α := by
    have hEq := hEval fb
    rw [hBz, mul_zero, add_zero] at hEq
    have hcNeg := hB c hc huc (Ne.symm hbc)
    by_contra! h
    have hProd := mul_nonneg_of_nonpos_of_nonpos h (hB a ha hua hab).le
    linarith only [hEq, hcNeg, hProd]
  have hβ : 0 < β := by
    have hEq := hEval fa
    rw [hAz, mul_zero, zero_add] at hEq
    have hcNeg := hA c hc huc (Ne.symm hac)
    by_contra! h
    have hProd := mul_nonneg_of_nonpos_of_nonpos h (hA b hb hub (Ne.symm hab)).le
    linarith only [hEq, hcNeg, hProd]
  have hEq := hEval fc
  have hLeft := mul_neg_of_pos_of_neg hα (hC a ha hua hac)
  have hRight := mul_neg_of_pos_of_neg hβ (hC b hb hub hbc)
  linarith only [hEq, hCz, hLeft, hRight]

theorem supportFace_incident_card_le_two {S : Set Lift} (q : Point) (u : Lift) (row : Finset Lift)
    (hPlane : ∀ w ∈ S, objective q (w - u) = 0)
    (hRows : ∀ w ∈ row, w ∈ S ∧ w ≠ u ∧ ExposedIncident S u w)
    (hTurn : ∀ a ∈ row, ∀ b ∈ row, a ≠ b → orient u.1 a.1 b.1 ≠ 0) : row.card ≤ 2 := by
  by_contra! hBig
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hBig
  obtain ⟨hA, hAu, hAe⟩ := hRows a ha
  obtain ⟨hB, hBu, hBe⟩ := hRows b hb
  obtain ⟨hC, hCu, hCe⟩ := hRows c hc
  exact supportFace_no_three_incident q u a b c hPlane (hTurn a ha b hb hab) hA hB hC hAu hBu hCu
    hab hac hbc hAe hBe hCe

end ConvexLean.AreaEnvelope
