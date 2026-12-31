import ConvexLean.AreaUpperContact

/-! A small parabolic perturbation avoids simultaneous first contacts for
every pair of distinct projected neighbors. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

private theorem nonzero_trinomial_near_zero (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → a + b * t + c * t ^ 2 ≠ 0 := by
  have hSign : FirstPositive a b c ∨ FirstPositive (-a) (-b) (-c) := by
    rcases lt_trichotomy a 0 with hA | rfl | hA
    · exact Or.inr (Or.inl (neg_pos.mpr hA))
    · rcases lt_trichotomy b 0 with hB | rfl | hB
      · exact Or.inr (Or.inr ⟨neg_zero, Or.inl (neg_pos.mpr hB)⟩)
      · rcases lt_trichotomy c 0 with hC | rfl | hC
        · exact Or.inr (Or.inr ⟨neg_zero, Or.inr ⟨neg_zero, neg_pos.mpr hC⟩⟩)
        · simp at hne
        · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, hC⟩⟩)
      · exact Or.inl (Or.inr ⟨rfl, Or.inl hB⟩)
    · exact Or.inl (Or.inl hA)
  rcases hSign with h | h
  · obtain ⟨δ, hd, hNear⟩ := firstPositive_eventually h
    exact ⟨δ, hd, fun t ht hs => (hNear t ht hs).ne'⟩
  · obtain ⟨δ, hd, hNear⟩ := firstPositive_eventually h
    refine ⟨δ, hd, fun t ht hs he => ?_⟩
    have hPos := hNear t ht hs
    nlinarith only [he, hPos]

theorem finitePositiveNeighborhood {α : Type*} (sites : Finset α) (valid : α → ℝ → Prop)
    (hLocal : ∀ a ∈ sites, ∃ δ > 0, ∀ t, 0 < t → t < δ → valid a t) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → ∀ a ∈ sites, valid a t := by
  induction sites using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ ha => (Finset.notMem_empty _ ha).elim⟩
  | @insert a sites hn ih =>
    obtain ⟨δa, hδa, hA⟩ := hLocal a (Finset.mem_insert_self _ _)
    obtain ⟨δs, hδs, hS⟩ := ih (fun w hw => hLocal w (Finset.mem_insert_of_mem hw))
    refine ⟨min δa δs, lt_min hδa hδs, fun t ht hs w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with he | hw
    · exact he.symm ▸ hA t ht (hs.trans_le (min_le_left _ _))
    · exact hS t ht (hs.trans_le (min_le_right _ _)) w hw

def GenericContact (S : Finset Lift) (u : Lift) (base stop : Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ u → b ≠ u → a ≠ b →
    (value base a - value base u) * (value stop b - value stop u) ≠
      (value base b - value base u) * (value stop a - value stop u)

theorem genericContact_of_small_drift (S : Finset Lift) (u : Lift) (base target : Point)
    (hBase : ∀ a ∈ S, a ≠ u → value base a < value base u)
    (hTurn : ∀ a ∈ S, ∀ b ∈ S, a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → GenericContact S u base (drift target t) := by
  let valid (p : Lift × Lift) (t : ℝ) := p.1 ≠ u → p.2 ≠ u → p.1 ≠ p.2 →
    (value base p.1 - value base u) * (value (drift target t) p.2 - value (drift target t) u) ≠
      (value base p.2 - value base u) * (value (drift target t) p.1 - value (drift target t) u)
  have hLocal : ∀ p ∈ S.product S, ∃ δ > 0, ∀ t, 0 < t → t < δ → valid p t := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    by_cases hn : a = u ∨ b = u ∨ a = b
    · exact ⟨1, zero_lt_one, fun _ _ _ hA hB hNe => (hn.elim hA (fun h => h.elim hB hNe)).elim⟩
    push_neg at hn
    let A := value base a - value base u
    let B := value base b - value base u
    let c0 := A * (value target b - value target u) - B * (value target a - value target u)
    let c1 := A * (b.1.1 - u.1.1) - B * (a.1.1 - u.1.1)
    let c2 := A * (b.1.2 - u.1.2) - B * (a.1.2 - u.1.2)
    have hAn : A ≠ 0 := (sub_neg.mpr (hBase a ha hn.1)).ne
    have hCoeff : c1 ≠ 0 ∨ c2 ≠ 0 := by
      by_contra! h
      have he : A * orient u.1 a.1 b.1 = (a.1.1 - u.1.1) * c2 - (a.1.2 - u.1.2) * c1 := by
        unfold orient c1 c2
        ring
      rw [h.1, h.2, mul_zero, mul_zero, sub_self] at he
      exact hTurn a ha b hb hn.1 hn.2.1 hn.2.2 ((mul_eq_zero.mp he).resolve_left hAn)
    obtain ⟨δ, hd, hNear⟩ := nonzero_trinomial_near_zero c0 c1 c2 (Or.inr hCoeff)
    refine ⟨δ, hd, fun t ht hs _ _ _ he => ?_⟩
    have hp : A * (value (drift target t) b - value (drift target t) u) -
        B * (value (drift target t) a - value (drift target t) u) = c0 + c1 * t + c2 * t ^ 2 := by
      rw [value_drift target u b t, value_drift target u a t]
      unfold c0 c1 c2
      ring
    have he' : A * (value (drift target t) b - value (drift target t) u) =
        B * (value (drift target t) a - value (drift target t) u) := he
    rw [he', sub_self] at hp
    exact hNear t ht hs hp.symm
  obtain ⟨δ, hd, hNear⟩ := finitePositiveNeighborhood (S.product S) valid hLocal
  exact ⟨δ, hd, fun t ht hs a ha b hb => hNear t ht hs (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)⟩

end ConvexLean.AreaEnvelope
