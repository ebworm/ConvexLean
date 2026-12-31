import ConvexLean.AffineBox
import ConvexLean.CrossingBound
import ConvexLean.Projection

/-! Weighted interpolation for the planar inequality (11) of Lemma 7.2. -/

namespace ConvexLean.CrossingBound

open scoped BigOperators

variable {n : ℕ}

abbrev Variable (n : ℕ) := Sum (Fin n) (Edge n)

def edgeFactors (e : Edge n) : Finset (Variable n) :=
  {Sum.inl e.1, Sum.inl e.2, Sum.inr e}

def edgeWeight (w : Variable n → ℝ) (e : Edge n) : ℝ :=
  w (Sum.inl e.1) * w (Sum.inl e.2) * w (Sum.inr e)

def DistinctEnds (e f : Edge n) : Prop := Disjoint ({e.1, e.2} : Finset (Fin n)) {f.1, f.2}

private theorem height_rev {a b : Point} (h : b.1 ≠ a.1) (x : ℝ) :
    height b a x = height a b x := by
  have hs := slope_mul_dx (a := a) (b := b) h
  unfold height
  rw [← slope_symm a b]
  linear_combination -hs

private theorem collinear_of_equal_height {a b c : Point} {t : ℝ}
    (hb : b.1 ≠ a.1) (hc : c.1 ≠ a.1) (ht : t ≠ a.1)
    (he : height a b t = height a c t) : orient a b c = 0 := by
  have hh : slope a b * (t - a.1) = slope a c * (t - a.1) := add_left_cancel he
  have hs := mul_right_cancel₀ (sub_ne_zero.mpr ht) hh
  have hHeight : height a b c.1 = c.2 := by
    simpa only [height, hs] using height_right (a := a) (b := c) hc
  rw [orient_eq_height hb c, hHeight, sub_self, mul_zero]

/-- In general position two distinct crossing edges have four distinct endpoints. -/
theorem crossing_distinctEnds {P : Input n} (hGP : Projection.GeneralPosition P) {e f : Edge n}
    (hRightE : (P.pt e.1).1 < (P.pt e.2).1) (hRightF : (P.pt f.1).1 < (P.pt f.2).1)
    (hne : e ≠ f) (h : Crosses P e f) : DistinctEnds e f := by
  obtain ⟨t, he₁, he₂, hf₁, hf₂, hEq⟩ := h
  have heNe : e.1 ≠ e.2 := fun h => hRightE.ne (congrArg (fun i => (P.pt i).1) h)
  have hfNe : f.1 ≠ f.2 := fun h => hRightF.ne (congrArg (fun i => (P.pt i).1) h)
  apply Finset.disjoint_left.mpr
  intro v hv hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
  rcases hv with he | he <;> rcases hw with hf | hf
  · have hs := he.symm.trans hf
    have ht : e.2 ≠ f.2 := fun h => hne (Prod.ext hs h)
    have ha : e.1 ≠ f.2 := fun h => hfNe (hs.symm.trans h)
    apply hGP e.1 e.2 f.2 heNe ha ht
    apply collinear_of_equal_height hRightE.ne' (by rw [hs]; exact hRightF.ne') he₁.ne'
    simpa only [← hs] using hEq
  · have hs := he.symm.trans hf
    exact (lt_irrefl t) (hf₂.trans (hs ▸ he₁))
  · have hs := he.symm.trans hf
    exact (lt_irrefl t) (he₂.trans (hs.symm ▸ hf₁))
  · have hs := he.symm.trans hf
    have ht : e.1 ≠ f.1 := fun h => hne (Prod.ext h hs)
    have ha : e.2 ≠ f.1 := fun h => hfNe (h.symm.trans hs)
    apply hGP e.2 e.1 f.1 heNe.symm ha ht
    apply collinear_of_equal_height hRightE.ne (by rw [hs]; exact hRightF.ne) he₂.ne
    calc
      _ = height (P.pt e.1) (P.pt e.2) t := height_rev hRightE.ne' t
      _ = height (P.pt f.1) (P.pt f.2) t := hEq
      _ = height (P.pt f.2) (P.pt f.1) t := (height_rev hRightF.ne' t).symm
      _ = _ := by rw [hs]

private theorem prod_edgeFactors (w : Variable n → ℝ) {e : Edge n} (he : e.1 ≠ e.2) :
    (∏ i ∈ edgeFactors e, w i) = edgeWeight w e := by
  classical
  simp [edgeFactors, edgeWeight, Finset.prod_insert, he, mul_assoc]

private theorem factors_disjoint {e f : Edge n} (h : DistinctEnds e f) (hef : e ≠ f) :
    Disjoint (edgeFactors e) (edgeFactors f) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  cases i with
  | inl v =>
    exact Finset.disjoint_left.mp h (by simpa [edgeFactors] using hi : v ∈ ({e.1, e.2} : Finset (Fin n)))
      (by simpa [edgeFactors] using hj)
  | inr g =>
    have he : g = e := by simpa [edgeFactors] using hi
    have hf : g = f := by simpa [edgeFactors] using hj
    exact hef (he.symm.trans hf)

noncomputable def polynomial (P : Input n) (E : Finset (Edge n)) (w : Variable n → ℝ) : ℝ :=
  (∑ e ∈ E, ∏ i ∈ edgeFactors e, w i) - 3 * (∑ v : Fin n, w (Sum.inl v)) -
    ∑ pair ∈ crossingPairs P E, ∏ i ∈ edgeFactors pair.1 ∪ edgeFactors pair.2, w i

theorem polynomial_affine (P : Input n) (E : Finset (Edge n)) : AffineBox.SeparatelyAffine (polynomial P E) := by
  apply AffineBox.SeparatelyAffine.sub
  · apply AffineBox.SeparatelyAffine.sub
    · exact AffineBox.sum _ _ (fun e _ => AffineBox.product (edgeFactors e))
    · apply AffineBox.SeparatelyAffine.mul_const _ 3
      apply AffineBox.sum
      intro v _
      simpa using AffineBox.product ({Sum.inl v} : Finset (Variable n))
  · exact AffineBox.sum _ _ (fun pair _ => AffineBox.product (edgeFactors pair.1 ∪ edgeFactors pair.2))

theorem polynomial_eq (P : Input n) (E : Finset (Edge n)) (w : Variable n → ℝ)
    (hEnds : ∀ e ∈ E, e.1 ≠ e.2)
    (hCrossEnds : ∀ ef ∈ crossingPairs P E, DistinctEnds ef.1 ef.2) :
    polynomial P E w = (∑ e ∈ E, edgeWeight w e) - 3 * (∑ v : Fin n, w (Sum.inl v)) -
      ∑ pair ∈ crossingPairs P E, edgeWeight w pair.1 * edgeWeight w pair.2 := by
  unfold polynomial
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun e he => prod_edgeFactors w (hEnds e he))
  · apply Finset.sum_congr rfl
    intro ef hef
    obtain ⟨he, hf, hp, _⟩ := mem_crossingPairs.mp hef
    have hne : ef.1 ≠ ef.2 := by
      intro h
      rw [h] at hp
      exact hp.elim (fun ht => lt_irrefl _ ht) (fun ht => lt_irrefl _ ht.2)
    rw [Finset.prod_union (factors_disjoint (hCrossEnds ef hef) hne),
      prod_edgeFactors w (hEnds _ he), prod_edgeFactors w (hEnds _ hf)]

private theorem sum_corners_eq_card {A : Type*} (s : Finset A) (w : A → ℝ)
    (hw : ∀ a ∈ s, w a = 0 ∨ w a = 1) :
    (∑ a ∈ s, w a) = ((s.filter fun a => w a = 1).card : ℝ) := by
  classical
  have he (a : A) (ha : a ∈ s) : w a = if w a = 1 then 1 else 0 := by
    rcases hw a ha with h | h <;> simp [h]
  rw [Finset.sum_congr rfl he, ← Finset.sum_filter]
  simp

private theorem edgeWeight_corner {w : Variable n → ℝ}
    (hw : ∀ i, w i = 0 ∨ w i = 1) (e : Edge n) : edgeWeight w e = 0 ∨ edgeWeight w e = 1 := by
  rcases hw (Sum.inl e.1) with h₁ | h₁ <;> rcases hw (Sum.inl e.2) with h₂ | h₂ <;>
    rcases hw (Sum.inr e) with h₃ | h₃ <;> simp [edgeWeight, h₁, h₂, h₃]

theorem polynomial_nonpos_on_corners (P : Input n) (E : Finset (Edge n))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRight : ∀ e ∈ E, (P.pt e.1).1 < (P.pt e.2).1)
    (hCrossEnds : ∀ ef ∈ crossingPairs P E, DistinctEnds ef.1 ef.2)
    (w : Variable n → ℝ) (hw : ∀ i, w i = 0 ∨ w i = 1) : polynomial P E w ≤ 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v => w (Sum.inl v) = 1
  let F := E.filter fun e => edgeWeight w e = 1
  have hSupport : ∀ e ∈ F, e.1 ∈ S ∧ e.2 ∈ S := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    rcases hw (Sum.inl e.1) with h₁ | h₁
    · simp [edgeWeight, h₁] at h
    rcases hw (Sum.inl e.2) with h₂ | h₂
    · simp [edgeWeight, h₂] at h
    · exact ⟨by simp [S, h₁], by simp [S, h₂]⟩
  have hmul (e f : Edge n) : edgeWeight w e * edgeWeight w f = 1 ↔
      edgeWeight w e = 1 ∧ edgeWeight w f = 1 := by
    rcases edgeWeight_corner hw e with h₁ | h₁ <;>
      rcases edgeWeight_corner hw f with h₂ | h₂ <;> simp [h₁, h₂]
  have hFilteredPairs : (crossingPairs P E).filter (fun ef => edgeWeight w ef.1 * edgeWeight w ef.2 = 1) =
      crossingPairs P F := by
    ext ef
    obtain ⟨e, f⟩ := ef
    simp [mem_crossingPairs, F, hmul, and_assoc, and_left_comm, and_comm]
  have hE := edge_card_le_support_crossings P S F hx hSupport
    (fun e he => hRight e (Finset.mem_filter.mp he).1)
  have hEreal : (F.card : ℝ) ≤ 3 * (S.card : ℝ) + ((crossingPairs P F).card : ℝ) := by
    exact_mod_cast hE
  rw [polynomial_eq P E w (fun e he h => (hRight e he).ne (congrArg (fun i => (P.pt i).1) h)) hCrossEnds]
  rw [sum_corners_eq_card E _ (fun e _ => edgeWeight_corner hw e),
    sum_corners_eq_card Finset.univ _ (fun i _ => hw (Sum.inl i)),
    sum_corners_eq_card (crossingPairs P E) _ (fun ef _ => by
      rcases edgeWeight_corner hw ef.1 with h₁ | h₁ <;>
        rcases edgeWeight_corner hw ef.2 with h₂ | h₂ <;> simp [h₁, h₂]), hFilteredPairs]
  change (F.card : ℝ) - 3 * (S.card : ℝ) - ((crossingPairs P F).card : ℝ) ≤ 0
  linarith

/-- Vertex and edge weights are interpolated from the unweighted inequality. -/
theorem weighted_planar (P : Input n) (E : Finset (Edge n))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRight : ∀ e ∈ E, (P.pt e.1).1 < (P.pt e.2).1)
    (hCrossEnds : ∀ ef ∈ crossingPairs P E, DistinctEnds ef.1 ef.2)
    (w : Variable n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ e ∈ E, edgeWeight w e) ≤ 3 * (∑ v : Fin n, w (Sum.inl v)) +
      ∑ pair ∈ crossingPairs P E, edgeWeight w pair.1 * edgeWeight w pair.2 := by
  have h := AffineBox.nonpos_of_corners (polynomial_affine P E)
    (polynomial_nonpos_on_corners P E hx hRight hCrossEnds) w hw
  rw [polynomial_eq P E w (fun e he h => (hRight e he).ne (congrArg (fun i => (P.pt i).1) h)) hCrossEnds] at h
  linarith

/-- Equation (11), obtained by taking the same retention weight at every vertex. -/
theorem weighted_planar_uniform (P : Input n) (E : Finset (Edge n))
    (hx : Function.Injective fun i => (P.pt i).1)
    (hRight : ∀ e ∈ E, (P.pt e.1).1 < (P.pt e.2).1)
    (hCrossEnds : ∀ ef ∈ crossingPairs P E, DistinctEnds ef.1 ef.2)
    (z : Edge n → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ρ ^ 2 * (∑ e ∈ E, z e) ≤ 3 * ρ * n +
      ρ ^ 4 * ∑ ef ∈ crossingPairs P E, z ef.1 * z ef.2 := by
  let w : Variable n → ℝ := Sum.elim (fun _ => ρ) z
  have hw (i : Variable n) : 0 ≤ w i ∧ w i ≤ 1 := by cases i; exact hρ; exact hz _
  have h := weighted_planar P E hx hRight hCrossEnds w hw
  have hEdge : (∑ e ∈ E, edgeWeight w e) = ρ ^ 2 * ∑ e ∈ E, z e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => by simp [edgeWeight, w, pow_two])
  have hPair : (∑ ef ∈ crossingPairs P E, edgeWeight w ef.1 * edgeWeight w ef.2) =
      ρ ^ 4 * ∑ ef ∈ crossingPairs P E, z ef.1 * z ef.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ef _
    simp [edgeWeight, w]
    ring
  rw [hEdge, hPair] at h
  simpa [w, mul_assoc, mul_left_comm, mul_comm] using h

theorem weighted_planar_uniform_of_generalPosition (P : Input n) (E : Finset (Edge n))
    (hx : Function.Injective fun i => (P.pt i).1) (hGP : Projection.GeneralPosition P)
    (hRight : ∀ e ∈ E, (P.pt e.1).1 < (P.pt e.2).1)
    (z : Edge n → ℝ) (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ρ ^ 2 * (∑ e ∈ E, z e) ≤ 3 * ρ * n +
      ρ ^ 4 * ∑ ef ∈ crossingPairs P E, z ef.1 * z ef.2 := by
  apply weighted_planar_uniform P E hx hRight _ z hz ρ hρ
  intro ef hef
  obtain ⟨he, hf, hp, hc⟩ := mem_crossingPairs.mp hef
  have hne : ef.1 ≠ ef.2 := by
    intro h
    rw [h] at hp
    exact hp.elim (fun ht => lt_irrefl _ ht) (fun ht => lt_irrefl _ ht.2)
  exact crossing_distinctEnds hGP (hRight _ he) (hRight _ hf) hne hc

end ConvexLean.CrossingBound
