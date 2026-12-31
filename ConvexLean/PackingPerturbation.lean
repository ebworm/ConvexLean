import ConvexLean.ChainSupport

/-! Quadratic perturbation preserving strict slope comparisons and the
disjointness of open incident-slope intervals. -/

namespace ConvexLean.CrossingBound

variable {n : ℕ} {P : Input n}

def perturbPoint (ε : ℝ) (p : Point) : Point := (p.1, p.2 - ε * p.1 ^ 2)

def perturb (P : Input n) (hx : Function.Injective fun v => (P.pt v).1) (ε : ℝ) : Input n :=
  ⟨fun v => perturbPoint ε (P.pt v), by
    intro a b h
    have he := congrArg Prod.fst h
    exact hx he⟩

theorem perturb_slope (ε : ℝ) {a b : Point} (h : b.1 ≠ a.1) :
    slope (perturbPoint ε a) (perturbPoint ε b) = slope a b - ε * (a.1 + b.1) := by
  have hs := slope_mul_dx (a := a) (b := b) h
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  change b.2 - ε * b.1 ^ 2 - (a.2 - ε * a.1 ^ 2) = (slope a b - ε * (a.1 + b.1)) * (b.1 - a.1)
  linear_combination -hs

private theorem uniform_pos {J : Type*} (s : Finset J) (margin : J → ℝ) (h : ∀ j ∈ s, 0 < margin j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ s, δ ≤ margin j := by
  by_cases he : s.Nonempty
  · obtain ⟨i, hi, hm⟩ := s.exists_min_image margin he
    exact ⟨margin i, h i hi, hm⟩
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp he
    exact ⟨1, zero_lt_one, by simp⟩

theorem exists_preserving_perturbation (P : Input n) (hx : Function.Injective fun v => (P.pt v).1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e f : Edge n, e.1 ≠ e.2 → f.1 ≠ f.2 →
      Directions.edgeSlope P e < Directions.edgeSlope P f →
      Directions.edgeSlope (perturb P hx ε) e < Directions.edgeSlope (perturb P hx ε) f := by
  classical
  let s (e : Edge n) := Directions.edgeSlope P e
  let k (e : Edge n) := (P.pt e.1).1 + (P.pt e.2).1
  let radius (ef : Edge n × Edge n) :=
    if s ef.1 < s ef.2 then (s ef.2 - s ef.1) / (|k ef.2 - k ef.1| + 1) else 1
  have hp (ef : Edge n × Edge n) : 0 < radius ef := by
    unfold radius
    split
    · exact div_pos (sub_pos.mpr ‹s ef.1 < s ef.2›) (by positivity)
    · exact zero_lt_one
  obtain ⟨δ, hδ, hMargin⟩ := uniform_pos Finset.univ radius (fun ef _ => hp ef)
  let ε := δ / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε, he, ?_⟩
  intro e f heN hfN hOrder
  have hrad := hMargin (e, f) (Finset.mem_univ _)
  change s e < s f at hOrder
  change δ ≤ (if s e < s f then (s f - s e) / (|k f - k e| + 1) else 1) at hrad
  rw [if_pos hOrder] at hrad
  have hDen : 0 < |k f - k e| + 1 := by positivity
  have hMarginMul := (le_div_iff₀ hDen).mp hrad
  have hε : ε < δ := by dsimp [ε]; linarith
  have hBound := (mul_lt_mul_of_pos_right hε hDen).trans_le hMarginMul
  have hk := mul_le_mul_of_nonneg_left (le_abs_self (k f - k e)) he.le
  change slope (perturbPoint ε (P.pt e.1)) (perturbPoint ε (P.pt e.2)) <
    slope (perturbPoint ε (P.pt f.1)) (perturbPoint ε (P.pt f.2))
  rw [perturb_slope ε (fun h => heN (hx h.symm)), perturb_slope ε (fun h => hfN (hx h.symm))]
  change s e - ε * k e < s f - ε * k f
  nlinarith only [hBound, hk, he]

theorem perturb_generalPosition (P : Input n) (hx : Function.Injective fun v => (P.pt v).1) {ε : ℝ}
    (he : 0 < ε) (hStrict : ∀ e f : Edge n, e.1 ≠ e.2 → f.1 ≠ f.2 →
      Directions.edgeSlope P e < Directions.edgeSlope P f →
      Directions.edgeSlope (perturb P hx ε) e < Directions.edgeSlope (perturb P hx ε) f) :
    Projection.GeneralPosition (perturb P hx ε) := by
  intro a b c hab hac hbc hcol
  let Q := perturb P hx ε
  have xb : (P.pt b).1 ≠ (P.pt a).1 := fun h => hab (hx h.symm)
  have xc : (P.pt c).1 ≠ (P.pt a).1 := fun h => hac (hx h.symm)
  rw [orient_eq_height (a := Q.pt a) (b := Q.pt b) xb] at hcol
  have hY := sub_eq_zero.mp ((mul_eq_zero.mp hcol).resolve_left (sub_ne_zero.mpr xb))
  have hs : Directions.edgeSlope Q (a, b) = Directions.edgeSlope Q (a, c) := by
    have hR := height_right (a := Q.pt a) (b := Q.pt c) xc
    apply mul_right_cancel₀ (sub_ne_zero.mpr xc)
    apply add_left_cancel (a := (Q.pt a).2)
    exact hY.symm.trans hR.symm
  rcases lt_trichotomy (Directions.edgeSlope P (a, b)) (Directions.edgeSlope P (a, c)) with hl | ht | hr
  · exact (hStrict (a, b) (a, c) hab hac hl).ne hs
  · change slope (perturbPoint ε (P.pt a)) (perturbPoint ε (P.pt b)) =
      slope (perturbPoint ε (P.pt a)) (perturbPoint ε (P.pt c)) at hs
    rw [perturb_slope ε xb, perturb_slope ε xc] at hs
    change slope (P.pt a) (P.pt b) = slope (P.pt a) (P.pt c) at ht
    have hn : ε * ((P.pt a).1 + (P.pt b).1) = ε * ((P.pt a).1 + (P.pt c).1) := by linarith only [hs, ht]
    exact hbc (hx (add_left_cancel (mul_left_cancel₀ he.ne' hn)))
  · exact (hStrict (a, c) (a, b) hac hab hr).ne hs.symm

theorem disjoint_incident_intervals_preserved (P : Input n) (hx : Function.Injective fun v => (P.pt v).1)
    {ε : ℝ} (he : 0 < ε) (hStrict : ∀ e f : Edge n, e.1 ≠ e.2 → f.1 ≠ f.2 →
      Directions.edgeSlope P e < Directions.edgeSlope P f →
      Directions.edgeSlope (perturb P hx ε) e < Directions.edgeSlope (perturb P hx ε) f)
    {u p v : Fin n} (hu : (P.pt u).1 < (P.pt p).1) (hv : (P.pt p).1 < (P.pt v).1)
    (hOrder : slope (P.pt p) (P.pt v) ≤ slope (P.pt u) (P.pt p)) :
    slope ((perturb P hx ε).pt p) ((perturb P hx ε).pt v) <
      slope ((perturb P hx ε).pt u) ((perturb P hx ε).pt p) := by
  rcases hOrder.lt_or_eq with hl | ht
  · exact hStrict (p, v) (u, p) (fun h => hv.ne (congrArg (fun i => (P.pt i).1) h))
      (fun h => hu.ne (congrArg (fun i => (P.pt i).1) h)) hl
  · change slope (perturbPoint ε (P.pt p)) (perturbPoint ε (P.pt v)) <
      slope (perturbPoint ε (P.pt u)) (perturbPoint ε (P.pt p))
    rw [perturb_slope ε hv.ne', perturb_slope ε hu.ne']
    have h := mul_pos he (sub_pos.mpr (hu.trans hv))
    linarith only [h, ht]

end ConvexLean.CrossingBound
