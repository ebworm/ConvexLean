import ConvexLean.Boundary

/-! The fixed-anchor projective change of coordinates in Lemma 3.1. -/
noncomputable section
namespace ConvexLean.Projection

def dx (p q : Point) : ℝ := q.1 - p.1

def project (p q : Point) : Point := (slope p q, 1 / dx p q)

def inverse (p q : Point) : Point := (p.1 + 1 / q.2, p.2 + q.1 / q.2)

theorem inverse_project {p q : Point} (h : 0 < dx p q) :
    inverse p (project p q) = q := by
  apply Prod.ext
  · change p.1 + 1 / (1 / dx p q) = q.1
    simp [one_div, dx]
  · change p.2 + slope p q / (1 / dx p q) = q.2
    rw [div_eq_mul_inv, one_div, inv_inv]
    change p.2 + slope p q * (q.1 - p.1) = q.2
    rw [slope_mul_dx (show q.1 ≠ p.1 from (sub_pos.mp h).ne')]
    ring

theorem project_injective {p q r : Point} (hq : p.1 < q.1) (hr : p.1 < r.1)
    (he : project p q = project p r) : q = r :=
  (inverse_project (sub_pos.mpr hq)).symm.trans
    ((congrArg (inverse p) he).trans (inverse_project (sub_pos.mpr hr)))

theorem orient_anchor_eq {p q r : Point} (hq : dx p q ≠ 0) (hr : dx p r ≠ 0) :
    orient p q r = dx p q * dx p r * ((project p r).1 - (project p q).1) := by
  have h₁ := slope_mul_dx (a := p) (b := q) (sub_ne_zero.mp hq)
  have h₂ := slope_mul_dx (a := p) (b := r) (sub_ne_zero.mp hr)
  unfold orient project dx
  linear_combination (r.1 - p.1) * h₁ - (q.1 - p.1) * h₂

theorem orient_anchor_pos_iff {p q r : Point} (hq : p.1 < q.1) (hr : p.1 < r.1) :
    0 < orient p q r ↔ (project p q).1 < (project p r).1 := by
  have hq' : 0 < dx p q := sub_pos.mpr hq
  have hr' : 0 < dx p r := sub_pos.mpr hr
  rw [orient_anchor_eq hq'.ne' hr'.ne', mul_pos_iff_of_pos_left (mul_pos hq' hr'), sub_pos]

/-- For three rightward points the projective map preserves orientation
    up to the positive product of their translated horizontal coordinates. -/
theorem orient_project_eq {p a b c : Point}
    (ha : dx p a ≠ 0) (hb : dx p b ≠ 0) (hc : dx p c ≠ 0) :
    orient (project p a) (project p b) (project p c) =
      orient a b c / (dx p a * dx p b * dx p c) := by
  simp only [orient, project, slope, dx]
  field_simp [show a.1 - p.1 ≠ 0 from ha, show b.1 - p.1 ≠ 0 from hb,
    show c.1 - p.1 ≠ 0 from hc]
  ring

theorem orient_project_pos_iff {p a b c : Point}
    (ha : p.1 < a.1) (hb : p.1 < b.1) (hc : p.1 < c.1) :
    0 < orient (project p a) (project p b) (project p c) ↔ 0 < orient a b c := by
  have ha' : 0 < dx p a := sub_pos.mpr ha
  have hb' : 0 < dx p b := sub_pos.mpr hb
  have hc' : 0 < dx p c := sub_pos.mpr hc
  rw [orient_project_eq ha'.ne' hb'.ne' hc'.ne',
    div_pos_iff_of_pos_right (mul_pos (mul_pos ha' hb') hc')]

theorem orient_project_zero_iff {p a b c : Point}
    (ha : dx p a ≠ 0) (hb : dx p b ≠ 0) (hc : dx p c ≠ 0) :
    orient (project p a) (project p b) (project p c) = 0 ↔ orient a b c = 0 := by
  rw [orient_project_eq ha hb hc, div_eq_zero_iff]
  simp [ha, hb, hc]

/-- A convex combination of rightward points is mapped to the combination
    with weights scaled by the translated horizontal coordinates. -/
theorem project_segment_formula {p a b : Point} {s t : ℝ}
    (ha : p.1 < a.1) (hb : p.1 < b.1) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    let c : Point := s • a + t • b
    let u := s * dx p a / dx p c
    let v := t * dx p b / dx p c
    0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ project p c = u • project p a + v • project p b := by
  intro c u v
  have hx : dx p c = s * dx p a + t * dx p b := by
    change s * a.1 + t * b.1 - p.1 = s * (a.1 - p.1) + t * (b.1 - p.1)
    linear_combination p.1 * hst
  have hxa : 0 < dx p a := sub_pos.mpr ha
  have hxb : 0 < dx p b := sub_pos.mpr hb
  have hxc : 0 < dx p c := by
    rw [hx]
    rcases hs.eq_or_lt with rfl | hs'
    · have : t = 1 := by linarith
      simp [this, hxb]
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' hxa) (mul_nonneg ht hxb.le)
  refine ⟨div_nonneg (mul_nonneg hs hxa.le) hxc.le, div_nonneg (mul_nonneg ht hxb.le) hxc.le, ?_, ?_⟩
  · change s * dx p a / dx p c + t * dx p b / dx p c = 1
    rw [← add_div, ← hx, div_self hxc.ne']
  · apply Prod.ext
    · change (c.2 - p.2) / dx p c =
        (s * dx p a / dx p c) * ((a.2 - p.2) / dx p a) +
          (t * dx p b / dx p c) * ((b.2 - p.2) / dx p b)
      field_simp [hxa.ne', hxb.ne', hxc.ne']
      change s * a.2 + t * b.2 - p.2 = _
      linear_combination p.2 * hst
    · change 1 / dx p c =
        (s * dx p a / dx p c) * (1 / dx p a) + (t * dx p b / dx p c) * (1 / dx p b)
      field_simp [hxa.ne', hxb.ne', hxc.ne']
      linarith

variable {n : ℕ}

def GeneralPosition (P : Input n) : Prop :=
  ∀ p q r : Fin n, p ≠ q → p ≠ r → q ≠ r → orient (P.pt p) (P.pt q) (P.pt r) ≠ 0

abbrev RightVertex (P : Input n) (p : Fin n) := {q : Fin n // (P.pt p).1 < (P.pt q).1}

def terrainPoint (P : Input n) (p : Fin n) (q : RightVertex P p) : Point :=
  project (P.pt p) (P.pt q.val)

theorem terrainSlope_injective {P : Input n} {p : Fin n} (hGP : GeneralPosition P) :
    Function.Injective (fun q : RightVertex P p => (terrainPoint P p q).1) := by
  intro q r h
  apply Subtype.ext
  by_contra hne
  have hq := q.property
  have hr := r.property
  have hNonzero := hGP p q r
    (fun h => hq.ne (congrArg (fun i => (P.pt i).1) h))
    (fun h => hr.ne (congrArg (fun i => (P.pt i).1) h)) hne
  apply hNonzero
  rw [orient_anchor_eq (sub_pos.mpr hq).ne' (sub_pos.mpr hr).ne']
  change (project (P.pt p) (P.pt q)).1 = (project (P.pt p) (P.pt r)).1 at h
  rw [h, sub_self, mul_zero]

/-- Visibility for a left-to-right pair in the projected terrain. -/
def Visible (P : Input n) (p : Fin n) (a b : RightVertex P p) : Prop :=
  (terrainPoint P p a).1 < (terrainPoint P p b).1 ∧
    ∀ z : RightVertex P p,
      (terrainPoint P p a).1 < (terrainPoint P p z).1 →
      (terrainPoint P p z).1 < (terrainPoint P p b).1 →
      (terrainPoint P p z).2 <
        height (terrainPoint P p a) (terrainPoint P p b) (terrainPoint P p z).1

end ConvexLean.Projection
