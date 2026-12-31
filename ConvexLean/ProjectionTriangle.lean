import ConvexLean.Projection

/-! Closed and open triangles in orientation coordinates, and their relation
    to terrain visibility. -/
noncomputable section
namespace ConvexLean.Projection

def triangle (a b c : Point) : Set Point := convexHull ℝ ({a, b, c} : Set Point)

theorem triangle_coordinates {a b c z : Point} (h : 0 < orient a b c) :
    let u := orient b c z / orient a b c
    let v := orient c a z / orient a b c
    let w := orient a b z / orient a b c
    u + v + w = 1 ∧ u • a + v • b + w • c = z := by
  dsimp only
  constructor
  · field_simp [h.ne']
    unfold orient
    ring
  · apply Prod.ext
    · change (orient b c z / orient a b c) * a.1 + (orient c a z / orient a b c) * b.1 +
        (orient a b z / orient a b c) * c.1 = z.1
      field_simp [h.ne']
      unfold orient
      ring
    · change (orient b c z / orient a b c) * a.2 + (orient c a z / orient a b c) * b.2 +
        (orient a b z / orient a b c) * c.2 = z.2
      field_simp [h.ne']
      unfold orient
      ring

private theorem convex_three_mem {S : Set Point} (hS : Convex ℝ S) {a b c : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1) :
    u • a + v • b + w • c ∈ S := by
  by_cases h : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have hw1 : w = 1 := by linarith
    simpa [hu0, hv0, hw1] using hc
  · have hr : 0 < u + v := (add_nonneg hu hv).lt_of_ne (fun he => h he.symm)
    have huv : u / (u + v) + v / (u + v) = 1 := by rw [← add_div, div_self h]
    have hAB := hS ha hb (div_nonneg hu hr.le) (div_nonneg hv hr.le) huv
    have hABC := hS hAB hc hr.le hw hs
    have hu' : (u + v) * (u / (u + v)) = u := by field_simp
    have hv' : (u + v) * (v / (u + v)) = v := by field_simp
    simpa only [smul_add, smul_smul, hu', hv'] using hABC

theorem triangle_rotate (a b c : Point) : triangle a b c = triangle b c a := by
  unfold triangle
  congr 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem triangle_side {a b c : Point} (h : 0 ≤ orient a b c) :
    triangle a b c ⊆ {z | 0 ≤ orient a b z} := by
  refine convexHull_min ?_ (convex_orient_halfplane a b)
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · simp [orient]
  · simp [orient, mul_comm]
  · exact h

theorem mem_triangle_iff {a b c z : Point} (h : 0 < orient a b c) :
    z ∈ triangle a b c ↔
      0 ≤ orient a b z ∧ 0 ≤ orient b c z ∧ 0 ≤ orient c a z := by
  have h₂ : 0 < orient b c a := orient_cycle a b c ▸ h
  have h₃ : 0 < orient c a b := orient_cycle b c a ▸ h₂
  constructor
  · intro hz
    have hz₂ := triangle_rotate a b c ▸ hz
    have hz₃ := triangle_rotate b c a ▸ hz₂
    exact ⟨triangle_side h.le hz, triangle_side h₂.le hz₂, triangle_side h₃.le hz₃⟩
  · rintro ⟨ha, hb, hc⟩
    obtain ⟨hSum, hPoint⟩ := triangle_coordinates (z := z) h
    rw [← hPoint]
    exact convex_three_mem (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (div_nonneg hb h.le) (div_nonneg hc h.le) (div_nonneg ha h.le) hSum

private theorem continuous_orient (a b : Point) : Continuous (orient a b) := by
  unfold orient
  exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
    (continuous_const.mul (continuous_fst.sub continuous_const))

theorem interior_side_pos {a b c z : Point} (h : 0 < orient a b c)
    (hz : z ∈ interior {r | 0 ≤ orient a b r}) : 0 < orient a b z := by
  have hz' : 0 ≤ orient a b z := interior_subset hz
  by_contra! hNot
  have hZero : orient a b z = 0 := hNot.antisymm hz'
  let line : ℝ → Point := fun t => z + t • (z - c)
  have hCont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  let U := line ⁻¹' interior {r | 0 ≤ orient a b r}
  have hopen : IsOpen U := isOpen_interior.preimage hCont
  have h0 : (0 : ℝ) ∈ U := by
    change line 0 ∈ interior {r | 0 ≤ orient a b r}
    simpa [line] using hz
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hpos : 0 < ε / 2 := by linarith
  have hSmall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hpos]
    linarith
  have hGood : 0 ≤ orient a b (line (ε / 2)) := interior_subset (hBall hSmall)
  have hEval (t : ℝ) : orient a b (line t) = (1 + t) * orient a b z - t * orient a b c := by
    change (b.1 - a.1) * (z.2 + t * (z.2 - c.2) - a.2) -
          (b.2 - a.2) * (z.1 + t * (z.1 - c.1) - a.1) = _
    unfold orient
    ring
  rw [hEval, hZero, mul_zero, zero_sub] at hGood
  exact (neg_neg_of_pos (mul_pos hpos h)).not_ge hGood

/-- Topological interior of a positively oriented triangle is the
    intersection of its three strict left half-planes. -/
theorem mem_interior_triangle_iff {a b c z : Point} (h : 0 < orient a b c) :
    z ∈ interior (triangle a b c) ↔
      0 < orient a b z ∧ 0 < orient b c z ∧ 0 < orient c a z := by
  have h₂ : 0 < orient b c a := orient_cycle a b c ▸ h
  have h₃ : 0 < orient c a b := orient_cycle b c a ▸ h₂
  constructor
  · intro hz
    have hz₂ := triangle_rotate a b c ▸ hz
    have hz₃ := triangle_rotate b c a ▸ hz₂
    exact ⟨interior_side_pos h (interior_mono (triangle_side h.le) hz),
      interior_side_pos h₂ (interior_mono (triangle_side h₂.le) hz₂),
      interior_side_pos h₃ (interior_mono (triangle_side h₃.le) hz₃)⟩
  · intro hz
    let S := {r : Point | 0 < orient a b r ∧ 0 < orient b c r ∧ 0 < orient c a r}
    have hConst : Continuous (fun _ : Point => (0 : ℝ)) := continuous_const
    have hOpen : IsOpen S := by
      change IsOpen ({r : Point | 0 < orient a b r} ∩
        ({r : Point | 0 < orient b c r} ∩ {r : Point | 0 < orient c a r}))
      exact (isOpen_lt hConst (continuous_orient a b)).inter
        ((isOpen_lt hConst (continuous_orient b c)).inter
          (isOpen_lt hConst (continuous_orient c a)))
    refine (hOpen.subset_interior_iff.mpr ?_) hz
    rintro r ⟨hr₁, hr₂, hr₃⟩
    exact (mem_triangle_iff h).mpr ⟨hr₁.le, hr₂.le, hr₃.le⟩

theorem right_of_mem_interior_triangle {p a b z : Point}
    (ha : p.1 < a.1) (hb : p.1 < b.1) (h : 0 < orient p a b)
    (hz : z ∈ interior (triangle p a b)) : p.1 < z.1 := by
  obtain ⟨hAB, hBC, hCA⟩ := (mem_interior_triangle_iff h).mp hz
  obtain ⟨hSum, hPoint⟩ := triangle_coordinates (z := z) h
  let u := orient a b z / orient p a b
  let v := orient b p z / orient p a b
  let w := orient p a z / orient p a b
  change u + v + w = 1 at hSum
  have hX : u * p.1 + v * a.1 + w * b.1 = z.1 := congrArg Prod.fst hPoint
  have hPos := add_pos (mul_pos (div_pos hCA h) (sub_pos.mpr ha))
    (mul_pos (div_pos hAB h) (sub_pos.mpr hb))
  change 0 < v * (a.1 - p.1) + w * (b.1 - p.1) at hPos
  nlinarith only [hX, hPos, hSum, congrArg (· * p.1) hSum]

/-- With increasing rays, original triangle interiors correspond to points
    whose angular coordinate is between the endpoints and above the chord. -/
theorem mem_interior_triangle_iff_above {p a b z : Point}
    (ha : p.1 < a.1) (hb : p.1 < b.1) (hz : p.1 < z.1)
    (hab : (project p a).1 < (project p b).1) :
    z ∈ interior (triangle p a b) ↔
      (project p a).1 < (project p z).1 ∧ (project p z).1 < (project p b).1 ∧
        height (project p a) (project p b) (project p z).1 < (project p z).2 := by
  rw [mem_interior_triangle_iff ((orient_anchor_pos_iff ha hb).mpr hab),
    orient_anchor_pos_iff ha hz, orient_cycle b p z, orient_anchor_pos_iff hz hb,
    ← orient_project_pos_iff ha hb hz, orient_pos_iff_above hab, and_left_comm (a := _)]
  tauto

variable {n : ℕ}

def EmptyTriangle (P : Input n) (p a b : Fin n) : Prop :=
  ∀ z : Fin n, P.pt z ∉ interior (triangle (P.pt p) (P.pt a) (P.pt b))

/-- In general position, the projected endpoints see each other exactly
    when their anchored triangle contains no input point in its interior. -/
theorem visible_iff_emptyTriangle {P : Input n} (hGP : GeneralPosition P)
    {p : Fin n} {a b : RightVertex P p}
    (hab : (terrainPoint P p a).1 < (terrainPoint P p b).1) :
    Visible P p a b ↔ EmptyTriangle P p a b := by
  have hOri : 0 < orient (P.pt p) (P.pt a) (P.pt b) :=
    (orient_anchor_pos_iff a.property b.property).mpr hab
  constructor
  · intro hVisible z hz
    have hzr := right_of_mem_interior_triangle a.property b.property hOri hz
    obtain ⟨hAz, hzB, hzAbove⟩ :=
      (mem_interior_triangle_iff_above a.property b.property hzr hab).mp hz
    exact hzAbove.not_gt (hVisible.2 ⟨z, hzr⟩ hAz hzB)
  · intro hEmpty
    refine ⟨hab, ?_⟩
    intro z haz hzb
    have hn : ¬ height (terrainPoint P p a) (terrainPoint P p b) (terrainPoint P p z).1 <
        (terrainPoint P p z).2 := fun h =>
      hEmpty z ((mem_interior_triangle_iff_above a.property b.property z.property hab).mpr
        ⟨haz, hzb, h⟩)
    have hne : (terrainPoint P p z).2 ≠
        height (terrainPoint P p a) (terrainPoint P p b) (terrainPoint P p z).1 := by
      intro he
      have ha : (a : Fin n) ≠ b := fun h => hab.ne (congrArg (fun i : RightVertex P p =>
        (terrainPoint P p i).1) (Subtype.ext h))
      have haz' : (a : Fin n) ≠ z := fun h => haz.ne (congrArg (fun i : RightVertex P p =>
        (terrainPoint P p i).1) (Subtype.ext h))
      have hbz' : (b : Fin n) ≠ z := fun h => hzb.ne (congrArg (fun i : RightVertex P p =>
        (terrainPoint P p i).1) (Subtype.ext h.symm))
      apply hGP a b z ha haz' hbz'
      apply (orient_project_zero_iff (sub_pos.mpr a.property).ne' (sub_pos.mpr b.property).ne'
        (sub_pos.mpr z.property).ne').mp
      change orient (terrainPoint P p a) (terrainPoint P p b) (terrainPoint P p z) = 0
      rw [orient_eq_height hab.ne']
      change _ * ((terrainPoint P p z).2 -
        height (terrainPoint P p a) (terrainPoint P p b) (terrainPoint P p z).1) = 0
      rw [he, sub_self, mul_zero]
    exact lt_of_le_of_ne (le_of_not_gt hn) hne

end ConvexLean.Projection
