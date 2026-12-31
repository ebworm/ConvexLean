import ConvexLean.Spec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Algebraic identities. The choice of the shear coefficient and the finite
    slope gap, and their order properties, remain separate obligations. -/
noncomputable section
namespace ConvexLean

def shear (k : ℝ) (a : Point) : Point := (a.1 + k * a.2, a.2)

theorem shear_leftInverse (k : ℝ) :
    Function.LeftInverse (shear (-k)) (shear k) := by
  intro a
  apply Prod.ext
  · change a.1 + k * a.2 + -k * a.2 = a.1
    ring
  · rfl

theorem shear_injective (k : ℝ) : Function.Injective (shear k) :=
  (shear_leftInverse k).injective

theorem orient_shear (k : ℝ) (a b c : Point) :
    orient (shear k a) (shear k b) (shear k c) = orient a b c := by
  simp only [orient, shear]
  ring

def frame (t : ℝ) (a : Point) : Point := (a.2 - t * a.1, -a.1)

theorem orient_frame (t : ℝ) (a b c : Point) :
    orient (frame t a) (frame t b) (frame t c) = orient a b c := by
  simp only [orient, frame]
  ring

def shearMap (k : ℝ) : Point →ₗ[ℝ] Point where
  toFun := shear k
  map_add' a b := by apply Prod.ext <;> simp [shear] <;> ring
  map_smul' r a := by apply Prod.ext <;> simp [shear, smul_eq_mul] <;> ring

def frameMap (t : ℝ) : Point →ₗ[ℝ] Point where
  toFun := frame t
  map_add' a b := by apply Prod.ext <;> simp [frame] <;> ring
  map_smul' r a := by apply Prod.ext <;> simp [frame, smul_eq_mul] <;> ring

theorem frame_injective (t : ℝ) : Function.Injective (frame t) := by
  intro a b h
  have hx : a.1 = b.1 := by have he := congrArg Prod.snd h; simp [frame] at he; exact he
  have hy : a.2 = b.2 := by have he := congrArg Prod.fst h; simp [frame, hx] at he; exact he
  exact Prod.ext hx hy

def reflect (a : Point) : Point := (a.1, -a.2)

def reflectMap : Point →ₗ[ℝ] Point where
  toFun := reflect
  map_add' a b := by apply Prod.ext <;> simp [reflect] <;> ring
  map_smul' r a := by apply Prod.ext <;> simp [reflect, smul_eq_mul] <;> ring

theorem reflect_injective : Function.Injective reflect := by
  have h : Function.LeftInverse reflect reflect := by
    intro a
    simp [reflect]
  exact h.injective

theorem orient_reflect (a b c : Point) :
    orient (reflect a) (reflect b) (reflect c) = -orient a b c := by
  simp only [orient, reflect]
  ring

theorem position_linear_image_iff (f : Point →ₗ[ℝ] Point) (hf : Function.Injective f)
    (S : Set Point) : InConvexPosition (f '' S) ↔ InConvexPosition S := by
  simp only [position_iff]
  have hHull (x : Point) :
      convexHull ℝ (f '' S \ {f x}) = f '' convexHull ℝ (S \ {x}) := by
    rw [← Set.image_singleton, ← Set.image_sdiff hf, f.image_convexHull]
  constructor
  · intro h x hx hh
    apply h (f x) ⟨x, hx, rfl⟩
    rw [hHull]
    exact ⟨x, hh, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩ hh
    rw [hHull] at hh
    obtain ⟨y, hy, heq⟩ := hh
    exact h x hx (hf heq ▸ hy)

theorem orient_cycle (a b c : Point) : orient a b c = orient b c a := by
  unfold orient
  ring

theorem orient_swap (a b c : Point) : orient a b c = -orient b a c := by
  unfold orient
  ring

theorem orient_swap_last (a b c : Point) : orient a b c = -orient a c b := by
  rw [orient_cycle a c b, orient_cycle c b a]
  exact orient_swap a b c

def slope (a b : Point) : ℝ := (b.2 - a.2) / (b.1 - a.1)

/-- Height of the secant line through two points with distinct horizontal coordinates. -/
def height (a b : Point) (x : ℝ) : ℝ := a.2 + slope a b * (x - a.1)

theorem height_left (a b : Point) : height a b a.1 = a.2 := by simp [height]

theorem slope_mul_dx {a b : Point} (h : b.1 ≠ a.1) :
    slope a b * (b.1 - a.1) = b.2 - a.2 := by
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem height_right {a b : Point} (h : b.1 ≠ a.1) : height a b b.1 = b.2 := by
  rw [height, slope_mul_dx h]
  ring

theorem height_reflect (a b : Point) (x : ℝ) :
    height (reflect a) (reflect b) x = -height a b x := by
  unfold height slope reflect
  rw [show -b.2 - -a.2 = -(b.2 - a.2) by ring, neg_div]
  ring

theorem slope_symm (a b : Point) : slope a b = slope b a := by
  unfold slope
  rw [← neg_sub a.2 b.2, ← neg_sub a.1 b.1, neg_div_neg_eq]

theorem orient_eq_height {a b : Point} (h : b.1 ≠ a.1) (c : Point) :
    orient a b c = (b.1 - a.1) * (c.2 - height a b c.1) := by
  have hs := slope_mul_dx (a := a) (b := b) h
  unfold orient height
  linear_combination (c.1 - a.1) * hs

theorem orient_pos_iff_above {a b c : Point} (hab : a.1 < b.1) :
    0 < orient a b c ↔ height a b c.1 < c.2 := by
  rw [orient_eq_height hab.ne' c]
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le)
      (sub_nonpos.mpr hn))) h
  · intro h
    exact mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)

theorem orient_neg_iff_below {a b c : Point} (hab : a.1 < b.1) :
    orient a b c < 0 ↔ c.2 < height a b c.1 := by
  rw [orient_eq_height hab.ne' c]
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hn))) h
  · intro h
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr h)

theorem slope_secant_sum {a b c : Point} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    slope a c * (c.1 - a.1) = slope a b * (b.1 - a.1) + slope b c * (c.1 - b.1) := by
  rw [slope_mul_dx (hab.trans hbc).ne', slope_mul_dx hab.ne', slope_mul_dx hbc.ne']
  ring

theorem slope_between {a b c : Point} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hs : slope a b < slope b c) : slope a b < slope a c ∧ slope a c < slope b c := by
  have he := slope_secant_sum hab hbc
  have hac := hab.trans hbc
  constructor
  · by_contra! hn
    have hl := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hac.le)
    have hr := mul_lt_mul_of_pos_right hs (sub_pos.mpr hbc)
    linarith
  · by_contra! hn
    have hl := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hac.le)
    have hr := mul_lt_mul_of_pos_right hs (sub_pos.mpr hab)
    linarith

theorem orient_eq_slope {a b c : Point} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    orient a b c = (b.1 - a.1) * (c.1 - b.1) * (slope b c - slope a b) := by
  have h₁ := slope_mul_dx hab.ne'
  have h₂ := slope_mul_dx hbc.ne'
  unfold orient
  linear_combination (c.1 - b.1) * h₁ - (b.1 - a.1) * h₂

theorem orient_pos_iff_slope_lt {a b c : Point} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    0 < orient a b c ↔ slope a b < slope b c := by
  rw [orient_eq_slope hab hbc]
  have hp := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hn))) h
  · intro h
    exact mul_pos hp (sub_pos.mpr h)

theorem height_affine (a b : Point) (x y r s : ℝ) (h : r + s = 1) :
    height a b (r * x + s * y) = r * height a b x + s * height a b y := by
  unfold height
  linear_combination (slope a b * a.1 - a.2) * h

theorem vertical_section_mem {S : Set Point} (hS : Convex ℝ S) {a b : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a.1 < b.1) {x : ℝ}
    (hax : a.1 ≤ x) (hxb : x ≤ b.1) : (x, height a b x) ∈ S := by
  let t := (x - a.1) / (b.1 - a.1)
  have hd : 0 < b.1 - a.1 := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ht : t * (b.1 - a.1) = x - a.1 := div_mul_cancel₀ _ hd.ne'
  have hx : (1 - t) * a.1 + t * b.1 = x := by linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hm := hS ha hb (sub_nonneg.mpr ht1) ht0 hsum
  have he : (1 - t) • a + t • b = (x, height a b x) := by
    apply Prod.ext
    · simpa [smul_eq_mul] using hx
    · change (1 - t) * a.2 + t * b.2 = height a b x
      rw [← hx, height_affine _ _ _ _ _ _ hsum, height_left, height_right hab.ne']
  rwa [he] at hm

theorem vertical_interval_mem {S : Set Point} (hS : Convex ℝ S) {x l u y : ℝ}
    (hl : (x, l) ∈ S) (hu : (x, u) ∈ S) (hly : l ≤ y) (hyu : y ≤ u) : (x, y) ∈ S := by
  rcases hly.eq_or_lt with rfl | hly'
  · exact hl
  let t := (y - l) / (u - l)
  have hd : 0 < u - l := sub_pos.mpr (hly'.trans_le hyu)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hly) hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ht : t * (u - l) = y - l := div_mul_cancel₀ _ hd.ne'
  have hsum : (1 - t) + t = 1 := by ring
  have hm := hS hl hu (sub_nonneg.mpr ht1) ht0 hsum
  have he : (1 - t) • (x, l) + t • (x, u) = (x, y) := by
    apply Prod.ext
    · change (1 - t) * x + t * x = x
      ring
    · change (1 - t) * l + t * u = y
      linarith
  rwa [he] at hm

/-- If one secant is below another at two horizontal positions, it stays below
    between those positions. -/
theorem height_le_between (a b p q : Point) {l r x : ℝ} (hlr : l < r)
    (hlx : l ≤ x) (hxr : x ≤ r)
    (hl : height a b l ≤ height p q l) (hr : height a b r ≤ height p q r) :
    height a b x ≤ height p q x := by
  let t := (x - l) / (r - l)
  have hd : 0 < r - l := sub_pos.mpr hlr
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlx) hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ht : t * (r - l) = x - l := div_mul_cancel₀ _ hd.ne'
  have hx : (1 - t) * l + t * r = x := by linarith
  have hsum : (1 - t) + t = 1 := by ring
  rw [← hx, height_affine _ _ _ _ _ _ hsum, height_affine p q _ _ _ _ hsum]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left hr ht0)

theorem height_lt_between (a b p q : Point) {l r x : ℝ} (hlr : l < r)
    (hlx : l ≤ x) (hxr : x ≤ r)
    (hl : height a b l < height p q l) (hr : height a b r < height p q r) :
    height a b x < height p q x := by
  rcases hlx.eq_or_lt with rfl | hlx'
  · exact hl
  let t := (x - l) / (r - l)
  have hd : 0 < r - l := sub_pos.mpr hlr
  have ht0 : 0 < t := div_pos (sub_pos.mpr hlx') hd
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ht : t * (r - l) = x - l := div_mul_cancel₀ _ hd.ne'
  have hx : (1 - t) * l + t * r = x := by linarith
  have hsum : (1 - t) + t = 1 := by ring
  rw [← hx, height_affine _ _ _ _ _ _ hsum, height_affine p q _ _ _ _ hsum]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr ht1))
    (mul_lt_mul_of_pos_left hr ht0)

/-- A selected point strictly between the horizontal extremes cannot lie on their chord. -/
theorem vertex_off_chord {S : Set Point} (hS : InConvexPosition S) {p b q : Point}
    (hp : p ∈ S) (hb : b ∈ S) (hq : q ∈ S) (hpb : p.1 < b.1) (hbq : b.1 < q.1) :
    b.2 ≠ height p q b.1 := by
  intro h
  apply (position_iff S).mp hS b hb
  have hp' : p ∈ S \ {b} := ⟨hp, fun e => hpb.ne (congrArg Prod.fst e)⟩
  have hq' : q ∈ S \ {b} := ⟨hq, fun e => hbq.ne' (congrArg Prod.fst e)⟩
  have hm := vertical_section_mem (convex_convexHull ℝ (S \ {b}))
    (subset_convexHull ℝ _ hp') (subset_convexHull ℝ _ hq') (hpb.trans hbq) hpb.le hbq.le
  rwa [← h] at hm

/-- Three points on the lower side of the common chord make a strict left turn.
    The end points of the triple need only differ horizontally from its middle. -/
theorem lower_vertex_turn {S : Set Point} (hS : InConvexPosition S) {a b c p q : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hpb : p.1 < b.1) (hbq : b.1 < q.1)
    (hbBelow : b.2 ≤ height p q b.1) : 0 < orient a b c := by
  by_contra! hn
  apply (position_iff S).mp hS b hb
  have ha' : a ∈ S \ {b} := ⟨ha, fun e => hab.ne (congrArg Prod.fst e)⟩
  have hc' : c ∈ S \ {b} := ⟨hc, fun e => hbc.ne' (congrArg Prod.fst e)⟩
  have hp' : p ∈ S \ {b} := ⟨hp, fun e => hpb.ne (congrArg Prod.fst e)⟩
  have hq' : q ∈ S \ {b} := ⟨hq, fun e => hbq.ne' (congrArg Prod.fst e)⟩
  have hK := convex_convexHull ℝ (S \ {b})
  have hl := vertical_section_mem hK (subset_convexHull ℝ _ ha')
    (subset_convexHull ℝ _ hc') (hab.trans hbc) hab.le hbc.le
  have hu := vertical_section_mem hK (subset_convexHull ℝ _ hp')
    (subset_convexHull ℝ _ hq') (hpb.trans hbq) hpb.le hbq.le
  have hlow : height a c b.1 ≤ b.2 := by
    by_contra! ht
    have hz := (orient_neg_iff_below (c := b) (hab.trans hbc)).mpr ht
    rw [orient_swap_last a c b] at hz
    exact (not_lt_of_ge hn) (neg_lt_zero.mp hz)
  exact vertical_interval_mem hK (x := b.1) hl hu hlow hbBelow

/-- The corresponding strict right turn on the upper side of the common chord. -/
theorem upper_vertex_turn {S : Set Point} (hS : InConvexPosition S) {a b c p q : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hpb : p.1 < b.1) (hbq : b.1 < q.1)
    (hbAbove : height p q b.1 ≤ b.2) : orient a b c < 0 := by
  have hR := (position_linear_image_iff reflectMap reflect_injective S).mpr hS
  have hmem (z : Point) (hz : z ∈ S) : reflect z ∈ reflectMap '' S := ⟨z, hz, rfl⟩
  have hneg : (reflect b).2 ≤ height (reflect p) (reflect q) (reflect b).1 := by
    rw [height_reflect]
    exact neg_le_neg hbAbove
  have ht := lower_vertex_turn hR (hmem _ ha) (hmem _ hb) (hmem _ hc)
    (hmem _ hp) (hmem _ hq) hab hbc hpb hbq hneg
  simpa only [orient_reflect, neg_pos] using ht

/-- Storage order for a rightward block is increasing in source x.
    The scan processes the list from tail to head. -/
theorem right_no_feed {u v w : Point} (h : v.1 < w.1) (hs : u.1 ≤ v.1) :
    u ≠ w := by
  intro he
  subst w
  exact (not_le.mpr h) hs

/-- Storage order for a leftward block is decreasing in source x. -/
theorem left_no_feed {u v w : Point} (h : w.1 < v.1) (hs : v.1 ≤ u.1) :
    u ≠ w := by
  intro he
  subst w
  exact (not_le.mpr h) hs

end ConvexLean
