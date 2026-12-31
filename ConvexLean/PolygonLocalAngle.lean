import ConvexLean.PolygonSlopeBands

/-! Rightward visibility fans from the local oriented angle of a filled boundary. -/
namespace ConvexLean.PolygonVisibility

open Projection (GeneralPosition RightVertex terrainPoint triangle)
open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {p : Fin n}

structure LocalAngle (P : Input n) (R : Set Point) (p : Fin n) where
  previous : Fin n
  next : Fin n
  previous_ne : previous ≠ p
  next_ne : next ≠ p
  sides_ne : previous ≠ next
  region_exists : ∃ radius : ℝ, 0 < radius ∧
    ∀ x : Point, x ∈ Metric.ball (P.pt p) radius → (P.pt p).1 < x.1 →
      (x ∈ R ↔ if 0 < orient (P.pt previous) (P.pt p) (P.pt next) then
        0 ≤ orient (P.pt previous) (P.pt p) x ∧ 0 ≤ orient (P.pt p) (P.pt next) x
      else 0 ≤ orient (P.pt previous) (P.pt p) x ∨ 0 ≤ orient (P.pt p) (P.pt next) x)

/-- A radius for the local geometric proofs. The stored angle data contains only incident labels. -/
def LocalAngle.radius (L : LocalAngle P R p) : ℝ := L.region_exists.choose

theorem LocalAngle.radius_pos (L : LocalAngle P R p) : 0 < L.radius := L.region_exists.choose_spec.1

theorem LocalAngle.region (L : LocalAngle P R p) (x : Point)
    (hNear : x ∈ Metric.ball (P.pt p) L.radius) (hRight : (P.pt p).1 < x.1) :
    x ∈ R ↔ if 0 < orient (P.pt L.previous) (P.pt p) (P.pt L.next) then
      0 ≤ orient (P.pt L.previous) (P.pt p) x ∧ 0 ≤ orient (P.pt p) (P.pt L.next) x
    else 0 ≤ orient (P.pt L.previous) (P.pt p) x ∨ 0 ≤ orient (P.pt p) (P.pt L.next) x :=
  L.region_exists.choose_spec.2 x hNear hRight

def LocalAngle.incoming (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1) : SideSlope :=
  ⟨(P.pt p).1 - (P.pt L.previous).1, (P.pt L.previous).2 - (P.pt p).2,
    sub_ne_zero.mpr (fun he => L.previous_ne (hx he.symm))⟩

def LocalAngle.outgoing (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1) : SideSlope :=
  ⟨(P.pt L.next).1 - (P.pt p).1, (P.pt p).2 - (P.pt L.next).2,
    sub_ne_zero.mpr (fun he => L.next_ne (hx he))⟩

def LocalAngle.wedge (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (hGP : GeneralPosition P) : WedgeSlopes where
  incoming := L.incoming hx
  outgoing := L.outgoing hx
  convex := decide (0 < orient (P.pt L.previous) (P.pt p) (P.pt L.next))
  distinctBoundaries s hIn hOut := by
    apply hGP L.previous p L.next L.previous_ne L.sides_ne L.next_ne.symm
    unfold SideSlope.eval LocalAngle.incoming at hIn
    unfold SideSlope.eval LocalAngle.outgoing at hOut
    unfold orient
    linear_combination ((P.pt L.next).1 - (P.pt p).1) * hIn - ((P.pt p).1 - (P.pt L.previous).1) * hOut

private theorem LocalAngle.incoming_eq (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (z : Point) (hRight : (P.pt p).1 < z.1) :
    orient (P.pt L.previous) (P.pt p) z = (z.1 - (P.pt p).1) * (L.incoming hx).eval (slope (P.pt p) z) := by
  have hs := slope_mul_dx (a := P.pt p) (b := z) hRight.ne'
  unfold orient SideSlope.eval LocalAngle.incoming
  linear_combination -((P.pt p).1 - (P.pt L.previous).1) * hs

private theorem LocalAngle.outgoing_eq (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (z : Point) (hRight : (P.pt p).1 < z.1) :
    orient (P.pt p) (P.pt L.next) z = (z.1 - (P.pt p).1) * (L.outgoing hx).eval (slope (P.pt p) z) := by
  have hs := slope_mul_dx (a := P.pt p) (b := z) hRight.ne'
  unfold orient SideSlope.eval LocalAngle.outgoing
  linear_combination -((P.pt L.next).1 - (P.pt p).1) * hs

theorem LocalAngle.mem_region_iff (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (hGP : GeneralPosition P) {z : Point} (hNear : z ∈ Metric.ball (P.pt p) L.radius) (hRight : (P.pt p).1 < z.1) :
    z ∈ R ↔ slope (P.pt p) z ∈ (L.wedge hx hGP).closedAngle := by
  have hd := sub_pos.mpr hRight
  rw [L.region z hNear hRight, L.incoming_eq hx z hRight, L.outgoing_eq hx z hRight]
  unfold WedgeSlopes.closedAngle LocalAngle.wedge
  by_cases h : 0 < orient (P.pt L.previous) (P.pt p) (P.pt L.next) <;>
    simp [h, SideSlope.half, mul_nonneg_iff_of_pos_left hd]

private theorem continuous_orient_last (a b : Point) : Continuous (orient a b) := by
  unfold orient
  fun_prop

theorem LocalAngle.interior_of_openAngle (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (hGP : GeneralPosition P) {z : Point} (hNear : z ∈ Metric.ball (P.pt p) L.radius) (hRight : (P.pt p).1 < z.1)
    (hOpen : slope (P.pt p) z ∈ (L.wedge hx hGP).openAngle) : z ∈ interior R := by
  let A := {w | 0 < orient (P.pt L.previous) (P.pt p) w}
  let B := {w | 0 < orient (P.pt p) (P.pt L.next) w}
  let S := Metric.ball (P.pt p) L.radius ∩ {w : Point | (P.pt p).1 < w.1}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_orient_last _ _)
  have hB : IsOpen B := isOpen_lt continuous_const (continuous_orient_last _ _)
  have hS : IsOpen S := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)
  have hzS : z ∈ S := ⟨hNear, hRight⟩
  have hIn : 0 < (L.incoming hx).eval (slope (P.pt p) z) → z ∈ A := by
    change _ → 0 < orient (P.pt L.previous) (P.pt p) z
    rw [L.incoming_eq hx z hRight]
    exact mul_pos (sub_pos.mpr hRight)
  have hOut : 0 < (L.outgoing hx).eval (slope (P.pt p) z) → z ∈ B := by
    change _ → 0 < orient (P.pt p) (P.pt L.next) z
    rw [L.outgoing_eq hx z hRight]
    exact mul_pos (sub_pos.mpr hRight)
  apply mem_interior_iff_mem_nhds.mpr
  by_cases h : 0 < orient (P.pt L.previous) (P.pt p) (P.pt L.next)
  · have hOpen' : 0 < (L.incoming hx).eval (slope (P.pt p) z) ∧ 0 < (L.outgoing hx).eval (slope (P.pt p) z) := by
      simpa [WedgeSlopes.openAngle, LocalAngle.wedge, h] using hOpen
    apply Filter.mem_of_superset ((hS.inter (hA.inter hB)).mem_nhds ⟨hzS, hIn hOpen'.1, hOut hOpen'.2⟩)
    rintro x ⟨⟨hxNear, hxRight⟩, hxA, hxB⟩
    exact (L.region x hxNear hxRight).mpr (by rw [ite_eq_left h]; exact ⟨hxA.le, hxB.le⟩)
  · have hOpen' : 0 < (L.incoming hx).eval (slope (P.pt p) z) ∨ 0 < (L.outgoing hx).eval (slope (P.pt p) z) := by
      simpa [WedgeSlopes.openAngle, LocalAngle.wedge, h] using hOpen
    apply Filter.mem_of_superset ((hS.inter (hA.union hB)).mem_nhds ⟨hzS, hOpen'.imp hIn hOut⟩)
    rintro x ⟨⟨hxNear, hxRight⟩, hxAB⟩
    exact (L.region x hxNear hxRight).mpr (by rw [ite_eq_right h]; exact hxAB.imp (fun ha => ha.le) (fun hb => hb.le))

private theorem near_radial {a z : Point} (hz : a.1 < z.1) {S : Set Point} (hS : S ∈ 𝓝 a) :
    ∃ y ∈ S, y ∈ segment ℝ a z ∧ a.1 < y.1 ∧ slope a y = slope a z := by
  have hc : a ∈ closure (openSegment ℝ a z) := segment_subset_closure_openSegment (left_mem_segment ℝ a z)
  obtain ⟨y, hyS, hy⟩ := mem_closure_iff_nhds.mp hc S hS
  refine ⟨y, hyS, openSegment_subset_segment ℝ a z hy, ?_⟩
  obtain ⟨r, s, hr, hs, hSum, rfl⟩ := hy
  have hX : (r • a + s • z).1 - a.1 = s * (z.1 - a.1) := by
    change r * a.1 + s * z.1 - a.1 = _
    linear_combination a.1 * hSum
  have hY : (r • a + s • z).2 - a.2 = s * (z.2 - a.2) := by
    change r * a.2 + s * z.2 - a.2 = _
    linear_combination a.2 * hSum
  exact ⟨sub_pos.mp (hX ▸ mul_pos hs (sub_pos.mpr hz)), by
    unfold slope
    rw [hX, hY]
    field_simp [hs.ne', hz.ne']⟩

theorem LocalAngle.visible_direction (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (hGP : GeneralPosition P) {z : Point} (hZ : (P.pt p).1 < z.1) (hSee : Sees R (P.pt p) z) :
    slope (P.pt p) z ∈ (L.wedge hx hGP).closedAngle := by
  obtain ⟨y, hyNear, hySeg, hyRight, hySlope⟩ := near_radial hZ (Metric.ball_mem_nhds _ L.radius_pos)
  rw [← hySlope]
  exact (L.mem_region_iff hx hGP hyNear hyRight).mp (hSee hySeg)

def LocalAngle.part (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (hGP : GeneralPosition P) (j : Bool) : Set (RightVertex P p) :=
  {v | Sees R (P.pt p) (P.pt v.val) ∧ (terrainPoint P p v).1 ∈ (L.wedge hx hGP).band j}

theorem LocalAngle.visible_part (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (hGP : GeneralPosition P) (v : RightVertex P p) (hSee : Sees R (P.pt p) (P.pt v.val)) :
    ∃! j, v ∈ L.part hx hGP j := by
  let W := L.wedge hx hGP
  have hs : (terrainPoint P p v).1 ∈ W.closedAngle := L.visible_direction hx hGP v.property hSee
  rw [← W.band_cover] at hs
  rcases hs with hs | hs
  · exact ⟨false, ⟨hSee, hs⟩, fun j hj => W.band_unique hj.2 hs⟩
  · exact ⟨true, ⟨hSee, hs⟩, fun j hj => W.band_unique hj.2 hs⟩

theorem LocalAngle.triangle_directions (L : LocalAngle P R p) (hx : Function.Injective fun v => (P.pt v).1)
    (hGP : GeneralPosition P) (a b : RightVertex P p) (hab : (terrainPoint P p a).1 < (terrainPoint P p b).1)
    (hTri : triangle (P.pt p) (P.pt a.val) (P.pt b.val) ⊆ R) :
    Set.Icc (terrainPoint P p a).1 (terrainPoint P p b).1 ⊆ (L.wedge hx hGP).closedAngle := by
  intro s ⟨hsA, hsB⟩
  let q := P.pt p
  let A := P.pt a.val
  let B := P.pt b.val
  let z := (q.1 + 1, q.2 + s)
  have hzRight : q.1 < z.1 := by dsimp [z]; linarith
  have hzSlope : slope q z = s := by dsimp [z, slope]; ring_nf
  have hPos : 0 < orient q A B := (Projection.orient_anchor_pos_iff a.property b.property).mpr hab
  have hBase : 0 < orient A B q := by rw [← orient_cycle q A B]; exact hPos
  obtain ⟨y, ⟨hyNear, hyBase⟩, _, hyRight, hy⟩ := near_radial hzRight
    (Filter.inter_mem (Metric.ball_mem_nhds _ L.radius_pos)
      ((isOpen_lt (f := fun _ : Point => (0 : ℝ)) continuous_const (continuous_orient_last A B)).mem_nhds hBase))
  have hySlope : slope q y = s := hy.trans hzSlope
  have hSide₁ : 0 ≤ orient q A y := by
    rw [Projection.orient_anchor_eq (sub_pos.mpr a.property).ne' (sub_pos.mpr hyRight).ne']
    change 0 ≤ _ * (slope q y - slope q A)
    exact mul_nonneg (mul_nonneg (sub_pos.mpr a.property).le (sub_pos.mpr hyRight).le) (by rw [hySlope]; exact sub_nonneg.mpr hsA)
  have hSide₂ : 0 ≤ orient B q y := by
    rw [orient_cycle B q y, Projection.orient_anchor_eq (sub_pos.mpr hyRight).ne' (sub_pos.mpr b.property).ne']
    change 0 ≤ _ * (slope q B - slope q y)
    exact mul_nonneg (mul_nonneg (sub_pos.mpr hyRight).le (sub_pos.mpr b.property).le) (by rw [hySlope]; exact sub_nonneg.mpr hsB)
  rw [← hySlope]
  exact (L.mem_region_iff hx hGP hyNear hyRight).mp (hTri ((Projection.mem_triangle_iff hPos).mpr ⟨hSide₁, hyBase.le, hSide₂⟩))

theorem LocalAngle.pair_visibility (L : LocalAngle P R p) (B : EmbeddedBoundary P R)
    (hx : Function.Injective fun v => (P.pt v).1) (hGP : GeneralPosition P) (hConnected : IsPreconnected Rᶜ)
    {a b : RightVertex P p} {i j : Bool} (ha : a ∈ L.part hx hGP i) (hb : b ∈ L.part hx hGP j)
    (hab : (terrainPoint P p a).1 < (terrainPoint P p b).1)
    (hOutside : ∃ z, z ∉ R ∧ z ∉ triangle (P.pt p) (P.pt a.val) (P.pt b.val)) :
    Sees R (P.pt a.val) (P.pt b.val) ↔ i = j ∧ VisibleIn P p (L.part hx hGP i) a b := by
  let W := L.wedge hx hGP
  have hPos := (Projection.orient_anchor_pos_iff a.property b.property).mpr hab
  have hSame (hSee : Sees R (P.pt a.val) (P.pt b.val)) : i = j := by
    have hBack : Sees R (P.pt b.val) (P.pt p) := by
      rw [Sees, segment_symm]
      exact hb.1
    have hTri := visible_triangle hPos hConnected hOutside ha.1 hSee hBack
    exact W.same_band_of_between hab.le ha.2 hb.2 (L.triangle_directions hx hGP a b hab hTri)
  have hEquiv (he : i = j) : Sees R (P.pt a.val) (P.pt b.val) ↔ VisibleIn P p (L.part hx hGP i) a b := by
    have hb' : b ∈ L.part hx hGP i := he.symm ▸ hb
    have hCover : Set.Icc (terrainPoint P p a).1 (terrainPoint P p b).1 ⊆ W.closedAngle := by
      intro s hs
      exact W.band_subset i (W.band_interval i ha.2 hb'.2 hs.1 hs.2)
    have hSlopes {z : Point} (hz : z ∈ interior (triangle (P.pt p) (P.pt a.val) (P.pt b.val))) :
        ∃ hRight : (P.pt p).1 < z.1, (terrainPoint P p a).1 < slope (P.pt p) z ∧ slope (P.pt p) z < (terrainPoint P p b).1 := by
      have hRight := Projection.right_of_mem_interior_triangle a.property b.property hPos hz
      obtain ⟨h₁, h₂, _⟩ := (Projection.mem_interior_triangle_iff_above a.property b.property hRight hab).mp hz
      exact ⟨hRight, h₁, h₂⟩
    apply B.fan_pair_visibility hGP hConnected hab ha.1 hb.1 hOutside
    · intro z hz
      obtain ⟨hRight, hZA, hZB⟩ := hSlopes hz
      obtain ⟨y, hyNear, hy, hyRight, hySlope⟩ := near_radial hRight (Metric.ball_mem_nhds _ L.radius_pos)
      refine ⟨y, hy, L.interior_of_openAngle hx hGP hyNear hyRight ?_⟩
      rw [hySlope]
      exact W.strict_between hZA hZB hCover
    · intro v hv hSee
      obtain ⟨_, hVA, hVB⟩ := hSlopes hv
      exact ⟨hSee, W.band_interval i ha.2 hb'.2 hVA.le hVB.le⟩
  exact ⟨fun h => ⟨hSame h, (hEquiv (hSame h)).mp h⟩, fun ⟨he, h⟩ => (hEquiv he).mpr h⟩

end
end ConvexLean.PolygonVisibility
