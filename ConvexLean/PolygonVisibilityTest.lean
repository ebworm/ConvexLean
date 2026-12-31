import ConvexLean.PolygonFanWords

/-! Signed segment crossings and the local-angle visibility criterion. -/
namespace ConvexLean.PolygonVisibility.VisibilityTest

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

/-- Each segment's endpoints lie strictly on opposite sides of the other line. -/
def Crosses (a b c d : Point) : Prop :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0

private theorem zero_on_openSegment {a b c d : Point} (h : orient a b c * orient a b d < 0) :
    ∃ x ∈ openSegment ℝ c d, orient a b x = 0 := by
  have lowHigh (u v : Point) (hu : orient a b u < 0) (hv : 0 < orient a b v) :
      ∃ x ∈ openSegment ℝ u v, orient a b x = 0 := by
    let U := orient a b u
    let V := orient a b v
    let r := V/(V-U)
    let s := -U/(V-U)
    have hGap : 0 < V-U := sub_pos.mpr (hu.trans hv)
    have hr : 0 < r := div_pos hv hGap
    have hs : 0 < s := div_pos (neg_pos.mpr hu) hGap
    have hSum : r+s = 1 := by
      dsimp only [r,s]
      field_simp [hGap.ne']
      ring
    refine ⟨r • u+s • v,⟨r,s,hr,hs,hSum,rfl⟩,?_⟩
    rw [orientation_combination a b u v hSum]
    change r*U+s*V = 0
    dsimp only [r,s]
    field_simp [hGap.ne']
    ring
  rcases mul_neg_iff.mp h with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · rw [openSegment_symm ℝ c d]
    exact lowHigh d c hd hc
  · exact lowHigh c d hc hd

private theorem opposite_of_zero {a b c d x : Point} (hx : x ∈ openSegment ℝ c d)
    (hz : orient a b x = 0) (hOff : ¬ (orient a b c = 0 ∧ orient a b d = 0)) :
    orient a b c * orient a b d < 0 := by
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := hx
  rw [orientation_combination a b c d hSum] at hz
  have hC : orient a b c ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add,mul_eq_zero] at hz
    exact hOff ⟨he,hz.resolve_left hs.ne'⟩
  rcases lt_or_gt_of_ne hC with hc | hc
  · apply mul_neg_of_neg_of_pos hc
    by_contra! hd
    linarith only [hz,mul_neg_of_pos_of_neg hr hc,mul_nonpos_of_nonneg_of_nonpos hs.le hd]
  · apply mul_neg_of_pos_of_neg hc
    by_contra! hd
    linarith only [hz,mul_pos hr hc,mul_nonneg hs.le hd]

private theorem lines_intersect_once {a b c d x y : Point}
    (hDet : orient a b d - orient a b c ≠ 0)
    (hAx : orient a b x = 0) (hAy : orient a b y = 0)
    (hBx : orient c d x = 0) (hBy : orient c d y = 0) : x = y := by
  have hA : (b.1-a.1)*(x.2-y.2)-(b.2-a.2)*(x.1-y.1) = 0 := by
    unfold orient at hAx hAy
    linear_combination hAx-hAy
  have hB : (d.1-c.1)*(x.2-y.2)-(d.2-c.2)*(x.1-y.1) = 0 := by
    unfold orient at hBx hBy
    linear_combination hBx-hBy
  have h₁ : (orient a b d-orient a b c)*(x.1-y.1) = 0 := by
    unfold orient
    linear_combination (d.1-c.1)*hA-(b.1-a.1)*hB
  have h₂ : (orient a b d-orient a b c)*(x.2-y.2) = 0 := by
    unfold orient
    linear_combination (d.2-c.2)*hA-(b.2-a.2)*hB
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hDet))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hDet))

theorem Crosses.intersection {a b c d : Point} (h : Crosses a b c d) :
    ∃ x ∈ openSegment ℝ a b, x ∈ openSegment ℝ c d := by
  obtain ⟨x,hx,hxLine⟩ := zero_on_openSegment h.2
  obtain ⟨y,hy,hyLine⟩ := zero_on_openSegment h.1
  have hDet : orient a b d-orient a b c ≠ 0 := by
    intro he
    have hEq := sub_eq_zero.mp he
    have hSign := h.1
    rw [hEq] at hSign
    exact (not_lt_of_ge (mul_self_nonneg _)) hSign
  have hEq := lines_intersect_once hDet
    (segment_collinear (openSegment_subset_segment _ _ _ hx)) hyLine hxLine
    (segment_collinear (openSegment_subset_segment _ _ _ hy))
  exact ⟨x,hx,hEq.symm ▸ hy⟩

/-- When `a` and `b` straddle the line `p q`, any point on both supporting
lines belongs to the open segment from `a` to `b`. -/
theorem mem_openSegment_of_crossing_lines {a b p q x : Point}
    (hSide : orient p q a * orient p q b < 0) (hPortal : orient p q x = 0)
    (hStraight : orient a b x = 0) : x ∈ openSegment ℝ a b := by
  obtain ⟨y,hy,hLine⟩ := zero_on_openSegment hSide
  have hDet : orient p q b - orient p q a ≠ 0 := by
    intro hZero
    rw [sub_eq_zero.mp hZero] at hSide
    exact (not_lt_of_ge (mul_self_nonneg _)) hSide
  have hEq := lines_intersect_once hDet hPortal hLine hStraight
    (segment_collinear (openSegment_subset_segment _ _ _ hy))
  exact hEq.symm ▸ hy

theorem crosses_of_intersection {a b c d x : Point}
    (hA : x ∈ openSegment ℝ a b) (hB : x ∈ openSegment ℝ c d)
    (haOff : ¬ (orient a b c = 0 ∧ orient a b d = 0))
    (hbOff : ¬ (orient c d a = 0 ∧ orient c d b = 0)) :
    Crosses a b c d :=
  ⟨opposite_of_zero hB (segment_collinear (openSegment_subset_segment _ _ _ hA)) haOff,
    opposite_of_zero hA (segment_collinear (openSegment_subset_segment _ _ _ hB)) hbOff⟩

theorem openSegment_nonvertex (hGP : Projection.GeneralPosition P)
    {a b : Fin n} (hab : a ≠ b) {x : Point} (hx : x ∈ openSegment ℝ (P.pt a) (P.pt b)) :
    ∀ v, x ≠ P.pt v := by
  intro v hEq
  have hCol := segment_collinear (openSegment_subset_segment _ _ _ hx)
  rw [hEq] at hCol
  have hAB : P.pt a ≠ P.pt b := fun he => hab (P.distinct he)
  rcases vertex_or_endpoint hGP hab hCol with rfl | rfl
  · exact hAB (left_mem_openSegment_iff.mp (hEq ▸ hx))
  · exact hAB (right_mem_openSegment_iff.mp (hEq ▸ hx))

/-- Membership in the closed wedge expressed in raw endpoint orientations. -/
def InWedge {p : Fin n} (L : LocalAngle P R p) (q : Point) : Prop :=
  if 0 < orient (P.pt L.previous) (P.pt p) (P.pt L.next) then
    0 ≤ orient (P.pt L.previous) (P.pt p) q ∧ 0 ≤ orient (P.pt p) (P.pt L.next) q
  else 0 ≤ orient (P.pt L.previous) (P.pt p) q ∨ 0 ≤ orient (P.pt p) (P.pt L.next) q

private theorem ray_wedge {p : Fin n} (L : LocalAngle P R p) {b x : Point}
    (hB : (P.pt p).1 < b.1) (hx : x ∈ openSegment ℝ (P.pt p) b) :
    (P.pt p).1 < x.1 ∧ (InWedge L x ↔ InWedge L b) := by
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := hx
  have hX : (r • (P.pt p)+s • b).1-(P.pt p).1 = s*(b.1-(P.pt p).1) := by
    change r*(P.pt p).1+s*b.1-(P.pt p).1 = _
    linear_combination (P.pt p).1*hSum
  refine ⟨sub_pos.mp (hX ▸ mul_pos hs (sub_pos.mpr hB)),?_⟩
  have hIn := orientation_combination (P.pt L.previous) (P.pt p) (P.pt p) b hSum
  have hOut := orientation_combination (P.pt p) (P.pt L.next) (P.pt p) b hSum
  have hIZ : orient (P.pt L.previous) (P.pt p) (P.pt p) = 0 := by unfold orient; ring
  have hOZ : orient (P.pt p) (P.pt L.next) (P.pt p) = 0 := by simp [orient]
  rw [hIZ,mul_zero,zero_add] at hIn
  rw [hOZ,mul_zero,zero_add] at hOut
  unfold InWedge
  rw [hIn,hOut]
  split <;> simp only [mul_nonneg_iff_of_pos_left hs]

private theorem local_entry {p : Fin n} (L : LocalAngle P R p) {b : Point}
    (hb : (P.pt p).1 < b.1) :
    ∃ x ∈ openSegment ℝ (P.pt p) b, x ∈ R ↔ InWedge L b := by
  have hCl : P.pt p ∈ closure (openSegment ℝ (P.pt p) b) :=
    segment_subset_closure_openSegment (left_mem_segment _ _ _)
  obtain ⟨x,hNear,hx⟩ := mem_closure_iff_nhds.mp hCl _
    (Metric.ball_mem_nhds _ L.radius_pos)
  obtain ⟨hRight,hWedge⟩ := ray_wedge L hb hx
  exact ⟨x,hx,(L.region x hNear hRight).trans hWedge⟩

private theorem no_cross_for_visible (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {a b : Fin n} (hab : a ≠ b) (hVis : Sees R (P.pt a) (P.pt b)) {e : Fin n × Fin n} (he : e ∈ S.sides) :
    ¬ Crosses (P.pt a) (P.pt b) (P.pt e.1) (P.pt e.2) := by
  intro h
  obtain ⟨x,hx,hxe⟩ := h.intersection
  have hC := openSegment_subset_segment _ _ _ hx
  have hE := openSegment_subset_segment _ _ _ hxe
  obtain ⟨ε,hε,hLine⟩ := S.localLine he (openSegment_nonvertex hGP hab hx) hE
  rcases mul_neg_iff.mp h.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact visible_no_transverse_contact S.closed hε (S.onFrontier e he hE) (segment_collinear hE) hC
      hLine hVis ha hb
  · rw [segment_symm] at hC
    rw [Sees,segment_symm] at hVis
    exact visible_no_transverse_contact S.closed hε (S.onFrontier e he hE) (segment_collinear hE) hC
      hLine hVis hb ha

private theorem no_frontier_of_clear (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {a b : Fin n} (hab : a ≠ b)
    (hSide : (a,b) ∉ S.sides) (hSide' : (b,a) ∉ S.sides)
    (hClear : ∀ e ∈ S.sides, ¬ Crosses (P.pt a) (P.pt b) (P.pt e.1) (P.pt e.2))
    {x : Point} (hx : x ∈ openSegment ℝ (P.pt a) (P.pt b)) : x ∉ frontier R := by
  intro hFront
  obtain ⟨⟨c,d⟩,he,heX⟩ := S.cover x hFront
  have heD : c ≠ d := S.distinctEndpoints (c,d) he
  have heOpen : x ∈ openSegment ℝ (P.pt c) (P.pt d) :=
    mem_openSegment_of_ne_left_right (openSegment_nonvertex hGP hab hx c).symm
      (openSegment_nonvertex hGP hab hx d).symm heX
  have haOff : ¬ (orient (P.pt a) (P.pt b) (P.pt c) = 0 ∧ orient (P.pt a) (P.pt b) (P.pt d) = 0) := by
    rintro ⟨hc,hd⟩
    rcases vertex_or_endpoint hGP hab hc with rfl | rfl <;>
      rcases vertex_or_endpoint hGP hab hd with rfl | rfl
    · exact heD rfl
    · exact hSide he
    · exact hSide' he
    · exact heD rfl
  have hbOff : ¬ (orient (P.pt c) (P.pt d) (P.pt a) = 0 ∧ orient (P.pt c) (P.pt d) (P.pt b) = 0) := by
    rintro ⟨ha,hb⟩
    rcases vertex_or_endpoint hGP heD ha with rfl | rfl <;>
      rcases vertex_or_endpoint hGP heD hb with rfl | rfl
    · exact hab rfl
    · exact hSide he
    · exact hSide' he
    · exact hab rfl
  exact hClear (c,d) he (crosses_of_intersection hx heOpen haOff hbOff)

/-- A proper crossing of two visible vertex chords lies in the polygon interior. -/
theorem visible_proper_crossing_interior (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {a b c d : Fin n} (hAB : Sees R (P.pt a) (P.pt b)) (hCD : Sees R (P.pt c) (P.pt d))
    (hCross : Crosses (P.pt a) (P.pt b) (P.pt c) (P.pt d)) :
    ∃ x ∈ interior R, x ∈ openSegment ℝ (P.pt a) (P.pt b) ∧
      x ∈ openSegment ℝ (P.pt c) (P.pt d) := by
  have ha : a ≠ b := by
    rintro rfl
    have h := hCross.1
    simp [orient] at h
  have hc : c ≠ d := by
    rintro rfl
    have h := hCross.2
    simp [orient] at h
  have hSide : (a,b) ∉ S.sides := fun he =>
    no_cross_for_visible S hGP hc hCD he ⟨hCross.2,hCross.1⟩
  have hSide' : (b,a) ∉ S.sides := by
    intro he
    apply no_cross_for_visible S hGP hc hCD he
    change Crosses (P.pt c) (P.pt d) (P.pt b) (P.pt a)
    constructor
    · rw [mul_comm]
      exact hCross.2
    · simpa only [orient_swap (P.pt b) (P.pt a), neg_mul_neg] using hCross.1
  obtain ⟨x,hx,hy⟩ := hCross.intersection
  have hClear (e : Fin n × Fin n) (he : e ∈ S.sides) := no_cross_for_visible S hGP ha hAB he
  exact ⟨x, (mem_interior_iff_notMem_frontier (hAB (openSegment_subset_segment ℝ _ _ hx))).mpr
    (no_frontier_of_clear S hGP ha hSide hSide' hClear hx),hx,hy⟩

/-- Complete for a rightward vertex pair. Polygon sides satisfy the test
    as well, since contact on the same supporting line is permitted. -/
theorem sees_iff (S : PolygonSides P R) (F : FanModel P R) {a b : Fin n}
    (hRight : (P.pt a).1 < (P.pt b).1) :
    Sees R (P.pt a) (P.pt b) ↔ InWedge (F.angle a) (P.pt b) ∧
      ∀ e ∈ S.sides, ¬ Crosses (P.pt a) (P.pt b) (P.pt e.1) (P.pt e.2) := by
  have hAB : a ≠ b := fun he => hRight.ne (congrArg (fun j => (P.pt j).1) he)
  obtain ⟨p,hp,hEntry⟩ := local_entry (F.angle a) hRight
  constructor
  · intro hVis
    exact ⟨hEntry.mp (hVis (openSegment_subset_segment _ _ _ hp)),
      fun _ he => no_cross_for_visible S F.generalPosition hAB hVis he⟩
  · rintro ⟨hWedge,hClear⟩
    have hSub : frontier R ⊆ R := by
      simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
    by_cases hSide : (a,b) ∈ S.sides
    · exact (S.onFrontier (a,b) hSide).trans hSub
    by_cases hSide' : (b,a) ∈ S.sides
    · rw [Sees,segment_symm]
      exact (S.onFrontier (b,a) hSide').trans hSub
    have hNo {x : Point} (hx : x ∈ openSegment ℝ (P.pt a) (P.pt b)) : x ∉ frontier R :=
      no_frontier_of_clear S F.generalPosition hAB hSide hSide' hClear hx
    have hpIn : p ∈ interior R := (mem_interior_iff_notMem_frontier (hEntry.mpr hWedge)).mpr (hNo hp)
    intro z hz
    by_contra hZ
    have hZa : P.pt a ≠ z := fun he => hZ (he ▸ hSub (S.vertices a))
    have hZb : P.pt b ≠ z := fun he => hZ (he ▸ hSub (S.vertices b))
    have hZO := mem_openSegment_of_ne_left_right hZa hZb hz
    obtain ⟨w,hw,hwF⟩ := segment_meets_frontier S.closed hpIn (fun h => hZ (interior_subset h))
    have hwO := (convex_openSegment (𝕜 := ℝ) _ _).segment_subset hp hZO hw
    exact hNo hwO hwF

end
end ConvexLean.PolygonVisibility.VisibilityTest
