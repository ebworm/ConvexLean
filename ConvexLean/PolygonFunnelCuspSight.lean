import ConvexLean.PolygonFunnelLocalSight

/-! The open entrance wedge at the cusp gives a constant-size visibility
test for the last candidate outside the two internal-arm queries. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List Topology
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root p q t : Fin n}

theorem orient_on_open_ray {a b t w : Point} (hw : w ∈ openSegment ℝ a t) :
    ∃ s : ℝ, 0 < s ∧ orient a b w = s * orient a b t := by
  obtain ⟨r,s,_,hs,hSum,rfl⟩ := hw
  refine ⟨s,hs,?_⟩
  rw [orientation_combination _ _ _ _ hSum]
  have hZero : orient a b a = 0 := by simp [orient]
  rw [hZero,mul_zero,zero_add]

theorem FunnelFace.leftSightCap_initial_bound (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {w : Point} (hw : w ∈ B.leftSightCap) :
    orient (P.pt B.cusp) (P.pt B.u) w ≤ 0 := by
  by_cases hLen : 3 ≤ B.leftArm.length
  · obtain ⟨value,hNZ,hWinding,hTurn⟩ := G.winding_geometry B
    have hPair : [B.cusp,B.u] <:+: B.leftArm := List.infix_append_left
    have hSupport := (B.leftCap_filled_geometry G.sides G.generalPosition G.distinctAbscissae
      G.leftNeighborhood G.compact G.exteriorConnected G.exteriorFarLeft hWinding hNZ hTurn hLen).2
    have h := hSupport _ (B.leftCap_has_reverse_arm_edge hPair) _ (B.leftSightCap_subset_filled hw)
    rw [orient_swap (P.pt B.u) (P.pt B.cusp)] at h
    exact neg_nonneg.mp h
  · have hNil : B.left = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [FunnelBoundary.leftArm,List.length_cons] at hLen
      omega
    have hEq : B.u = p := by simpa [FunnelBoundary.leftArm,hNil] using B.leftArm_tip
    rw [hEq]
    exact (segment_collinear (show w ∈ segment ℝ (P.pt B.cusp) (P.pt p) by
      simpa only [FunnelBoundary.leftSightCap,ite_eq_right hLen] using hw)).le

theorem FunnelFace.rightSightCap_initial_bound (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {w : Point} (hw : w ∈ B.rightSightCap) :
    0 ≤ orient (P.pt B.cusp) (P.pt B.v) w := by
  obtain ⟨y,hy,rfl⟩ := hw
  have h := G.reflected.leftSightCap_initial_bound B.reflectedSwapped hy
  change orient (reflect (P.pt B.cusp)) (reflect (P.pt B.v)) y ≤ 0 at h
  have hEq : orient (reflect (P.pt B.cusp)) (reflect (P.pt B.v)) y =
      -orient (P.pt B.cusp) (P.pt B.v) (reflect y) := by
    simpa [reflect] using orient_reflect (P.pt B.cusp) (P.pt B.v) (reflect y)
  rw [hEq] at h
  exact neg_nonpos.mp h

/-- The two portal endpoints always see the opposite vertex of the face. -/
theorem FunnelFace.visible_endpoints (G : FunnelFace P R root p q t) :
    Sees R (P.pt p) (P.pt t) ∧ Sees R (P.pt q) (P.pt t) := by
  let cell := Projection.triangle (P.pt p) (P.pt q) (P.pt t)
  have hConvex : Convex ℝ cell := convex_convexHull ℝ _
  have hIn : cell ⊆ R := G.triangleInFar.trans G.split.far_subset
  have hP : P.pt p ∈ cell := subset_convexHull ℝ _ (by simp)
  have hQ : P.pt q ∈ cell := subset_convexHull ℝ _ (by simp)
  have hT : P.pt t ∈ cell := subset_convexHull ℝ _ (by simp)
  exact ⟨(hConvex.segment_subset hP hT).trans hIn,(hConvex.segment_subset hQ hT).trans hIn⟩

/-- A cusp chord passing between the two initial rays and crossing the
open portal is visible. -/
theorem FunnelFace.visible_cusp (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q)
    (hL : 0 < orient (P.pt B.cusp) (P.pt B.u) (P.pt t))
    (hR : orient (P.pt B.cusp) (P.pt B.v) (P.pt t) < 0)
    (hCross : VisibilityTest.Crosses (P.pt B.cusp) (P.pt t) (P.pt p) (P.pt q)) :
    Sees R (P.pt B.cusp) (P.pt t) := by
  let C := P.pt B.cusp
  let T := P.pt t
  let A := P.pt p
  let D := P.pt q
  let cell := Projection.triangle A D T
  have hConvex : Convex ℝ cell := convex_convexHull ℝ _
  have hP : A ∈ cell := subset_convexHull ℝ _ (by simp [A])
  have hQ : D ∈ cell := subset_convexHull ℝ _ (by simp [D])
  have hT : T ∈ cell := subset_convexHull ℝ _ (by simp [T])
  obtain ⟨value,hNZ,hWind,hTurn⟩ := G.winding_geometry B
  obtain ⟨z,hz,hPortal⟩ := hCross.intersection
  have hNear : 0 < orient A D C := by rwa [← orient_cycle]
  have hZ : orient A D z = 0 := segment_collinear (openSegment_subset_segment ℝ _ _ hPortal)
  have hInward (w : Point) (hw : w ∈ openSegment ℝ C z) : 0 < orient A D w := by
    obtain ⟨a,b,ha,_,hSum,rfl⟩ := hw
    rw [orientation_combination _ _ _ _ hSum,hZ,mul_zero,add_zero]
    exact mul_pos ha hNear
  have hLeftZ : 0 < orient C (P.pt B.u) z := by
    obtain ⟨a,ha,hEq⟩ := orient_on_open_ray (b := P.pt B.u) hz
    rw [hEq]
    exact mul_pos ha hL
  have hRightZ : orient C (P.pt B.v) z < 0 := by
    obtain ⟨a,ha,hEq⟩ := orient_on_open_ray (b := P.pt B.v) hz
    rw [hEq]
    exact mul_neg_of_pos_of_neg ha hR
  have hOff : openSegment ℝ C z ⊆ (B.trace.support P)ᶜ := by
    intro w hw
    rintro ⟨e,he,hOn⟩
    by_cases hEq : e = (p,q)
    · subst e
      exact (hInward w hw).ne' (segment_collinear hOn)
    rcases B.sightCaps_cover_trace_arms he hEq with hLeft | hRight
    · have h := G.leftSightCap_initial_bound B (hLeft hOn)
      obtain ⟨a,ha,hEq⟩ := orient_on_open_ray (b := P.pt B.u) hw
      rw [hEq] at h
      exact (not_lt_of_ge h) (mul_pos ha hLeftZ)
    · have h := G.rightSightCap_initial_bound B (hRight hOn)
      obtain ⟨a,ha,hEq⟩ := orient_on_open_ray (b := P.pt B.v) hw
      rw [hEq] at h
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg ha hRightZ)
  obtain ⟨r,hr,hGerm⟩ := hWind _ B.portal_mem_trace z hPortal
  have hClosure : z ∈ closure (openSegment ℝ C z) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ C z)
  obtain ⟨w,hw,hSample⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds z hr)
  have hNonzero : B.trace.winding P w ≠ 0 := (hGerm w hw (hInward w hSample)).trans_ne hNZ
  exact B.trace.sight_through_portal G.distinctAbscissae B.trace_subset_region G.sides.closed
    G.exteriorConnected G.exteriorFarLeft hz hSample hNonzero hOff hConvex
    (G.triangleInFar.trans G.split.far_subset)
    (hConvex.segment_subset hP hQ (openSegment_subset_segment ℝ _ _ hPortal)) hT

end

end ConvexLean.PolygonVisibility.ParentJournal
