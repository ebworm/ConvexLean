import ConvexLean.PolygonTautQuadrant
import ConvexLean.PolygonFunnelRayCorner
import ConvexLean.PolygonFunnelCycleWinding
import ConvexLean.PolygonCutChildModels

/-! A visible turn cannot be shortened exactly when the two rays enclose
part of the open exterior angle. The predicate uses no distances. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Projection (triangle)
open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def turnBlocksShortcut (P : Input n) (boundary : Equiv.Perm (Fin n)) (a v b : Fin n) : Prop :=
  let l := P.pt (boundary.symm v)
  let center := P.pt v
  let r := P.pt (boundary v)
  ¬ 0 < orient l center r ∧
    crossesOpenQuadrant (orient l center (P.pt a)) (orient l center (P.pt b))
      (orient center r (P.pt a)) (orient center r (P.pt b))

def turnBlocksShortcutTest (P : Input n) (boundary : Equiv.Perm (Fin n)) (a v b : Fin n) : Bool :=
  let l := P.pt (boundary.symm v)
  let center := P.pt v
  let r := P.pt (boundary v)
  let aL := orient l center (P.pt a)
  let bL := orient l center (P.pt b)
  let aR := orient center r (P.pt a)
  let bR := orient center r (P.pt b)
  !decide (0 < orient l center r) &&
    ((decide (aL < 0) && decide (bR < 0) && decide (bL*aR < aL*bR)) ||
     (decide (bL < 0) && decide (aR < 0) && decide (aL*bR < bL*aR)))

theorem turnBlocksShortcutTest_spec (P : Input n) (boundary : Equiv.Perm (Fin n)) (a v b : Fin n) :
    turnBlocksShortcutTest P boundary a v b = true ↔ turnBlocksShortcut P boundary a v b := by
  simp [turnBlocksShortcutTest,turnBlocksShortcut,crossesOpenQuadrant,and_assoc]

private theorem triangle_of_visible_legs (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    {a v b : Point} (hTurn : orient a v b ≠ 0)
    (hIn : Sees R a v) (hOut : Sees R v b) (hAcross : Sees R a b) : triangle a v b ⊆ R := by
  have hTriangle : IsCompact (triangle a v b) := (show ({a,v,b} : Set Point).Finite by simp).isCompact_convexHull ℝ
  obtain ⟨lo,hLo⟩ := ((hCompact.union hTriangle).image continuous_fst).bddBelow
  have outside : ∃ x, x ∉ R ∧ x ∉ triangle a v b := by
    refine ⟨(lo-1,0),fun h => ?_,fun h => ?_⟩
    · have hLe : lo ≤ lo-1 := hLo ⟨_,Or.inl h,rfl⟩
      linarith
    · have hLe : lo ≤ lo-1 := hLo ⟨_,Or.inr h,rfl⟩
      linarith
  rcases lt_or_gt_of_ne hTurn with h | h
  · have hFlip : triangle a v b = triangle b v a := by
      unfold triangle
      congr 1
      ext x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [hFlip]
    have hPos : 0 < orient b v a := by
      rw [orient_cycle b v a,orient_swap v a b]
      exact neg_pos.mpr h
    have hIn' : Sees R v a := by rwa [Sees,segment_symm]
    have hOut' : Sees R b v := by rwa [Sees,segment_symm]
    exact visible_triangle hPos hOutside (hFlip ▸ outside) hOut' hIn' hAcross
  · have hAcross' : Sees R b a := by rwa [Sees,segment_symm]
    exact visible_triangle h hOutside outside hIn hOut hAcross'

private theorem outside_direction_iff {l v r a b : Point}
    (hA : 0 ≤ orient l v a ∨ 0 ≤ orient v r a) (hB : 0 ≤ orient l v b ∨ 0 ≤ orient v r b) :
    crossesOpenQuadrant (orient l v a) (orient l v b) (orient v r a) (orient v r b) ↔
      ∃ z ∈ openSegment ℝ a b, orient l v z < 0 ∧ orient v r z < 0 := by
  rw [crossesOpenQuadrant_iff hA hB]
  constructor
  · rintro ⟨s,t,hs,ht,hSum,hL,hR⟩
    exact ⟨s • a+t • b,⟨s,t,hs,ht,hSum,rfl⟩,by rwa [orientation_combination _ _ _ _ hSum],
      by rwa [orientation_combination _ _ _ _ hSum]⟩
  · rintro ⟨_,⟨s,t,hs,ht,hSum,rfl⟩,hL,hR⟩
    rw [orientation_combination _ _ _ _ hSum] at hL hR
    exact ⟨s,t,hs,ht,hSum,hL,hR⟩

private theorem orient_scales_on_ray {l v r a z : Point} (hz : z ∈ openSegment ℝ v a) :
    ∃ k > 0, orient l v z = k*orient l v a ∧ orient v r z = k*orient v r a := by
  obtain ⟨s,k,_,hk,hSum,rfl⟩ := hz
  refine ⟨k,hk,?_,?_⟩
  · rw [orientation_combination _ _ _ _ hSum,show orient l v v = 0 by unfold orient; ring,mul_zero,zero_add]
  · rw [orientation_combination _ _ _ _ hSum,show orient v r v = 0 by simp [orient],mul_zero,zero_add]

private theorem noncollinear_inward_samples {a v b u w : Point} (hTurn : orient a v b ≠ 0)
    (hu : u ∈ openSegment ℝ a v) (hw : w ∈ openSegment ℝ v b) : orient u v w ≠ 0 := by
  obtain ⟨s,t,hs,_,hSum,rfl⟩ := hu
  obtain ⟨p,q,_,hq,hSum',rfl⟩ := hw
  have h : orient (s • a+t • v) v (p • v+q • b) = (s*q)*orient a v b := by
    unfold orient
    change (v.1-(s*a.1+t*v.1))*(p*v.2+q*b.2-(s*a.2+t*v.2)) -
      (v.2-(s*a.2+t*v.2))*(p*v.1+q*b.1-(s*a.1+t*v.1)) = _
    rw [show t = 1-s by linarith,show p = 1-q by linarith]
    ring
  rw [h]
  exact mul_ne_zero (mul_pos hs hq).ne' hTurn

theorem turnBlocksShortcut_iff (model : LoopRegion P R) (hGP : Projection.GeneralPosition P)
    {a v b : Fin n} (hTurn : orient (P.pt a) (P.pt v) (P.pt b) ≠ 0)
    (hIn : Sees R (P.pt a) (P.pt v)) (hOut : Sees R (P.pt v) (P.pt b)) :
    turnBlocksShortcut P model.boundary.next a v b ↔
      ∀ u ∈ openSegment ℝ (P.pt a) (P.pt v), ∀ w ∈ openSegment ℝ (P.pt v) (P.pt b), ¬ Sees R u w := by
  let B := model.boundary
  let l := P.pt (B.next.symm v)
  let center := P.pt v
  let r := P.pt (B.next v)
  let inside (x : Point) := if 0 < orient l center r then
    0 ≤ orient l center x ∧ 0 ≤ orient center r x
    else 0 ≤ orient l center x ∨ 0 ≤ orient center r x
  let test (u w : Point) := crossesOpenQuadrant (orient l center u) (orient l center w)
    (orient center r u) (orient center r w)
  obtain ⟨radius,hRadius,hBall⟩ := model.sides.vertex_filled_ball model.left hGP (B.incoming v) (B.outgoing v)
    (B.distinctNeighbors v) (B.incident v)
  have hInside (x : Point) (h : Sees R center x) : inside x :=
    oriented_filled_angle_in_direction model.sides model.left B hGP h
  have hLocal {u w : Point} (hu : u ∈ openSegment ℝ (P.pt a) center)
      (hw : w ∈ openSegment ℝ center (P.pt b)) :
      (Sees R u center ∧ Sees R center w) ∧ (test u w ↔ test (P.pt a) (P.pt b)) := by
    have hU := openSegment_subset_segment ℝ _ _ hu
    have hW := openSegment_subset_segment ℝ _ _ hw
    have hSeeU : Sees R u center := fun _ hz =>
      hIn ((convex_segment _ _).segment_subset hU (right_mem_segment ℝ _ _) hz)
    have hSeeW : Sees R center w := fun _ hz =>
      hOut ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hW hz)
    obtain ⟨s,hs,hL,hR⟩ := orient_scales_on_ray (l := l) (r := r)
      (show u ∈ openSegment ℝ center (P.pt a) by rwa [openSegment_symm])
    obtain ⟨t,ht,hL',hR'⟩ := orient_scales_on_ray (l := l) (r := r) hw
    refine ⟨⟨hSeeU,hSeeW⟩,?_⟩
    dsimp only [test]
    rw [hL,hR,hL',hR']
    exact crossesOpenQuadrant_scale _ _ _ _ hs ht
  change (¬ 0 < orient l center r ∧ test (P.pt a) (P.pt b)) ↔ _
  constructor
  · rintro ⟨hReflex,hTest⟩ u hu w hw hSee
    obtain ⟨⟨hSeeU,hSeeW⟩,hScale⟩ := hLocal hu hw
    have hDirU := hInside u (by rwa [Sees,segment_symm])
    have hDirW := hInside w hSeeW
    simp only [inside,ite_eq_right hReflex] at hDirU hDirW
    obtain ⟨z,hz,hzL,hzR⟩ := (outside_direction_iff hDirU hDirW).mp (hScale.mpr hTest)
    have hTriangle := triangle_of_visible_legs model.compact model.exterior
      (noncollinear_inward_samples hTurn hu hw) hSeeU hSeeW hSee
    have hzTriangle : z ∈ triangle u center w :=
      segment_subset_convexHull (show u ∈ ({u,center,w} : Set Point) by simp) (by simp)
        (openSegment_subset_segment ℝ _ _ hz)
    have hVis : Sees R center z := fun y hy => hTriangle
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hzTriangle hy)
    have hzIn := hInside z hVis
    simp only [inside,ite_eq_right hReflex] at hzIn
    exact hzIn.elim hzL.not_ge hzR.not_ge
  · intro hNone
    obtain ⟨u,hu,w,hw,hNearU,hNearW⟩ := PolygonWinding.open_edge_samples_near_corner (P.pt a) center (P.pt b) hRadius
    obtain ⟨⟨hSeeU,hSeeW⟩,hScale⟩ := hLocal hu hw
    have hDirU := hInside u (by rwa [Sees,segment_symm])
    have hDirW := hInside w hSeeW
    have short_of_angle (hAngle : ∀ z ∈ segment ℝ u w, inside z) : False := by
      apply hNone u hu w hw
      intro z hz
      exact (hBall z ((point_ball_convex center radius).segment_subset hNearU hNearW hz)).mpr (hAngle z hz)
    have hReflex : ¬ 0 < orient l center r := by
      intro hConvex
      apply short_of_angle
      simp only [inside,ite_eq_left hConvex] at hDirU hDirW
      rintro z ⟨s,t,hs,ht,hSum,rfl⟩
      simp only [inside,ite_eq_left hConvex,orientation_combination _ _ _ _ hSum]
      exact ⟨add_nonneg (mul_nonneg hs hDirU.1) (mul_nonneg ht hDirW.1),
        add_nonneg (mul_nonneg hs hDirU.2) (mul_nonneg ht hDirW.2)⟩
    refine ⟨hReflex,hScale.mp ?_⟩
    by_contra hNo
    apply short_of_angle
    simp only [inside,ite_eq_right hReflex] at hDirU hDirW
    intro z hz
    by_cases hU : z = u
    · simpa only [hU,inside,ite_eq_right hReflex] using hDirU
    by_cases hW : z = w
    · simpa only [hW,inside,ite_eq_right hReflex] using hDirW
    simp only [inside,ite_eq_right hReflex]
    by_contra! hzOutside
    have hzOpen := mem_openSegment_of_ne_left_right (Ne.symm hU) (Ne.symm hW) hz
    exact hNo ((outside_direction_iff hDirU hDirW).mpr ⟨z,hzOpen,hzOutside.1,hzOutside.2⟩)


end
end ConvexLean.PolygonVisibility.ParentJournal


