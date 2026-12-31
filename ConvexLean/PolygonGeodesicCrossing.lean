import ConvexLean.VisibilityDeltaGeodesic
import ConvexLean.PolygonVisibilityTest
import ConvexLean.PolygonCorner

/-! Polygonal paths in the region that share a source cannot cross properly when both are shortest. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)
open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

abbrev PointWalk (R : Set Point) := Walk (Sees R)

def pointWalkDistance (a : Point) : List Point → ℝ
  | [] => 0
  | b :: tail => euclideanDistance a b + pointWalkDistance b tail

private theorem pointWalkDistance_append {a b : Point} {pre : List Point}
    (w : PointWalk R a b pre) (post : List Point) :
    pointWalkDistance a (pre ++ post) = pointWalkDistance a pre + pointWalkDistance b post := by
  induction w with
  | nil => simp [pointWalkDistance]
  | cons _ _ ih => simp [pointWalkDistance, ih, add_assoc]

private theorem distance_of_combination (a b : Point) {r s : ℝ} (hSum : r+s = 1) (hs : 0 ≤ s) :
    euclideanDistance a (r • a + s • b) = s * euclideanDistance a b := by
  unfold euclideanDistance
  change Real.sqrt ((r*a.1+s*b.1-a.1)^2+(r*a.2+s*b.2-a.2)^2) = _
  have he : (r*a.1+s*b.1-a.1)^2+(r*a.2+s*b.2-a.2)^2 =
      s^2*((b.1-a.1)^2+(b.2-a.2)^2) := by
    rw [show r = 1-s from by linarith]
    ring
  rw [he, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

private theorem distance_split {a b x : Point} (hx : x ∈ segment ℝ a b) :
    euclideanDistance a b = euclideanDistance a x + euclideanDistance x b := by
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := hx
  rw [distance_of_combination a b hSum hs, euclideanDistance_comm (r • a + s • b) b,
    add_comm (r • a) (s • b), distance_of_combination b a (by linarith) hr,
    euclideanDistance_comm b a, ← add_mul, add_comm s r, hSum, one_mul]

private theorem near_openSegment (x a : Point) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ Metric.ball x ε, u ∈ openSegment ℝ x a := by
  have hCl : x ∈ closure (openSegment ℝ x a) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ x a)
  exact mem_closure_iff_nhds.mp hCl _ (Metric.ball_mem_nhds x hε)

/-- A polygon is locally convex at every point other than its vertices. -/
theorem polygon_locally_convex_away_from_vertices (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    {x : Point} (hx : x ∈ R) (hVertex : ∀ v, x ≠ P.pt v) :
    ∃ ε > 0, Convex ℝ (Metric.ball x ε ∩ R) := by
  by_cases hFront : x ∈ frontier R
  · obtain ⟨e,he,hXe⟩ := S.cover x hFront
    let a := P.pt e.1
    let b := P.pt e.2
    have hNe : a ≠ b := fun h => S.distinctEndpoints e he (P.distinct h)
    have hOpen : x ∈ openSegment ℝ a b :=
      mem_openSegment_of_ne_left_right (hVertex e.1).symm (hVertex e.2).symm hXe
    obtain ⟨ε,hε,hSides⟩ := hLeft e he x hOpen
    let probe : Point := (a.1-(b.2-a.2), a.2+(b.1-a.1))
    have hProbe : 0 < orient a b probe := by
      have hSq : orient a b probe = (b.1-a.1)^2 + (b.2-a.2)^2 := by
        dsimp [orient,probe]
        ring
      rw [hSq]
      by_contra! h
      have hF : a.1 = b.1 := by
        by_contra hn
        linarith only [h,sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)),sq_nonneg (b.2-a.2)]
      have hS : a.2 = b.2 := by
        by_contra hn
        linarith only [h,sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)),sq_nonneg (b.1-a.1)]
      exact hNe (Prod.ext hF hS)
    have hFilled (z : Point) (hZ : z ∈ Metric.ball x ε) (hSign : 0 ≤ orient a b z) : z ∈ R := by
      rcases hSign.eq_or_lt with hZero | hPos
      · by_contra hMissing
        let U := Metric.ball x ε ∩ Rᶜ
        have hU : U ∈ 𝓝 z :=
          (Metric.isOpen_ball.inter S.closed.isOpen_compl).mem_nhds ⟨hZ,hMissing⟩
        have hzClose : z ∈ closure (openSegment ℝ z probe) :=
          segment_subset_closure_openSegment (left_mem_segment ℝ z probe)
        obtain ⟨w,hw,⟨r,s,_,hs,hSum,rfl⟩⟩ := mem_closure_iff_nhds.mp hzClose U hU
        have hW : 0 < orient a b (r • z + s • probe) := by
          rw [orientation_combination _ _ _ _ hSum, ← hZero, mul_zero, zero_add]
          exact mul_pos hs hProbe
        exact hw.2 ((hSides _ hw.1).1 hW)
      · exact (hSides z hZ).1 hPos
    have hSet : Metric.ball x ε ∩ R = Metric.ball x ε ∩ {y | 0 ≤ orient a b y} := by
      ext y
      constructor
      · rintro ⟨hy,hR⟩
        exact ⟨hy, le_of_not_gt fun h => (hSides y hy).2 h hR⟩
      · rintro ⟨hy,hSign⟩
        exact ⟨hy,hFilled y hy hSign⟩
    refine ⟨ε,hε,?_⟩
    rw [hSet]
    apply (point_ball_convex x ε).inter
    intro u hu v hv r s hr hs hSum
    change 0 ≤ orient a b (r • u + s • v)
    rw [orientation_combination _ _ _ _ hSum]
    exact add_nonneg (mul_nonneg hr hu) (mul_nonneg hs hv)
  · have hInt := (mem_interior_iff_notMem_frontier hx).mpr hFront
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInt)
    refine ⟨ε,hε,?_⟩
    rw [Set.inter_eq_left.mpr hBall]
    exact point_ball_convex x ε

private theorem orient_ne_of_between {a b d x : Point} (hx : x ∈ openSegment ℝ a b)
    (hd : orient a b d ≠ 0) : orient x a d ≠ 0 := by
  obtain ⟨r,s,_,hs,hSum,rfl⟩ := hx
  have he : orient (r • a + s • b) a d = -s * orient a b d := by
    unfold orient
    change (a.1-(r*a.1+s*b.1))*(d.2-(r*a.2+s*b.2)) -
      (a.2-(r*a.2+s*b.2))*(d.1-(r*a.1+s*b.1)) = _
    rw [show r = 1-s from by linarith]
    ring
  rw [he]
  exact mul_ne_zero (neg_ne_zero.mpr hs.ne') hd

private theorem orient_ne_of_rays {x a d u v : Point} (hu : u ∈ openSegment ℝ x a)
    (hv : v ∈ openSegment ℝ x d) (h : orient x a d ≠ 0) : orient u v x ≠ 0 := by
  obtain ⟨r,s,_,hs,hSum,rfl⟩ := hu
  obtain ⟨q,t,_,ht,hSum',rfl⟩ := hv
  rw [orient_cycle (r • x + s • a), orient_cycle (q • x + t • d)]
  have he : orient x (r • x + s • a) (q • x + t • d) = s*t*orient x a d := by
    unfold orient
    change (r*x.1+s*a.1-x.1)*(q*x.2+t*d.2-x.2) -
      (r*x.2+s*a.2-x.2)*(q*x.1+t*d.1-x.1) = _
    rw [show r = 1-s from by linarith, show q = 1-t from by linarith]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero hs.ne' ht.ne') h

private theorem sees_subsegment {a b u v : Point} (h : Sees R a b)
    (hu : u ∈ segment ℝ a b) (hv : v ∈ segment ℝ a b) : Sees R u v :=
  ((convex_segment a b).segment_subset hu hv).trans h

private theorem splice_shorter {r a d t x : Point} {pre post : List Point}
    (hPre : PointWalk R r a pre) (hPost : PointWalk R d t post)
    (ha : Sees R a x) (hd : Sees R x d) (hx : x ∈ interior R) (hTurn : orient x a d ≠ 0) :
    ∃ ys, PointWalk R r t ys ∧ pointWalkDistance r ys < pointWalkDistance r pre +
      euclideanDistance a x + euclideanDistance x d + pointWalkDistance d post := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨u,huBall,hu⟩ := near_openSegment x a hε
  obtain ⟨v,hvBall,hv⟩ := near_openSegment x d hε
  have huSeg : u ∈ segment ℝ a x := by
    rw [segment_symm]
    exact openSegment_subset_segment ℝ _ _ hu
  have hvSeg := openSegment_subset_segment ℝ x d hv
  have hAU := sees_subsegment ha (left_mem_segment ℝ a x) huSeg
  have hVD := sees_subsegment hd hvSeg (right_mem_segment ℝ x d)
  have hUV : Sees R u v := ((point_ball_convex x ε).segment_subset huBall hvBall).trans hBall
  refine ⟨pre ++ u :: v :: d :: post, hPre.append (.cons hAU (.cons hUV (.cons hVD hPost))), ?_⟩
  rw [pointWalkDistance_append hPre]
  simp only [pointWalkDistance]
  have hStrict := strict_triangle_of_noncollinear (orient_ne_of_rays hu hv hTurn)
  linarith only [hStrict, distance_split huSeg, distance_split hvSeg]

/-- A nonstraight turn at an interior point can be shortened inside the region. -/
theorem interior_corner_shorter {a x b : Point}
    (hAX : Sees R a x) (hXB : Sees R x b) (hInside : x ∈ interior R)
    (hTurn : orient x a b ≠ 0) :
    ∃ ys, PointWalk R a b ys ∧ pointWalkDistance a ys < euclideanDistance a x + euclideanDistance x b := by
  obtain ⟨ys,hWalk,hLength⟩ := splice_shorter (.nil a) (.nil b) hAX hXB hInside hTurn
  exact ⟨ys,hWalk,by simpa [pointWalkDistance] using hLength⟩

private theorem walk_decompose_edge {α : Type*} {E : α → α → Prop} {s t a b : α}
    {path : List α} (w : Walk E s t path) (hEdge : [a,b] <:+: s :: path) :
    ∃ pre post, path = pre ++ b :: post ∧ Walk E s a pre ∧ E a b ∧ Walk E b t post := by
  induction w with
  | nil =>
    have hLen := hEdge.length_le
    simp at hLen
  | @cons u v w tail hFirst hTail ih =>
    rcases List.infix_cons_iff.mp hEdge with hHead | hRest
    · obtain ⟨ha,hFollowing⟩ := List.cons_prefix_cons.mp hHead
      obtain ⟨hb,_⟩ := List.cons_prefix_cons.mp hFollowing
      subst a
      subst b
      exact ⟨[],tail,rfl,.nil _,hFirst,hTail⟩
    · obtain ⟨pre,post,hEq,hPre,hAB,hPost⟩ := ih hRest
      exact ⟨v :: pre,post,congrArg (List.cons v) hEq,.cons hFirst hPre,hAB,hPost⟩

/-- The chosen witnesses minimize length among polygonal paths allowed to bend at any point. -/
def RootPaths.PointOptimal {root : Fin n} (F : RootPaths P R root) : Prop :=
  ∀ t ys, PointWalk R (P.pt root) (P.pt t) ys → walkDistance P root (F.paths t) ≤ pointWalkDistance (P.pt root) ys

private theorem vertexWalk_to_points {a b : Fin n} {path : List (Fin n)} (w : VertexWalk P R a b path) :
    PointWalk R (P.pt a) (P.pt b) (path.map P.pt) := by
  induction w with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons edge ih

private theorem vertexWalkDistance_as_points (P : Input n) (a : Fin n) (path : List (Fin n)) :
    walkDistance P a path = pointWalkDistance (P.pt a) (path.map P.pt) := by
  induction path generalizing a with
  | nil => rfl
  | cons v tail ih => simp [walkDistance,pointWalkDistance,ih]

theorem point_optimal_paths_no_cross (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {root : Fin n} (F : RootPaths P R root) (optimal : F.PointOptimal)
    {a b c d s t : Fin n} (ab : [a,b] <:+: root :: F.paths s) (cd : [c,d] <:+: root :: F.paths t) :
    ¬ VisibilityTest.Crosses (P.pt a) (P.pt b) (P.pt c) (P.pt d) := by
  intro hCross
  have hA := vertexWalk_to_points (F.feasible s)
  have hB := vertexWalk_to_points (F.feasible t)
  obtain ⟨preA,postA,eqA,hPreA,hAB,hPostA⟩ := walk_decompose_edge hA (ab.map P.pt)
  obtain ⟨preC,postC,eqC,hPreC,hCD,hPostC⟩ := walk_decompose_edge hB (cd.map P.pt)
  obtain ⟨x,hx,hXAB,hXCD⟩ := VisibilityTest.visible_proper_crossing_interior S hGP hAB hCD hCross
  have hxAB := openSegment_subset_segment ℝ _ _ hXAB
  have hxCD := openSegment_subset_segment ℝ _ _ hXCD
  have hAD : orient (P.pt a) (P.pt b) (P.pt d) ≠ 0 := fun he => by simpa [he] using hCross.1
  have hCB : orient (P.pt c) (P.pt d) (P.pt b) ≠ 0 := fun he => by simpa [he] using hCross.2
  obtain ⟨newA,wA,shortA⟩ := splice_shorter hPreC hPostA
    (sees_subsegment hCD (left_mem_segment ℝ _ _) hxCD)
    (sees_subsegment hAB hxAB (right_mem_segment ℝ _ _)) hx (orient_ne_of_between hXCD hCB)
  obtain ⟨newB,wB,shortB⟩ := splice_shorter hPreA hPostC
    (sees_subsegment hAB (left_mem_segment ℝ _ _) hxAB)
    (sees_subsegment hCD hxCD (right_mem_segment ℝ _ _)) hx (orient_ne_of_between hXAB hAD)
  have minA := optimal s newA wA
  have minB := optimal t newB wB
  rw [vertexWalkDistance_as_points, eqA, pointWalkDistance_append hPreA, pointWalkDistance] at minA
  rw [vertexWalkDistance_as_points, eqC, pointWalkDistance_append hPreC, pointWalkDistance] at minB
  linarith only [minA, minB, shortA, shortB, distance_split hxAB, distance_split hxCD]

theorem RootPaths.geometrically_noncrossing (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {root : Fin n} (F : RootPaths P R root) (optimal : F.PointOptimal)
    {a b c d : Fin n} (ab : F.TreeEdge a b) (cd : F.TreeEdge c d) :
    ¬ VisibilityTest.Crosses (P.pt a) (P.pt b) (P.pt c) (P.pt d) := by
  intro hCross
  have swapLeft {a b c d : Point} (h : VisibilityTest.Crosses a b c d) :
      VisibilityTest.Crosses b a c d := by
    constructor
    · simpa only [orient_swap b a, neg_mul_neg] using h.1
    · rw [mul_comm]
      exact h.2
  have swapRight {a b c d : Point} (h : VisibilityTest.Crosses a b c d) :
      VisibilityTest.Crosses a b d c := by
    constructor
    · rw [mul_comm]
      exact h.1
    · simpa only [orient_swap d c, neg_mul_neg] using h.2
  obtain ⟨s, ab | ab⟩ := ab <;> obtain ⟨t, cd | cd⟩ := cd
  · exact point_optimal_paths_no_cross S hGP F optimal ab cd hCross
  · exact point_optimal_paths_no_cross S hGP F optimal ab cd (swapRight hCross)
  · exact point_optimal_paths_no_cross S hGP F optimal ab cd (swapLeft hCross)
  · exact point_optimal_paths_no_cross S hGP F optimal ab cd (swapLeft (swapRight hCross))

end
end ConvexLean.PolygonVisibility.ParentJournal
