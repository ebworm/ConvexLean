import ConvexLean.PolygonGeodesicFork

/-! A nonstraight turn on a shortest vertex path prevents a corner shortcut. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem vertexWalk_pointWalk {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    PointWalk R (P.pt a) (P.pt b) (path.map P.pt) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

private theorem pointWalkLength_map (P : Input n) (a : Fin n) (path : List (Fin n)) :
    pointWalkDistance (P.pt a) (path.map P.pt) = walkDistance P a path := by
  induction path generalizing a with
  | nil => rfl
  | cons v tail ih => simp [pointWalkDistance,walkDistance,ih]

private theorem pointWalkLength_append {a b : Point} {pre : List Point}
    (h : PointWalk R a b pre) (post : List Point) :
    pointWalkDistance a (pre++post) = pointWalkDistance a pre+pointWalkDistance b post := by
  induction h with
  | nil => simp [pointWalkDistance]
  | cons _ _ ih => simp [pointWalkDistance,ih,add_assoc]

private theorem corner_split {s t a v b : Fin n} {path : List (Fin n)}
    (h : VertexWalk P R s t path) (hi : [a,v,b] <:+: s :: path) :
    ∃ pre post, path = pre++v::b::post ∧ VertexWalk P R s a pre ∧ Sees R (P.pt a) (P.pt v) ∧
      Sees R (P.pt v) (P.pt b) ∧ VertexWalk P R b t post := by
  induction h with
  | nil => have he := hi.length_le; simp at he
  | @cons s w t tail edge remaining ih =>
    rcases List.infix_cons_iff.mp hi with head | rest
    · obtain ⟨ha,hFollowing⟩ := List.cons_prefix_cons.mp head
      obtain ⟨hv,hNext⟩ := List.cons_prefix_cons.mp hFollowing
      subst a
      subst v
      cases remaining with
      | nil => simp at hNext
      | @cons _ c t post next final =>
        have hb := (List.cons_prefix_cons.mp hNext).1
        subst b
        exact ⟨[],post,rfl,.nil _,edge,next,final⟩
    · obtain ⟨pre,post,he,hPre,hAV,hVB,hPost⟩ := ih rest
      exact ⟨w::pre,post,congrArg (List.cons w) he,.cons edge hPre,hAV,hVB,hPost⟩

private theorem distance_affine_split {a b z : Point} (hz : z ∈ segment ℝ a b) :
    euclideanDistance a b = euclideanDistance a z + euclideanDistance z b := by
  obtain ⟨r,s,hr,hs,hSum,rfl⟩ := hz
  have hA : euclideanDistance a (r • a+s • b) = s*euclideanDistance a b := by
    unfold euclideanDistance
    change Real.sqrt ((r*a.1+s*b.1-a.1)^2+(r*a.2+s*b.2-a.2)^2) = _
    have h : (r*a.1+s*b.1-a.1)^2+(r*a.2+s*b.2-a.2)^2 =
        s^2*((b.1-a.1)^2+(b.2-a.2)^2) := by rw [show r = 1-s from by linarith]; ring
    rw [h,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs]
  have hB : euclideanDistance (r • a+s • b) b = r*euclideanDistance a b := by
    rw [euclideanDistance_comm (r • a+s • b) b,← euclideanDistance_comm b a]
    unfold euclideanDistance
    change Real.sqrt ((r*a.1+s*b.1-b.1)^2+(r*a.2+s*b.2-b.2)^2) = _
    have h : (r*a.1+s*b.1-b.1)^2+(r*a.2+s*b.2-b.2)^2 =
        r^2*((a.1-b.1)^2+(a.2-b.2)^2) := by rw [show s = 1-r from by linarith]; ring
    rw [h,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr]
  rw [hA,hB,← add_mul,add_comm s r,hSum,one_mul]

private theorem turn_on_open_rays {a v b u w : Point} (hTurn : orient a v b ≠ 0)
    (hu : u ∈ openSegment ℝ a v) (hw : w ∈ openSegment ℝ v b) : orient u w v ≠ 0 := by
  obtain ⟨r,s,hr,_,hSum,rfl⟩ := hu
  obtain ⟨q,t,_,ht,hSum',rfl⟩ := hw
  have h : orient (r • a+s • v) (q • v+t • b) v = -(r*t)*orient a v b := by
    unfold orient
    change (q*v.1+t*b.1-(r*a.1+s*v.1))*(v.2-(r*a.2+s*v.2)) -
      (q*v.2+t*b.2-(r*a.2+s*v.2))*(v.1-(r*a.1+s*v.1)) = _
    rw [show s=1-r from by linarith,show q=1-t from by linarith]
    ring
  rw [h]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hr.ne' ht.ne')) hTurn

theorem shorter_pointWalk_of_metric_shortcut {s t a v b : Fin n} {path : List (Fin n)}
    (hWalk : VertexWalk P R s t path)
    (hTrip : [a,v,b] <:+: s :: path)
    {u w : Point} (hu : u ∈ openSegment ℝ (P.pt a) (P.pt v)) (hw : w ∈ openSegment ℝ (P.pt v) (P.pt b))
    (hUW : Sees R u w) (hStrict : euclideanDistance u w < euclideanDistance u (P.pt v)+euclideanDistance (P.pt v) w) :
    ∃ points, PointWalk R (P.pt s) (P.pt t) points ∧ pointWalkDistance (P.pt s) points < walkDistance P s path := by
  obtain ⟨pre,post,hPath,hPre,hAV,hVB,hPost⟩ := corner_split hWalk hTrip
  have hu' := openSegment_subset_segment ℝ _ _ hu
  have hw' := openSegment_subset_segment ℝ _ _ hw
  have hAU : Sees R (P.pt a) u := ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hu').trans hAV
  have hWB : Sees R w (P.pt b) := ((convex_segment _ _).segment_subset hw' (right_mem_segment ℝ _ _)).trans hVB
  have hPrePoint := vertexWalk_pointWalk hPre
  have hNew : PointWalk R (P.pt s) (P.pt t) (pre.map P.pt++u::w::P.pt b::post.map P.pt) :=
    hPrePoint.append (.cons hAU (.cons hUW (.cons hWB (vertexWalk_pointWalk hPost))))
  refine ⟨_,hNew,?_⟩
  rw [pointWalkLength_append hPrePoint,hPath,walkDistance_append hPre]
  simp only [walkDistance,pointWalkDistance,pointWalkLength_map]
  linarith only [hStrict,distance_affine_split hu',distance_affine_split hw']

theorem shorter_pointWalk_of_corner_shortcut {s t a v b : Fin n} {path : List (Fin n)}
    (hWalk : VertexWalk P R s t path)
    (hTrip : [a,v,b] <:+: s :: path) (hTurn : orient (P.pt a) (P.pt v) (P.pt b) ≠ 0)
    {u w : Point} (hu : u ∈ openSegment ℝ (P.pt a) (P.pt v)) (hw : w ∈ openSegment ℝ (P.pt v) (P.pt b))
    (hUW : Sees R u w) :
    ∃ points, PointWalk R (P.pt s) (P.pt t) points ∧ pointWalkDistance (P.pt s) points < walkDistance P s path :=
  shorter_pointWalk_of_metric_shortcut hWalk hTrip hu hw hUW
    (strict_triangle_of_noncollinear (turn_on_open_rays hTurn hu hw))

theorem vertex_minimum_corner_cannot_shortcut (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) {s t a v b : Fin n} {path : List (Fin n)}
    (hWalk : VertexWalk P R s t path) (hMin : MinimizesWalk P R s t path)
    (hTrip : [a,v,b] <:+: s :: path) (hTurn : orient (P.pt a) (P.pt v) (P.pt b) ≠ 0)
    {u w : Point} (hu : u ∈ openSegment ℝ (P.pt a) (P.pt v)) (hw : w ∈ openSegment ℝ (P.pt v) (P.pt b)) :
    ¬ Sees R u w := by
  intro hUW
  obtain ⟨_,hNew,hShort⟩ := shorter_pointWalk_of_corner_shortcut hWalk hTrip hTurn hu hw hUW
  have hStart : P.pt s ∈ R := by
    simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices s)
  obtain ⟨f,hF⟩ := travel_of_pointWalk hNew hStart
  obtain ⟨L,g,hG,hOptimal⟩ := travel_exists_minimum hCompact hF
  obtain ⟨best,hBest,hLength⟩ := vertexWalk_of_minimum_travel S hLeft hG hOptimal
  have hLE := hMin best hBest
  rw [hLength] at hLE
  exact (not_lt_of_ge (hLE.trans (hOptimal _ _ hF))) hShort

end ConvexLean.PolygonVisibility.ParentJournal
