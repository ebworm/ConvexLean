import ConvexLean.PolygonTriangleWindingExact
import ConvexLean.AreaFanTriangle

/-! At generic points the sum of the face windings counts the faces whose
interiors contain the point. It certifies exact coverage and separation. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open PolygonWinding
open Projection (triangle)
open scoped Topology Classical

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def offInputSegments (P : Input n) (z : Point) : Prop :=
  ∀ a b : Fin n, z ∉ segment ℝ (P.pt a) (P.pt b)

theorem offInputSegments_near (P : Input n) (hX : Function.Injective fun i => (P.pt i).1)
    {z : Point} {U : Set Point} (hU : U ∈ 𝓝 z) : ∃ w ∈ U, offInputSegments P w := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨v,hv,hGeneric⟩ := generic_abscissa_near (P := P) z (Metric.ball_mem_nhds z hr)
  let bad := (Finset.univ : Finset (Fin n × Fin n)).image fun e => height (P.pt e.1) (P.pt e.2) v.1
  obtain ⟨t,ht,hAvoid⟩ := (Set.Ioo_infinite (show z.2-r < z.2+r by linarith)).exists_notMem_finset bad
  let w : Point := (v.1,t)
  have hxNear : dist v.1 z.1 < r := by
    have h := hv
    change dist v z < r at h
    rw [Prod.dist_eq,max_lt_iff] at h
    exact h.1
  have hWNear : w ∈ Metric.ball z r := by
    change dist w z < r
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨hxNear,?_⟩
    change dist t z.2 < r
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨w,hBall hWNear,fun a b hSeg => ?_⟩
  by_cases h : a = b
  · subst b
    rw [segment_same,Set.mem_singleton_iff] at hSeg
    have hEq := congrArg (fun q : Point => q.1) hSeg
    exact hGeneric a hEq
  · have hDx : (P.pt b).1 ≠ (P.pt a).1 := fun eq => h (hX eq.symm)
    have hOn := segment_collinear hSeg
    rw [orient_eq_height hDx,mul_eq_zero] at hOn
    have hHeight := sub_eq_zero.mp (hOn.resolve_left (sub_ne_zero.mpr hDx))
    exact hAvoid (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,hHeight.symm⟩)

private theorem positive_orientation_witness {a b x : Point} (hDx : b.1 ≠ a.1)
    (hx : orient a b x = 0) : ∃ y, 0 < orient a b y := by
  let y : Point := (x.1,x.2+(b.1-a.1))
  refine ⟨y,?_⟩
  rw [orient_vertical_move hx (show y.1 = x.1 from rfl)]
  have h : y.2-x.2 = b.1-a.1 := by dsimp [y]; ring
  rw [h]
  exact mul_self_pos.mpr (sub_ne_zero.mpr hDx)

theorem polygon_regular_closed (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hX : Function.Injective fun i => (P.pt i).1) : closure (interior R) = R := by
  apply Set.Subset.antisymm (closure_minimal interior_subset S.closed)
  intro x hx
  by_cases hIn : x ∈ interior R
  · exact subset_closure hIn
  obtain ⟨e,he,hEdge⟩ := S.cover x ((mem_frontier_iff_notMem_interior hx).mpr hIn)
  apply closure_minimal _ isClosed_closure (segment_subset_closure_openSegment hEdge)
  intro y hy
  obtain ⟨r,hr,hGerm⟩ := hLeft e he y hy
  have hDx : (P.pt e.2).1 ≠ (P.pt e.1).1 := fun h => S.distinctEndpoints e he (hX h.symm)
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hy)
  obtain ⟨z,hPos⟩ := positive_orientation_witness hDx hLine
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨w,hw,h⟩ := left_halfball_reaches hLine hPos (Filter.inter_mem hU (Metric.ball_mem_nhds y hr))
  refine ⟨w,hw.1,?_⟩
  let N := Metric.ball y r ∩ {u : Point | 0 < orient (P.pt e.1) (P.pt e.2) u}
  have hCont : Continuous (orient (P.pt e.1) (P.pt e.2)) := by unfold orient; fun_prop
  have hO : IsOpen N := Metric.isOpen_ball.inter (isOpen_lt continuous_const hCont)
  exact interior_maximal (show N ⊆ R from fun u hu => (hGerm u hu.1).1 hu.2) hO ⟨hw.2,h⟩

private theorem clockwise_face_winding (hX : Function.Injective fun i => (P.pt i).1)
    {z : Point} (hz : offInputSegments P z) {f : BoundaryTriangle n} (hF : f.clockwise P) :
    triangleWeight (fun a b => edgeWeight (P.pt a) (P.pt b) z) f =
      if z ∈ interior (f.region P) then 1 else 0 :=
  clockwise_triangle_weight hX hF (fun h => h.elim
    (fun h' => h'.elim (hz (f.get 0) (f.get 1)) (hz (f.get 1) (f.get 2)))
    (hz (f.get 2) (f.get 0)))

private theorem windings_count_interiors (hX : Function.Injective fun i => (P.pt i).1)
    {z : Point} (hz : offInputSegments P z) (faces : List (BoundaryTriangle n))
    (hFaces : ∀ f ∈ faces, f.clockwise P) :
    trianglesWeight (fun a b => edgeWeight (P.pt a) (P.pt b) z) faces =
      (((faces.filter fun f => decide (z ∈ interior (f.region P))).length : ℕ) : ℤ) := by
  induction faces with
  | nil => rfl
  | cons f fs ih =>
    have hRest := ih (fun u hu => hFaces u (List.mem_cons_of_mem _ hu))
    by_cases hIn : z ∈ interior (f.region P)
    · simp only [trianglesWeight,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true hIn,
        ite_true,List.length_cons,Int.natCast_add,Int.ofNat_one]
      rw [clockwise_face_winding hX hz (hFaces f List.mem_cons_self),ite_eq_left hIn]
      change 1 + trianglesWeight (fun a b => edgeWeight (P.pt a) (P.pt b) z) fs = _
      rw [hRest]
      omega
    · simp only [trianglesWeight,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_false_iff_not.mpr hIn]
      rw [clockwise_face_winding hX hz (hFaces f List.mem_cons_self),ite_eq_right hIn,zero_add]
      exact hRest

private theorem triangle_closed_interior (f : BoundaryTriangle n) (hF : f.clockwise P) :
    closure (interior (f.region P)) = f.region P := by
  let a := P.pt (f.get 0)
  let b := P.pt (f.get 1)
  let c := P.pt (f.get 2)
  have hPos : 0 < orient b a c := by rw [orient_swap]; exact neg_pos.mpr hF
  let T : AreaPointLocation.Triangle := ⟨b,a,c,hPos⟩
  have hRegion : T.closed = f.region P := ParentJournal.FunnelTraversal.triangle_swap_first _ _ _
  have hConvex : Convex ℝ (f.region P) := convex_convexHull ℝ _
  have hInt : (interior (f.region P)).Nonempty := hRegion ▸ T.interior_nonempty
  exact (hConvex.closure_interior_eq_closure_of_nonempty_interior hInt).trans (closed_triangle _ _ _).closure_eq

private theorem triangleUnion_closed (P : Input n) (faces : List (BoundaryTriangle n)) :
    IsClosed (triangleUnion P faces) := by
  induction faces with
  | nil => simp [triangleUnion]
  | cons f fs ih =>
    have he : triangleUnion P (f :: fs) = f.region P ∪ triangleUnion P fs := by
      ext z
      constructor
      · rintro ⟨q,hq,hz⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl hz
        · exact Or.inr ⟨q,hq,hz⟩
      · rintro (hz | ⟨q,hq,hz⟩)
        · exact ⟨f,List.mem_cons_self,hz⟩
        · exact ⟨q,List.mem_cons_of_mem _ hq,hz⟩
    rw [he]
    exact (closed_triangle _ _ _).union ih

private theorem pairwise_exclusive_of_filter_length {α : Type*} (f : α → Bool) (xs : List α)
    (h : (xs.filter f).length ≤ 1) : xs.Pairwise (fun a b => ¬ (f a = true ∧ f b = true)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : f a = true
    · simp only [List.filter_cons,ha,ite_true,List.length_cons] at h
      have hLen : (xs.filter f).length = 0 := by omega
      have hNil := List.length_eq_zero_iff.mp hLen
      refine List.pairwise_cons.mpr ⟨fun b hb hf => ?_,ih (by omega)⟩
      have hIn := List.mem_filter.mpr ⟨hb,hf.2⟩
      rw [hNil] at hIn
      simp at hIn
    · simp only [List.filter_cons,ha] at h
      exact List.pairwise_cons.mpr ⟨fun _ _ hf => ha hf.1,ih h⟩

theorem boundaryMesh_of_winding (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hX : Function.Injective fun i => (P.pt i).1) (faces : List (BoundaryTriangle n))
    (hFaces : ∀ f ∈ faces, f.clockwise P)
    (hW : ∀ z, offInputSegments P z →
      trianglesWeight (fun a b => edgeWeight (P.pt a) (P.pt b) z) faces =
        if z ∈ interior R then 1 else 0) : BoundaryMesh P R faces := by
  have count (z : Point) (hz : offInputSegments P z) :
      (((faces.filter fun f => decide (z ∈ interior (f.region P))).length : ℕ) : ℤ) =
        if z ∈ interior R then 1 else 0 := (windings_count_interiors hX hz faces hFaces).symm.trans (hW z hz)
  have inside (z : Point) (hz : offInputSegments P z) (f : BoundaryTriangle n) (hf : f ∈ faces)
      (h : z ∈ interior (f.region P)) : z ∈ interior R := by
    by_contra hn
    have hCount := count z hz
    rw [ite_eq_right hn] at hCount
    have hf' : f ∈ faces.filter (fun g => decide (z ∈ interior (g.region P))) :=
      List.mem_filter.mpr ⟨hf,decide_eq_true h⟩
    have hLen := List.length_pos_of_mem hf'
    omega
  have allCovered (z : Point) (hz : offInputSegments P z) (hIn : z ∈ interior R) :
      z ∈ triangleUnion P faces := by
    have hCount := count z hz
    rw [ite_eq_left hIn] at hCount
    have hNE : (faces.filter fun f => decide (z ∈ interior (f.region P))) ≠ [] := by
      intro h
      rw [h] at hCount
      norm_num at hCount
    obtain ⟨f,_,h⟩ := List.exists_cons_of_ne_nil hNE
    have hf : f ∈ faces.filter fun f => decide (z ∈ interior (f.region P)) := h.symm ▸ List.mem_cons_self
    obtain ⟨hMem,hInt⟩ := List.mem_filter.mp hf
    exact ⟨f,hMem,interior_subset (of_decide_eq_true hInt)⟩
  refine ⟨?_,hFaces,?_⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨f,hf,hx⟩
      have hInside : interior (f.region P) ⊆ R := by
        intro z hz
        by_contra hNot
        have hNear := Filter.inter_mem (isOpen_interior.mem_nhds hz) (S.closed.isOpen_compl.mem_nhds hNot)
        obtain ⟨y,⟨hy,hyOut⟩,hyOff⟩ := offInputSegments_near P hX hNear
        exact hyOut (interior_subset (inside y hyOff f hf hy))
      exact closure_minimal hInside S.closed ((triangle_closed_interior f (hFaces f hf)).symm ▸ hx)
    · have hClosed := triangleUnion_closed P faces
      rw [← polygon_regular_closed S hLeft hX]
      apply closure_minimal _ hClosed
      intro z hz
      by_contra hOut
      have hNear := Filter.inter_mem (isOpen_interior.mem_nhds hz) (hClosed.isOpen_compl.mem_nhds hOut)
      obtain ⟨y,⟨hy,hyOut⟩,hyOff⟩ := offInputSegments_near P hX hNear
      exact hyOut (allCovered y hyOff hy)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    apply Set.disjoint_left.mpr
    intro z hZi hZj
    have hNear := Filter.inter_mem (isOpen_interior.mem_nhds hZi) (isOpen_interior.mem_nhds hZj)
    obtain ⟨y,⟨hyI,hyJ⟩,hyOff⟩ := offInputSegments_near P hX hNear
    have hCount := count y hyOff
    have hBound : (faces.filter fun f => decide (y ∈ interior (f.region P))).length ≤ 1 := by
      split at hCount <;> omega
    have hPair := pairwise_exclusive_of_filter_length _ _ hBound
    exact (List.pairwise_iff_getElem.mp hPair i j hi hj hij) ⟨decide_eq_true hyI,decide_eq_true hyJ⟩

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
