import ConvexLean.PolygonFunnelDirectoryGeometry

/-! Every side of an oriented covered polygon has a reversed occurrence in
its clockwise triangle array. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Projection (triangle triangle_rotate)
open scoped Topology

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

theorem triangle_swap_first (a b c : Point) : triangle b a c = triangle a b c := by
  unfold triangle
  rw [Set.insert_comm]

theorem RawTriangles.occurrence_region (T : RawTriangles n faces) (P : Input n) (e : Entry faces) :
    triangle (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) (P.pt (T.opposite e)) =
      T.faceRegion P e.face := by
  rcases e with ⟨i,j⟩
  fin_cases j
  · exact (triangle_rotate _ _ _).symm
  · exact triangle_rotate _ _ _
  · rfl

theorem RawTriangles.occurrence_turn (T : RawTriangles n faces) (P : Input n) (e : Entry faces) :
    orient (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) (P.pt (T.opposite e)) =
      T.faceTurn P e.face := by
  rcases e with ⟨i,j⟩
  fin_cases j
  · exact (orient_cycle _ _ _).symm
  · exact orient_cycle _ _ _
  · rfl

theorem RawTriangles.occurrence_segment_subset (T : RawTriangles n faces) (P : Input n) (e : Entry faces) :
    segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) ⊆ T.faceRegion P e.face := by
  rw [← T.occurrence_region P e]
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

theorem RawTriangles.frontier_occurrence (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) {i : Fin faces} {x : Point}
    (h : x ∈ frontier (T.faceRegion P i)) :
    ∃ k : Fin 3, x ∈ segment ℝ (P.pt (T.occurrence ⟨i,k⟩).first) (P.pt (T.occurrence ⟨i,k⟩).second) := by
  let a := P.pt ((T.get i).get 0)
  let b := P.pt ((T.get i).get 1)
  let c := P.pt ((T.get i).get 2)
  have hPos : 0 < orient b a c := by
    rw [orient_swap b a]
    exact neg_pos.mpr (hClockwise i)
  change x ∈ frontier (triangle a b c) at h
  rw [← triangle_swap_first a b c] at h
  rcases frontier_triangle hPos h with (hBA | hAC) | hCB
  · refine ⟨2,?_⟩
    change x ∈ segment ℝ a b
    rwa [segment_symm]
  · refine ⟨1,?_⟩
    change x ∈ segment ℝ c a
    rwa [segment_symm]
  · refine ⟨0,?_⟩
    change x ∈ segment ℝ b c
    rwa [segment_symm]

private theorem orientation_nonnegative_of_visible_from_side (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {x y : Point}
    (hx : x ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) (hVis : Sees R x y) :
    0 ≤ orient (P.pt e.1) (P.pt e.2) y := by
  by_contra! hNeg
  obtain ⟨r,hr,hNear⟩ := hLeft e he x hx
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hx)
  have hLimit := segment_subset_closure_openSegment (left_mem_segment ℝ x y)
  obtain ⟨z,hz,hSegment⟩ := mem_closure_iff_nhds.mp hLimit _ (Metric.ball_mem_nhds x hr)
  have hZ : orient (P.pt e.1) (P.pt e.2) z < 0 := by
    obtain ⟨s,t,_,ht,hSum,rfl⟩ := hSegment
    rw [orientation_combination _ _ _ _ hSum,hLine,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg ht hNeg
  exact (hNear z hz).2 hZ (hVis (openSegment_subset_segment ℝ _ _ hSegment))

theorem RawTriangles.boundary_side_reversed_occurs (T : RawTriangles n faces)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hCover : (⋃ i, T.faceRegion P i) = R) (hClockwise : ∀ i, T.faceTurn P i < 0)
    {a b : Fin n} (he : (a,b) ∈ S.sides) :
    ∃ e : Entry faces, (T.occurrence e).first = b ∧ (T.occurrence e).second = a := by
  let x := (1/2 : ℝ) • P.pt a+(1/2 : ℝ) • P.pt b
  have hx : x ∈ openSegment ℝ (P.pt a) (P.pt b) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hSFront := S.onFrontier (a,b) he (openSegment_subset_segment ℝ _ _ hx)
  have hxR : x ∈ R := by
    have h := frontier_subset_closure hSFront
    rwa [S.closed.closure_eq] at h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hCover.symm ▸ hxR)
  have hSub : T.faceRegion P i ⊆ R := fun z hz => hCover ▸ Set.mem_iUnion.mpr ⟨i,hz⟩
  have hxFront : x ∈ frontier (T.faceRegion P i) :=
    (mem_frontier_iff_notMem_interior hi).mpr fun hz =>
      (mem_frontier_iff_notMem_interior hxR).mp hSFront (interior_mono hSub hz)
  obtain ⟨k,hk⟩ := T.frontier_occurrence hClockwise hxFront
  let e : Entry faces := ⟨i,k⟩
  let u := (T.occurrence e).first
  let v := (T.occurrence e).second
  let w := T.opposite e
  have hUV : orient (P.pt u) (P.pt v) (P.pt w) < 0 :=
    (T.occurrence_turn P e).trans_lt (hClockwise i)
  have hNe : u ≠ v := fun h => (ne_of_lt hUV) (by simp [h,orient])
  have hVertex := VisibilityTest.openSegment_nonvertex hGP (S.distinctEndpoints (a,b) he) hx
  have hxOpen : x ∈ openSegment ℝ (P.pt u) (P.pt v) :=
    mem_openSegment_of_ne_left_right (hVertex u).symm (hVertex v).symm hk
  have hSeen {z : Point} (hz : z ∈ T.faceRegion P i) : Sees R x z :=
    ((convex_convexHull ℝ _).segment_subset hi hz).trans hSub
  have hU := orientation_nonnegative_of_visible_from_side S hLeft he hx
    (hSeen (T.occurrence_segment_subset P e (left_mem_segment ℝ _ _)))
  have hV := orientation_nonnegative_of_visible_from_side S hLeft he hx
    (hSeen (T.occurrence_segment_subset P e (right_mem_segment ℝ _ _)))
  have hW := orientation_nonnegative_of_visible_from_side S hLeft he hx
    (hSeen (show P.pt w ∈ T.faceRegion P i by
      rw [← T.occurrence_region P e]
      exact subset_convexHull ℝ _ (by simp [w])))
  have hEnds : orient (P.pt a) (P.pt b) (P.pt u) = 0 ∧ orient (P.pt a) (P.pt b) (P.pt v) = 0 := by
    have hX := segment_collinear (openSegment_subset_segment ℝ _ _ hx)
    obtain ⟨s,t,hs,ht,hSum,hCombo⟩ := hxOpen
    rw [← hCombo,orientation_combination _ _ _ _ hSum] at hX
    change 0 ≤ orient (P.pt a) (P.pt b) (P.pt u) at hU
    change 0 ≤ orient (P.pt a) (P.pt b) (P.pt v) at hV
    exact ⟨by nlinarith,by nlinarith⟩
  have hAB := S.distinctEndpoints (a,b) he
  rcases vertex_or_endpoint hGP hAB hEnds.1 with h | h <;>
    rcases vertex_or_endpoint hGP hAB hEnds.2 with h' | h'
  · exact (hNe (h.trans h'.symm)).elim
  · have hPos : 0 ≤ orient (P.pt u) (P.pt v) (P.pt w) := by rwa [h,h']
    exact (hUV.not_ge hPos).elim
  · exact ⟨e,h,h'⟩
  · exact (hNe (h.trans h'.symm)).elim

theorem RawTriangles.boundary_side_occurrence_not_forward (T : RawTriangles n faces)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCover : (⋃ i, T.faceRegion P i) = R) (hClockwise : ∀ i, T.faceTurn P i < 0)
    {a b : Fin n} (he : (a,b) ∈ S.sides) (e : Entry faces) :
    ¬ ((T.occurrence e).first = a ∧ (T.occurrence e).second = b) := by
  rintro ⟨ha,hb⟩
  let x := (1/2 : ℝ) • P.pt a+(1/2 : ℝ) • P.pt b
  let c := P.pt (T.opposite e)
  have hx : x ∈ openSegment ℝ (P.pt a) (P.pt b) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hxSeg := openSegment_subset_segment ℝ _ _ hx
  have hxT : x ∈ T.faceRegion P e.face := by
    apply T.occurrence_segment_subset P e
    rwa [ha,hb]
  have hcT : c ∈ T.faceRegion P e.face := by
    rw [← T.occurrence_region P e]
    exact subset_convexHull ℝ _ (by simp [c])
  have hSub : T.faceRegion P e.face ⊆ R := fun z hz => hCover ▸ Set.mem_iUnion.mpr ⟨e.face,hz⟩
  have hVis : Sees R x c := ((convex_convexHull ℝ _).segment_subset hxT hcT).trans hSub
  have hPos := orientation_nonnegative_of_visible_from_side S hLeft he hx hVis
  have hNeg := (T.occurrence_turn P e).trans_lt (hClockwise e.face)
  rw [ha,hb] at hNeg
  exact hNeg.not_ge hPos

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
