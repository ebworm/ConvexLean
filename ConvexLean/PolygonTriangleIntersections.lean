import ConvexLean.PolygonTriangulationBoundaryIncidence
import ConvexLean.AreaConformMeeting

/-! Nonvertex contacts in a conforming clockwise mesh are exactly
shared sides. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Projection (triangle mem_triangle_iff)
open scoped Topology

noncomputable section

variable {n faces : ℕ} {P : Input n}

private def positiveFace (T : RawTriangles n faces) (P : Input n)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (i : Fin faces) : AreaPointLocation.Triangle :=
  ⟨P.pt ((T.get i).get 1),P.pt ((T.get i).get 0),P.pt ((T.get i).get 2),by
    rw [orient_swap]
    exact neg_pos.mpr (hClockwise i)⟩

private theorem positiveFace_closed (T : RawTriangles n faces) (P : Input n)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (i : Fin faces) :
    (positiveFace T P hClockwise i).closed = T.faceRegion P i := triangle_swap_first _ _ _

theorem RawTriangles.intersect_mem_frontiers (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {i j : Fin faces} (hNe : i ≠ j) {x : Point} (hx : x ∈ T.faceRegion P i ∩ T.faceRegion P j) :
    x ∈ frontier (T.faceRegion P i) ∩ frontier (T.faceRegion P j) := by
  let A := positiveFace T P hClockwise i
  let B := positiveFace T P hClockwise j
  have hA : A.closed = T.faceRegion P i := positiveFace_closed T P hClockwise i
  have hB : B.closed = T.faceRegion P j := positiveFace_closed T P hClockwise j
  have hApart : Disjoint (interior A.closed) (interior B.closed) := by
    rw [hA,hB]
    exact hMesh.disjoint i j hNe
  have hFirst := AreaPointLocation.Triangle.interior_disjoint_closed hApart
  have hSecond := AreaPointLocation.Triangle.interior_disjoint_closed hApart.symm
  rw [hA,hB] at hFirst
  rw [hA,hB] at hSecond
  exact ⟨(mem_frontier_iff_notMem_interior hx.1).mpr fun h => Set.disjoint_left.mp hFirst h hx.2,
    (mem_frontier_iff_notMem_interior hx.2).mpr fun h => Set.disjoint_left.mp hSecond h hx.1⟩

private theorem parallel_contact_same_endpoints {a b c d : Fin n}
    (hGP : Projection.GeneralPosition P) (hAB : a ≠ b) (hCD : c ≠ d)
    {x : Point} (hxAB : x ∈ segment ℝ (P.pt a) (P.pt b)) (hxCD : x ∈ segment ℝ (P.pt c) (P.pt d))
    (hParallel : ((P.pt b).1-(P.pt a).1)*((P.pt d).2-(P.pt c).2) -
      ((P.pt b).2-(P.pt a).2)*((P.pt d).1-(P.pt c).1) = 0) :
    (a,b) = (c,d) ∨ (a,b) = (d,c) := by
  have hEqual : orient (P.pt a) (P.pt b) (P.pt c) = orient (P.pt a) (P.pt b) (P.pt d) := by
    unfold orient
    linear_combination -hParallel
  have hCol := segment_collinear hxAB
  obtain ⟨s,t,_,_,hSum,rfl⟩ := hxCD
  rw [orientation_combination _ _ _ _ hSum,← hEqual,← add_mul,hSum,one_mul] at hCol
  have hD := hEqual.symm.trans hCol
  rcases vertex_or_endpoint hGP hAB hCol with hC | hC <;>
    rcases vertex_or_endpoint hGP hAB hD with hD | hD
  · exact (hCD (hC.trans hD.symm)).elim
  · exact Or.inl (Prod.ext hC.symm hD.symm)
  · exact Or.inr (Prod.ext hD.symm hC.symm)
  · exact (hCD (hC.trans hD.symm)).elim

theorem RawTriangles.clockwise_shared_reversed (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e f : Entry faces} (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f) :
    (T.occurrence e).first = (T.occurrence f).second ∧
      (T.occurrence e).second = (T.occurrence f).first := by
  rcases (EdgeOccurrence.key_eq_iff _ _).mp hShared with hSame | hReverse
  · have hFirst : (T.occurrence e).first = (T.occurrence f).first := congrArg Prod.fst hSame
    have hSecond : (T.occurrence e).second = (T.occurrence f).second := congrArg Prod.snd hSame
    have hTurnE := (T.occurrence_turn P e).trans_lt (hClockwise e.face)
    have hTurnF := (T.occurrence_turn P f).trans_lt (hClockwise f.face)
    rw [← hFirst,← hSecond] at hTurnF
    have hApart := hMesh.disjoint e.face f.face hNe
    rw [← T.occurrence_region P e,← T.occurrence_region P f,← hFirst,← hSecond] at hApart
    have hOpposite := conforming_shared_edge_opposite_sides hTurnE.ne hTurnF.ne hApart
    exact (hOpposite.not_ge (mul_pos_of_neg_of_neg hTurnE hTurnF).le).elim
  · exact ⟨congrArg Prod.fst hReverse,congrArg Prod.snd hReverse⟩

theorem RawTriangles.shared_edge_intersection (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e f : Entry faces} (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f) :
    T.faceRegion P e.face ∩ T.faceRegion P f.face =
      segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) := by
  obtain ⟨hFirst,hSecond⟩ := T.clockwise_shared_reversed hClockwise hMesh hNe hShared
  let a := P.pt (T.occurrence e).first
  let b := P.pt (T.occurrence e).second
  let c := P.pt (T.opposite e)
  let d := P.pt (T.opposite f)
  have hPosE : 0 < orient b a c := by
    rw [orient_swap b a,T.occurrence_turn (P := P) (e := e)]
    exact neg_pos.mpr (hClockwise e.face)
  have hPosF : 0 < orient a b d := by
    rw [orient_swap a b]
    change 0 < -orient (P.pt (T.occurrence e).second) (P.pt (T.occurrence e).first) d
    rw [hFirst,hSecond,T.occurrence_turn (P := P) (e := f)]
    exact neg_pos.mpr (hClockwise f.face)
  have hRegionE : triangle b a c = T.faceRegion P e.face :=
    (triangle_swap_first a b c).trans (T.occurrence_region P e)
  have hRegionF : triangle a b d = T.faceRegion P f.face := by
    change triangle (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) d = _
    rw [hFirst,hSecond,triangle_swap_first,T.occurrence_region]
  apply Set.Subset.antisymm
  · intro x hx
    have hE := (mem_triangle_iff hPosE).mp (hRegionE.symm ▸ hx.1)
    have hF := (mem_triangle_iff hPosF).mp (hRegionF.symm ▸ hx.2)
    have hZero : orient b a x = 0 := by
      have hOther := hF.1
      rw [orient_swap a b] at hOther
      exact le_antisymm (neg_nonneg.mp hOther) hE.1
    have hEdge := on_edge_of_zero hPosE (hRegionE.symm ▸ hx.1) hZero
    rwa [segment_symm ℝ b a] at hEdge
  · intro x hx
    have hx' : x ∈ segment ℝ (P.pt (T.occurrence f).first) (P.pt (T.occurrence f).second) := by
      rw [← hFirst,← hSecond,segment_symm]
      exact hx
    exact ⟨T.occurrence_segment_subset P e hx,T.occurrence_segment_subset P f hx'⟩

private theorem RawTriangles.open_contacts_share_edge (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e f : Entry faces} (hNe : e.face ≠ f.face) {x : Point}
    (hK : x ∈ openSegment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second))
    (hL : x ∈ openSegment ℝ (P.pt (T.occurrence f).first) (P.pt (T.occurrence f).second)) :
    T.sharedEdge e f := by
  let a := (T.occurrence e).second
  let b := (T.occurrence e).first
  let c := (T.occurrence f).second
  let d := (T.occurrence f).first
  have hPosE : 0 < orient (P.pt a) (P.pt b) (P.pt (T.opposite e)) := by
    unfold a b
    rw [orient_swap,T.occurrence_turn]
    exact neg_pos.mpr (hClockwise e.face)
  have hPosF : 0 < orient (P.pt c) (P.pt d) (P.pt (T.opposite f)) := by
    unfold c d
    rw [orient_swap,T.occurrence_turn]
    exact neg_pos.mpr (hClockwise f.face)
  have hEO : x ∈ openSegment ℝ (P.pt a) (P.pt b) := by rwa [openSegment_symm]
  have hFO : x ∈ openSegment ℝ (P.pt c) (P.pt d) := by rwa [openSegment_symm]
  have hRegionE : triangle (P.pt a) (P.pt b) (P.pt (T.opposite e)) = T.faceRegion P e.face :=
    (triangle_swap_first _ _ _).trans (T.occurrence_region P e)
  have hRegionF : triangle (P.pt c) (P.pt d) (P.pt (T.opposite f)) = T.faceRegion P f.face :=
    (triangle_swap_first _ _ _).trans (T.occurrence_region P f)
  have hApart : Disjoint (interior (triangle (P.pt a) (P.pt b) (P.pt (T.opposite e))))
      (interior (triangle (P.pt c) (P.pt d) (P.pt (T.opposite f)))) := by
    rw [hRegionE,hRegionF]
    exact hMesh.disjoint e.face f.face hNe
  have hParallel := AreaPointLocation.separated_open_sides_parallel hPosE hPosF hApart hEO hFO
  have hAB : a ≠ b := fun h => hPosE.ne' (by rw [h]; simp [orient])
  have hCD : c ≠ d := fun h => hPosF.ne' (by rw [h]; simp [orient])
  apply (EdgeOccurrence.key_eq_iff _ _).mpr
  rcases parallel_contact_same_endpoints hGP hAB hCD (openSegment_subset_segment ℝ _ _ hEO)
    (openSegment_subset_segment ℝ _ _ hFO) hParallel with h | h
  · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  · exact Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

theorem RawTriangles.nonvertex_contact_shared (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {i j : Fin faces} (hNe : i ≠ j) {x : Point}
    (hx : x ∈ T.faceRegion P i ∩ T.faceRegion P j) (hVertex : ∀ v : Fin n, x ≠ P.pt v) :
    ∃ (k l : Fin 3), T.sharedEdge ⟨i,k⟩ ⟨j,l⟩ ∧
      T.faceRegion P i ∩ T.faceRegion P j =
        segment ℝ (P.pt (T.occurrence ⟨i,k⟩).first) (P.pt (T.occurrence ⟨i,k⟩).second) := by
  obtain ⟨hI,hJ⟩ := T.intersect_mem_frontiers (P := P) hClockwise hMesh (i := i) (j := j) (x := x) hNe hx
  obtain ⟨k,hK⟩ := T.frontier_occurrence (P := P) hClockwise (i := i) (x := x) hI
  obtain ⟨l,hL⟩ := T.frontier_occurrence (P := P) hClockwise (i := j) (x := x) hJ
  let e : Entry faces := ⟨i,k⟩
  let f : Entry faces := ⟨j,l⟩
  have hEO : x ∈ openSegment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) :=
    mem_openSegment_of_ne_left_right (hVertex (T.occurrence e).first).symm
      (hVertex (T.occurrence e).second).symm hK
  have hFO : x ∈ openSegment ℝ (P.pt (T.occurrence f).first) (P.pt (T.occurrence f).second) :=
    mem_openSegment_of_ne_left_right (hVertex (T.occurrence f).first).symm
      (hVertex (T.occurrence f).second).symm hL
  have hShared : T.sharedEdge e f :=
    T.open_contacts_share_edge (P := P) hGP hClockwise hMesh (e := e) (f := f) (x := x) hNe hEO hFO
  have hEq := T.shared_edge_intersection (P := P) hClockwise hMesh (e := e) (f := f) hNe hShared
  exact ⟨k,l,hShared,hEq⟩

theorem RawTriangles.face_intersection_classify (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {i j : Fin faces} (hNe : i ≠ j) :
    T.faceRegion P i ∩ T.faceRegion P j = ∅ ∨
      (∃ (v : Fin n) (k l : Fin 3),
        (T.get i).get k = v ∧ (T.get j).get l = v ∧
        T.faceRegion P i ∩ T.faceRegion P j = {P.pt v}) ∨
      ∃ k l : Fin 3, T.sharedEdge ⟨i,k⟩ ⟨j,l⟩ ∧
        T.faceRegion P i ∩ T.faceRegion P j =
          segment ℝ (P.pt (T.occurrence ⟨i,k⟩).first) (P.pt (T.occurrence ⟨i,k⟩).second) := by
  classical
  let I := T.faceRegion P i ∩ T.faceRegion P j
  by_cases hInterior : ∃ x ∈ I, ∀ v : Fin n, x ≠ P.pt v
  · obtain ⟨x,hx,hGeneric⟩ := hInterior
    exact Or.inr (Or.inr (T.nonvertex_contact_shared (P := P) hGP hClockwise hMesh
      (i := i) (j := j) (x := x) hNe hx hGeneric))
  have hVertex (x : Point) (hx : x ∈ I) : ∃ v : Fin n, x = P.pt v := by
    by_contra h
    exact hInterior ⟨x,hx,fun v hv => h ⟨v,hv⟩⟩
  rcases I.eq_empty_or_nonempty with hEmpty | ⟨x,hx⟩
  · exact Or.inl hEmpty
  obtain ⟨v,rfl⟩ := hVertex x hx
  have hAt (k : Fin faces) (h : P.pt v ∈ frontier (T.faceRegion P k)) :
      ∃ m : Fin 3, (T.get k).get m = v := by
    obtain ⟨l,hl⟩ := T.frontier_occurrence hClockwise h
    let e : Entry faces := ⟨k,l⟩
    have hNeEdge : (T.occurrence e).first ≠ (T.occurrence e).second := by
      intro he
      have hTurn := (T.occurrence_turn P e).trans_lt (hClockwise k)
      rw [he] at hTurn
      simp [orient] at hTurn
    rcases vertex_or_endpoint hGP hNeEdge (segment_collinear hl) with h | h
    · exact ⟨finRotate 3 l,h.symm⟩
    · exact ⟨finRotate 3 (finRotate 3 l),h.symm⟩
  obtain ⟨hI,hJ⟩ := T.intersect_mem_frontiers hClockwise hMesh hNe hx
  obtain ⟨k,hK⟩ := hAt i hI
  obtain ⟨l,hL⟩ := hAt j hJ
  refine Or.inr (Or.inl ⟨v,k,l,hK,hL,?_⟩)
  change I = {P.pt v}
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨w,rfl⟩ := hVertex y hy
    by_contra hNot
    have hDistinct : v ≠ w := fun h => hNot (Set.mem_singleton_iff.mpr (congrArg P.pt h.symm))
    let z := (1/2 : ℝ) • P.pt v+(1/2 : ℝ) • P.pt w
    have hz : z ∈ openSegment ℝ (P.pt v) (P.pt w) := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hConv : Convex ℝ I := (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
    exact hInterior ⟨z,hConv.segment_subset hx hy (openSegment_subset_segment ℝ _ _ hz),
      VisibilityTest.openSegment_nonvertex hGP hDistinct hz⟩
  · exact Set.singleton_subset_iff.mpr hx

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
