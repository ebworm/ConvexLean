import ConvexLean.PolygonTriangulationBridge
import ConvexLean.PolygonMeshSharedPortals

/-! A strict mesh diagonal divides all triangular faces into two sides. -/
namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Projection (triangle)
open scoped Topology Classical

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

theorem RawTriangles.face_interior_nonempty (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (i : Fin faces) : (interior (T.faceRegion P i)).Nonempty := by
  let e : Entry faces := ⟨i, 0⟩
  let p := P.pt (T.occurrence e).first
  let q := P.pt (T.occurrence e).second
  let a := P.pt (T.opposite e)
  let z := (1/2 : ℝ) • q + (1/2 : ℝ) • p
  have hz : z ∈ openSegment ℝ q p := ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hPos : 0 < orient q p a := by
    rw [orient_swap q p]
    exact neg_pos.mpr ((T.occurrence_turn P e).trans_lt (hClockwise i))
  obtain ⟨r, hr, hNear⟩ := triangle_interior_near_open_base hPos hz
  have hOn := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  obtain ⟨w, hW, hSide⟩ := PolygonWinding.left_halfball_reaches hOn hPos (Metric.ball_mem_nhds z hr)
  have he : triangle q p a = T.faceRegion P i := (triangle_swap_first p q a).trans (T.occurrence_region P e)
  exact ⟨w, he ▸ hNear w hW hSide⟩

theorem RawTriangles.face_interior_closure (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (i : Fin faces) : closure (interior (T.faceRegion P i)) = T.faceRegion P i := by
  have hConv : Convex ℝ (T.faceRegion P i) := convex_convexHull _ _
  exact (hConv.closure_interior_eq_closure_of_nonempty_interior (T.face_interior_nonempty hClockwise i)).trans
    ((closed_triangle _ _ _).closure_eq)

theorem RawTriangles.face_interior_off_shared (T : RawTriangles n faces) (S : PolygonSides P R)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    {e f : Entry faces} (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f) (i : Fin faces) :
    Disjoint (interior (T.faceRegion P i))
      (segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second)) := by
  let p := P.pt (T.occurrence e).first
  let q := P.pt (T.occurrence e).second
  let a := P.pt (T.opposite f)
  let b := P.pt (T.opposite e)
  obtain ⟨hp, hq⟩ := T.clockwise_shared_reversed hClockwise hMesh hNe hShared
  have hNeg : orient p q b < 0 := (T.occurrence_turn P e).trans_lt (hClockwise e.face)
  have hPos : 0 < orient p q a := by
    change 0 < orient (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) a
    rw [hp, hq, orient_swap]
    exact neg_pos.mpr ((T.occurrence_turn P f).trans_lt (hClockwise f.face))
  have hNear : triangle p q a = T.faceRegion P f.face := by
    change triangle (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) a = _
    rw [hp, hq, triangle_swap_first, T.occurrence_region]
  have hFar : triangle p q b = T.faceRegion P e.face := T.occurrence_region P e
  have hDis : Disjoint (interior (T.faceRegion P i)) (interior (triangle p q a)) ∨
      Disjoint (interior (T.faceRegion P i)) (interior (triangle p q b)) := by
    rw [hNear, hFar]
    by_cases he : i = e.face
    · exact Or.inl (hMesh.disjoint i f.face (he ▸ hNe))
    · exact Or.inr (hMesh.disjoint i e.face he)
  have hOpen := face_interior_avoids_open_portal hPos hNeg hDis
  have hSub : T.faceRegion P i ⊆ R := fun x hx => hCover ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
  refine Set.disjoint_left.mpr fun z hz hzSeg => ?_
  have hInt := interior_mono hSub hz
  have hP : z ≠ p := fun he => Set.disjoint_left.mp disjoint_interior_frontier (he ▸ hInt) (S.vertices _)
  have hQ : z ≠ q := fun he => Set.disjoint_left.mp disjoint_interior_frontier (he ▸ hInt) (S.vertices _)
  exact Set.disjoint_left.mp hOpen hz (mem_openSegment_of_ne_left_right hP.symm hQ.symm hzSeg)

theorem RawTriangles.separate_shared_faces (T : RawTriangles n faces) (S : PolygonSides P R)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    {e f : Entry faces} (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f) {A B : Set Point}
    (hA : IsClosed A) (hB : IsClosed B) (hUnion : A ∪ B = R) (hDisjoint : Disjoint (interior A) (interior B))
    (hFrontier : frontier A ∪ frontier B ⊆ frontier R ∪
      segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second))
    (hBoth : segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) ⊆ frontier A ∩ frontier B) :
    ∃ side : Fin faces → Bool, side e.face ≠ side f.face ∧
      (∀ i, side i = false → T.faceRegion P i ⊆ A) ∧ (∀ i, side i = true → T.faceRegion P i ⊆ B) := by
  let p := P.pt (T.occurrence e).first
  let q := P.pt (T.occurrence e).second
  let a := P.pt (T.opposite f)
  let b := P.pt (T.opposite e)
  let side (i : Fin faces) := decide (T.faceRegion P i ⊆ B)
  have hEither (i : Fin faces) : T.faceRegion P i ⊆ A ∨ T.faceRegion P i ⊆ B :=
    face_lies_on_one_side (convex_convexHull _ _) (T.face_interior_nonempty hClockwise i) (closed_triangle _ _ _)
      (fun x hx => hCover ▸ Set.mem_iUnion.mpr ⟨i, hx⟩) hA hB hUnion hDisjoint hFrontier
      (T.face_interior_off_shared S hClockwise hMesh hCover hNe hShared i)
  have hLeft (i : Fin faces) (hi : side i = false) : T.faceRegion P i ⊆ A :=
    (hEither i).resolve_right (fun h => Bool.false_ne_true (hi.symm.trans (decide_eq_true h)))
  have hRight (i : Fin faces) (hi : side i = true) : T.faceRegion P i ⊆ B := of_decide_eq_true hi
  have hNotBoth (i : Fin faces) (hI : T.faceRegion P i ⊆ A) (hJ : T.faceRegion P i ⊆ B) : False := by
    obtain ⟨x, hx⟩ := T.face_interior_nonempty hClockwise i
    exact Set.disjoint_left.mp hDisjoint (interior_mono hI hx) (interior_mono hJ hx)
  obtain ⟨hp, hq⟩ := T.clockwise_shared_reversed hClockwise hMesh hNe hShared
  have hNeg : orient p q b < 0 := (T.occurrence_turn P e).trans_lt (hClockwise e.face)
  have hPos : 0 < orient p q a := by
    change 0 < orient (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) a
    rw [hp, hq, orient_swap]
    exact neg_pos.mpr ((T.occurrence_turn P f).trans_lt (hClockwise f.face))
  have hNear : triangle p q a = T.faceRegion P f.face := by
    change triangle (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) a = _
    rw [hp, hq, triangle_swap_first, T.occurrence_region]
  have hFar : triangle p q b = T.faceRegion P e.face := T.occurrence_region P e
  let z := (1/2 : ℝ) • p + (1/2 : ℝ) • q
  have hz : z ∈ openSegment ℝ p q := ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hZ := hBoth (openSegment_subset_segment ℝ _ _ hz)
  have hFrontA : z ∈ frontier A := hZ.1
  have hFrontB : z ∈ frontier B := hZ.2
  have hSep := incident_triangles_separated hz hPos hNeg hFrontA hFrontB (hNear.symm ▸ hEither f.face) (hFar.symm ▸ hEither e.face)
  rw [hNear, hFar] at hSep
  refine ⟨side, ?_, hLeft, hRight⟩
  intro he
  rcases hSep with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hE : side e.face = true := decide_eq_true hb
    exact hNotBoth f.face ha (hRight _ (he.symm.trans hE))
  · have hF : side f.face = true := decide_eq_true ha
    exact hNotBoth e.face hb (hRight _ (he.trans hF))

theorem RawTriangles.opposite_partition_shared_in_portal (T : RawTriangles n faces) (S : PolygonSides P R)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    {g h : Entry faces} (hNe : g.face ≠ h.face) (hShared : T.sharedEdge g h) {A B : Set Point} {p q : Point}
    (hDisjoint : Disjoint (interior A) (interior B)) (hFrontier : frontier A ⊆ frontier R ∪ segment ℝ p q)
    (hFirst : T.faceRegion P g.face ⊆ A) (hSecond : T.faceRegion P h.face ⊆ B) :
    T.faceRegion P g.face ∩ T.faceRegion P h.face ⊆ segment ℝ p q := by
  let a := P.pt (T.occurrence g).first
  let b := P.pt (T.occurrence g).second
  have hInside := T.shared_edge_open_subset_interior hClockwise hMesh hCover S.closed hNe hShared
  have hHit : openSegment ℝ a b ⊆ segment ℝ p q := by
    intro x hx
    have hxSeg := openSegment_subset_segment ℝ _ _ hx
    have hxA : x ∈ A := hFirst (T.occurrence_segment_subset P g hxSeg)
    have hxSecond : x ∈ T.faceRegion P h.face := by
      have hEq := T.shared_edge_intersection hClockwise hMesh hNe hShared
      exact (hEq.symm ▸ hxSeg : x ∈ T.faceRegion P g.face ∩ T.faceRegion P h.face).2
    have hxNot : x ∉ interior A := by
      intro hxIn
      have hClose : x ∈ closure (interior (T.faceRegion P h.face)) := by
        rw [T.face_interior_closure hClockwise]
        exact hxSecond
      obtain ⟨y, hyA, hySecond⟩ := mem_closure_iff_nhds.mp hClose _ (isOpen_interior.mem_nhds hxIn)
      exact Set.disjoint_left.mp hDisjoint hyA (interior_mono hSecond hySecond)
    exact (hFrontier ((mem_frontier_iff_notMem_interior hxA).mpr hxNot)).resolve_left
      (Set.disjoint_left.mp disjoint_interior_frontier (hInside hx))
  rw [T.shared_edge_intersection hClockwise hMesh hNe hShared]
  exact segment_subset_closure_openSegment.trans (closure_minimal hHit (closed_edge_segment _ _))

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
