import ConvexLean.PolygonMeshSharedPortals
import ConvexLean.PolygonFunnelNeighborhood

/-! The raw conforming mesh has connected dual vertex stars and a connected
dual graph. The complete boundary cycle connects their stars. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Projection (triangle)
open scoped Topology

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

def RawTriangles.dualAdjacent (T : RawTriangles n faces) (i j : Fin faces) : Prop :=
  i ≠ j ∧ ∃ k l : Fin 3, T.sharedEdge ⟨i,k⟩ ⟨j,l⟩

theorem RawTriangles.dualAdjacent_symm (T : RawTriangles n faces) :
    ∀ i j, T.dualAdjacent i j → T.dualAdjacent j i := by
  rintro i j ⟨hne,k,l,h⟩
  exact ⟨hne.symm,l,k,h.symm⟩

theorem RawTriangles.dualAdjacent_iff_buildLinks (T : RawTriangles n faces) (hMesh : T.Conforming P)
    {i j : Fin faces} :
    T.dualAdjacent i j ↔ ∃ k l : Fin 3, (buildLinks T).get (Entry.address ⟨i,k⟩) = some ⟨j,l⟩ := by
  constructor
  · rintro ⟨hNe,k,l,hShared⟩
    refine ⟨k,l,(T.conforming_buildLinks_get hMesh ⟨i,k⟩ ⟨j,l⟩).mpr ⟨?_,hShared⟩⟩
    exact fun h => hNe (congrArg Entry.face h).symm
  · rintro ⟨k,l,hLink⟩
    obtain ⟨hNe,hShared⟩ := (T.conforming_buildLinks_get hMesh ⟨i,k⟩ ⟨j,l⟩).mp hLink
    exact ⟨fun h => hNe (T.same_face_shared_eq hMesh h hShared).symm,k,l,hShared⟩

theorem RawTriangles.face_closed (T : RawTriangles n faces) (P : Input n) (i : Fin faces) :
    IsClosed (T.faceRegion P i) := closed_triangle _ _ _

theorem RawTriangles.face_convex (T : RawTriangles n faces) (P : Input n) (i : Fin faces) :
    Convex ℝ (T.faceRegion P i) := convex_convexHull ℝ _

theorem RawTriangles.face_nontrivial (T : RawTriangles n faces) (hMesh : T.Conforming P) (i : Fin faces) :
    (T.faceRegion P i).Nontrivial := by
  let a := P.pt ((T.get i).get 0)
  let b := P.pt ((T.get i).get 1)
  let c := P.pt ((T.get i).get 2)
  have hNe : a ≠ b := by
    intro h
    have hTurn : orient a b c ≠ 0 := hMesh.nondegenerate i
    exact hTurn (by rw [h]; simp [orient])
  exact Set.nontrivial_of_exists_ne (show a ∈ T.faceRegion P i from subset_convexHull ℝ _ (by simp [a]))
    ⟨b,subset_convexHull ℝ _ (by simp [b]),hNe.symm⟩

theorem RawTriangles.dualAdjacent_of_nontrivial (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {i j : Fin faces} (hNe : i ≠ j) (hMeet : (T.faceRegion P i ∩ T.faceRegion P j).Nontrivial) :
    T.dualAdjacent i j := by
  rcases T.face_intersection_classify hGP hClockwise hMesh hNe with hEmpty | hSingle | ⟨k,l,hShared,_⟩
  · rw [hEmpty] at hMeet
    exact (Set.not_nontrivial_empty hMeet).elim
  · obtain ⟨v,k,l,hK,hL,hEq⟩ := hSingle
    rw [hEq] at hMeet
    exact (Set.not_nontrivial_singleton hMeet).elim
  · exact ⟨hNe,k,l,hShared⟩

theorem RawTriangles.dual_vertex_star (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) {z : Point} {i j : Fin faces}
    (hi : z ∈ T.faceRegion P i) (hj : z ∈ T.faceRegion P j) :
    Relation.ReflTransGen (fun k l => T.dualAdjacent k l ∧ z ∈ T.faceRegion P k ∧ z ∈ T.faceRegion P l) i j :=
  PortalSplit.dual_star_of_local_region (T.faceRegion P) T.dualAdjacent (T.face_closed P) (T.face_convex P)
    (T.face_nontrivial hMesh) hCover (polygon_locally_preconnected_without_center S B hLeft hGP)
    (fun _ _ hNe hMeet => T.dualAdjacent_of_nontrivial hGP hClockwise hMesh hNe hMeet) hi hj

theorem RawTriangles.dual_connected_along_boundary (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hCycle : Equiv.Perm.IsCycle B.next)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) (i j : Fin faces) :
    Relation.ReflTransGen T.dualAdjacent i j := by
  let start := (T.get i).get 0
  let target := (T.get j).get 0
  let reaches (v : Fin n) := ∃ k : Fin faces, P.pt v ∈ T.faceRegion P k ∧ Relation.ReflTransGen T.dualAdjacent i k
  have hRep (k : Fin faces) : P.pt ((T.get k).get 0) ∈ T.faceRegion P k := subset_convexHull ℝ _ (by simp)
  have hMoves (v : Fin n) : B.next v ≠ v :=
    (S.distinctEndpoints (v,B.next v) (B.outgoing v)).symm
  have hStep (v : Fin n) (h : reaches v) : reaches (B.next v) := by
    obtain ⟨k,hk,hReach⟩ := h
    obtain ⟨e,heFirst,heSecond⟩ := T.boundary_side_reversed_occurs S hLeft hGP hCover hClockwise (B.outgoing v)
    have hVIn : P.pt v ∈ T.faceRegion P e.face := by
      apply T.occurrence_segment_subset P e
      rw [heSecond]
      exact right_mem_segment ℝ _ _
    have hNextIn : P.pt (B.next v) ∈ T.faceRegion P e.face := by
      apply T.occurrence_segment_subset P e
      rw [heFirst]
      exact left_mem_segment ℝ _ _
    have hStar := T.dual_vertex_star S B hLeft hGP hClockwise hMesh hCover hk hVIn
    have hStar' := Relation.ReflTransGen.mono
      (r := fun u w => T.dualAdjacent u w ∧ P.pt v ∈ T.faceRegion P u ∧ P.pt v ∈ T.faceRegion P w)
      (p := T.dualAdjacent) (fun _ _ he => he.1) k e.face hStar
    exact ⟨e.face,hNextIn,hReach.trans hStar'⟩
  have hRun (k : ℕ) : reaches ((B.next^k) start) := by
    induction k with
    | zero => simpa only [pow_zero,Equiv.Perm.one_apply] using (show reaches start from ⟨i,hRep i,.refl⟩)
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact hStep _ ih
  obtain ⟨steps,hReach⟩ := hCycle.exists_pow_eq (hMoves start) (hMoves target)
  obtain ⟨l,hl,hFrom⟩ := hReach ▸ hRun steps
  have hStar := T.dual_vertex_star S B hLeft hGP hClockwise hMesh hCover hl (hRep j)
  have hStar' := Relation.ReflTransGen.mono
    (r := fun u w => T.dualAdjacent u w ∧ P.pt target ∈ T.faceRegion P u ∧ P.pt target ∈ T.faceRegion P w)
    (p := T.dualAdjacent) (fun _ _ he => he.1) l j hStar
  exact hFrom.trans hStar'

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
