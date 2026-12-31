import ConvexLean.PolygonMeshDualConnected
import ConvexLean.PolygonFunnelLocalSight

/-! At the first face the entering portal is an original boundary edge.
The far side is the whole polygon and stays connected after trimming it. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open scoped Topology

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

theorem RawTriangles.face_interior_nonempty (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (i : Fin faces) :
    (interior (T.faceRegion P i)).Nonempty := by
  let row := T.get i
  have hTurn : 0 < orient (P.pt (row.get 1)) (P.pt (row.get 0)) (P.pt (row.get 2)) := by
    rw [orient_swap]
    exact neg_pos.mpr (hClockwise i)
  let cell : AreaPointLocation.Triangle := ⟨P.pt (row.get 1),P.pt (row.get 0),P.pt (row.get 2),hTurn⟩
  have hEq : cell.closed = T.faceRegion P i := triangle_swap_first _ _ _
  exact hEq ▸ cell.interior_nonempty

theorem RawTriangles.polygon_without_boundary_edge_preconnected (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hCycle : Equiv.Perm.IsCycle B.next)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) {p q : Fin n} (hSide : (q,p) ∈ S.sides) :
    IsPreconnected (R \ segment ℝ (P.pt p) (P.pt q)) := by
  let E := segment ℝ (P.pt p) (P.pt q)
  have hOuter : E ⊆ frontier R := by
    change segment ℝ (P.pt p) (P.pt q) ⊆ frontier R
    rw [segment_symm]
    exact S.onFrontier (q,p) hSide
  let cells (i : Fin faces) := T.faceRegion P i \ E
  have hSub (i : Fin faces) : T.faceRegion P i ⊆ R :=
    fun _ h => hCover ▸ Set.mem_iUnion.mpr ⟨i,h⟩
  have hConn (i : Fin faces) : IsPreconnected (cells i) := by
    have hAway : interior (T.faceRegion P i) ⊆ cells i := by
      intro x hx
      refine ⟨interior_subset hx,fun hOn => ?_⟩
      have hInside := interior_mono (hSub i) hx
      exact (mem_frontier_iff_notMem_interior (interior_subset hInside)).mp (hOuter hOn) hInside
    exact (T.face_convex P i).interior.isPreconnected.subset_closure hAway
      (fun x hx => (T.face_convex P i).closure_interior_eq_closure_of_nonempty_interior
        (T.face_interior_nonempty hClockwise i) ▸ subset_closure hx.1)
  have hContact (i j : Fin faces) (hAdj : T.dualAdjacent i j) : (cells i ∩ cells j).Nonempty := by
    obtain ⟨hNe,k,l,hShared⟩ := hAdj
    let e : Entry faces := ⟨i,k⟩
    let f : Entry faces := ⟨j,l⟩
    let a := P.pt (T.occurrence e).first
    let b := P.pt (T.occurrence e).second
    let x := (1/2 : ℝ) • a+(1/2 : ℝ) • b
    have hOpen : x ∈ openSegment ℝ a b := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hSeg := openSegment_subset_segment ℝ _ _ hOpen
    have hInt := T.shared_edge_open_subset_interior hClockwise hMesh hCover S.closed (e := e) (f := f) hNe hShared hOpen
    have hFaces : x ∈ T.faceRegion P i ∩ T.faceRegion P j :=
      (T.shared_edge_intersection hClockwise hMesh (e := e) (f := f) hNe hShared).symm ▸ hSeg
    have hOff : x ∉ E := fun h => (mem_frontier_iff_notMem_interior (interior_subset hInt)).mp (hOuter h) hInt
    exact ⟨x,⟨hFaces.1,hOff⟩,⟨hFaces.2,hOff⟩⟩
  have hUnion : (⋃ i, cells i) = R \ E := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,hOff⟩ := Set.mem_iUnion.mp h
      exact ⟨hSub i hi,hOff⟩
    · rintro ⟨hx,hOff⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hCover.symm ▸ hx)
      exact Set.mem_iUnion.mpr ⟨i,hi,hOff⟩
  change IsPreconnected (R \ E)
  rw [← hUnion]
  apply IsPreconnected.iUnion_of_reflTransGen hConn
  intro i j
  exact Relation.ReflTransGen.mono (r := T.dualAdjacent) (p := fun k l => (cells k ∩ cells l).Nonempty)
    hContact i j (T.dual_connected_along_boundary S B hCycle hLeft hGP hClockwise hMesh hCover i j)

def RawTriangles.boundaryFunnelFace (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hCycle : Equiv.Perm.IsCycle B.next)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) (e : Entry faces)
    (hSide : ((T.occurrence e).second,(T.occurrence e).first) ∈ S.sides) :
    FunnelFace P R (T.occurrence e).first (T.occurrence e).first (T.occurrence e).second (T.opposite e) := by
  let p := P.pt (T.occurrence e).first
  let q := P.pt (T.occurrence e).second
  have hE : segment ℝ p q ⊆ R := by
    have hFront : frontier R ⊆ R := by
      simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
    apply Set.Subset.trans _ hFront
    rw [segment_symm]
    exact S.onFrontier _ hSide
  let portal : PortalSplit R p q := ⟨segment ℝ p q,R,closed_edge_segment p q,S.closed,
    Set.union_eq_right.mpr hE,Set.inter_eq_left.mpr hE⟩
  refine ⟨S,hLeft,hGP,hX,hCompact,hExterior,S.farLeft_of_compact hCompact,portal,
    left_mem_segment ℝ _ _,T.polygon_without_boundary_edge_preconnected S B hCycle hLeft hGP hClockwise hMesh hCover hSide,
    ?_,(T.occurrence_turn P e).trans_lt (hClockwise e.face)⟩
  change Projection.triangle p q (P.pt (T.opposite e)) ⊆ R
  rw [T.occurrence_region]
  exact fun _ hx => hCover ▸ Set.mem_iUnion.mpr ⟨e.face,hx⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
