import ConvexLean.PolygonMeshTraversalCuts
import ConvexLean.PolygonMeshSubtreeLabels
import ConvexLean.PolygonFunnelBoundaryGeometry
import ConvexLean.PolygonFunnelSubtreePlan

/-! Certify the actual funnel traversal rooted at a reversed polygon side. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open scoped Topology
noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point} {T : RawTriangles n faces}

namespace MeshTraversalCuts

def vertexSet (D : MeshTraversalCuts T) : Option (Entry faces) → Finset (Fin n)
  | none => ∅
  | some e => T.labelsOf (D.faceSet (some e)) \ {(T.occurrence e).first, (T.occurrence e).second}

theorem subtree_vertex_partition (D : MeshTraversalCuts T)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) (e : Entry faces)
    (hPartition : let row := (buildDirectory T).out.find e
      Disjoint (D.faceSet row.left) (D.faceSet row.right) ∧ e.face ∉ D.faceSet row.left ∪ D.faceSet row.right ∧
      D.faceSet (some e) = insert e.face (D.faceSet row.left ∪ D.faceSet row.right)) :
    let row := (buildDirectory T).out.find e
    Disjoint (D.vertexSet row.left) (D.vertexSet row.right) ∧ row.opposite ∉ D.vertexSet row.left ∪ D.vertexSet row.right ∧
      D.vertexSet (some e) = insert row.opposite (D.vertexSet row.left ∪ D.vertexSet row.right) := by
  let row := (buildDirectory T).out.find e
  let p := (T.occurrence e).first
  let q := (T.occurrence e).second
  let t := T.opposite e
  have hOpp : row.opposite = t := (T.buildDirectory_lookup e).1
  obtain ⟨hDis, hFresh, hPart⟩ := hPartition
  have hOutL : e.face ∉ D.faceSet row.left := fun hm => hFresh (Finset.mem_union_left _ hm)
  have hOutR : e.face ∉ D.faceSet row.right := fun hm => hFresh (Finset.mem_union_right _ hm)
  have hL : D.vertexSet row.left = T.labelsOf (D.faceSet row.left) \ {p,t} := by
    cases hl : row.left with
    | none => simp [vertexSet, faceSet, RawTriangles.labelsOf]
    | some l =>
      obtain ⟨_, hp, ht⟩ := T.buildDirectory_left_portal hCW hMesh (show row.left = some l from hl)
      change T.labelsOf (D.faceSet (some l)) \ {(T.occurrence l).first, (T.occurrence l).second} = _
      rw [hp, ht, hOpp]
  have hR : D.vertexSet row.right = T.labelsOf (D.faceSet row.right) \ {t,q} := by
    cases hr : row.right with
    | none => simp [vertexSet, faceSet, RawTriangles.labelsOf]
    | some r =>
      obtain ⟨_, ht, hq⟩ := T.buildDirectory_right_portal hCW hMesh (show row.right = some r from hr)
      change T.labelsOf (D.faceSet (some r)) \ {(T.occurrence r).first, (T.occurrence r).second} = _
      rw [ht, hq, hOpp]
  have hCrossLeft : ∀ i j, T.dualAdjacent i j → i ∈ D.faceSet row.left → j ∉ D.faceSet row.left →
      T.faceRegion P i ∩ T.faceRegion P j ⊆ segment ℝ (P.pt p) (P.pt t) := by
    intro i j hAdj hi hj
    cases hl : row.left with
    | none => simp [hl, faceSet] at hi
    | some l =>
      obtain ⟨_, hp, ht⟩ := T.buildDirectory_left_portal hCW hMesh (show row.left = some l from hl)
      have hCut := D.crossing_face_intersection hCW hMesh hAdj (hl ▸ hi) (hl ▸ hj)
      rwa [hp, ht, hOpp] at hCut
  have hCrossRight : ∀ i j, T.dualAdjacent i j → i ∈ D.faceSet row.right → j ∉ D.faceSet row.right →
      T.faceRegion P i ∩ T.faceRegion P j ⊆ segment ℝ (P.pt t) (P.pt q) := by
    intro i j hAdj hi hj
    cases hr : row.right with
    | none => simp [hr, faceSet] at hi
    | some r =>
      obtain ⟨_, ht, hq⟩ := T.buildDirectory_right_portal hCW hMesh (show row.right = some r from hr)
      have hCut := D.crossing_face_intersection hCW hMesh hAdj (hr ▸ hi) (hr ▸ hj)
      rwa [ht, hq, hOpp] at hCut
  obtain ⟨hDL, hNew, hExact⟩ := T.subtree_label_partition_from_cuts S B hLeft hGP hCW hMesh hCover e
    hDis hOutL hOutR hCrossLeft hCrossRight
  change Disjoint (D.vertexSet row.left) (D.vertexSet row.right) ∧ row.opposite ∉ _ ∧ _
  rw [hL, hR, hOpp]
  exact ⟨hDL, hNew, by rw [vertexSet, hPart]; exact hExact⟩

def directedSubtreeCover (D : MeshTraversalCuts T)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hCycle : Equiv.Perm.IsCycle B.next)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (start : Entry faces) (hSide : ((T.occurrence start).second, (T.occurrence start).first) ∈ S.sides)
    (hPartition : ∀ e, let row := (buildDirectory T).out.find e
      Disjoint (D.faceSet row.left) (D.faceSet row.right) ∧ e.face ∉ D.faceSet row.left ∪ D.faceSet row.right ∧
      D.faceSet (some e) = insert e.face (D.faceSet row.left ∪ D.faceSet row.right)) :
    DirectedSubtreeCover P R (T.occurrence start).first (buildDirectory T).out := by
  let root := (T.occurrence start).first
  let valid (e : Entry faces) := e = start ∨ start.face ∉ D.faceSet (some e)
  let portal (e : Entry faces) := ((T.occurrence e).first, (T.occurrence e).second)
  have hChild (e : Entry faces) (he : valid e) (f : Entry faces)
      (hChild : let row := (buildDirectory T).out.find e
        row.left = some f ∨ row.right = some f) : valid f := by
    let row := (buildDirectory T).out.find e
    obtain ⟨_, hFresh, hPart⟩ := hPartition e
    have hUnion : D.faceSet (some f) ⊆ D.faceSet row.left ∪ D.faceSet row.right := by
      intro i hi
      rcases hChild with h | h
      · exact Finset.mem_union_left _ (h.symm ▸ hi)
      · exact Finset.mem_union_right _ (h.symm ▸ hi)
    refine Or.inr fun hm => ?_
    rcases he with rfl | he
    · exact hFresh (hUnion hm)
    · exact he (hPart.symm ▸ Finset.mem_insert_of_mem (hUnion hm))
  refine ⟨valid, portal, D.faceSet, D.vertexSet, rfl, rfl, ?_, ?_, fun e _ => hPartition e,
    fun e _ => D.subtree_vertex_partition S B hLeft hGP hCW hMesh hCover e (hPartition e), ?_⟩
  · intro e he f hf
    obtain ⟨_, hp, ht⟩ := T.buildDirectory_left_portal hCW hMesh hf
    exact ⟨hChild e he f (Or.inl hf), Prod.ext hp ht⟩
  · intro e he f hf
    obtain ⟨_, ht, hq⟩ := T.buildDirectory_right_portal hCW hMesh hf
    exact ⟨hChild e he f (Or.inr hf), Prod.ext ht hq⟩
  · intro e he
    have hOpp : ((buildDirectory T).out.find e).opposite = T.opposite e := (T.buildDirectory_lookup e).1
    rw [hOpp]
    by_cases hStart : e = start
    · subst e
      exact T.boundaryFunnelFace S B hCycle hLeft hGP hX hCompact hExterior hCW hMesh hCover start hSide
    · have hOutside := he.resolve_left hStart
      cases hl : (buildLinks T).get e.address with
      | none => exact (hOutside (D.faceSet_of_boundary hl ▸ Finset.mem_univ _)).elim
      | some f =>
        have hConn := T.dual_connected_along_boundary S B hCycle hLeft hGP hCW hMesh hCover
        have hRoot : P.pt root ∈ T.faceRegion P start.face :=
          T.occurrence_segment_subset P start (left_mem_segment ℝ _ _)
        have hNear : (D.cut e f hl).side start.face = false := by
          cases hr : (D.cut e f hl).side start.face
          · rfl
          · exact (hOutside (D.mem_faceSet.mpr ((D.side_some hl).symm ▸ hr))).elim
        exact T.internalFunnelFace S B hLeft hGP hX hCompact hExterior hCW hMesh hCover hConn
          (link_adjacent hMesh hl).1 ((T.conforming_buildLinks_get hMesh e f).mp hl).2 (D.cut e f hl) hNear hRoot

end MeshTraversalCuts

theorem MeshTraversalCuts.boundary_entry_certified (D : MeshTraversalCuts T)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hCycle : Equiv.Perm.IsCycle B.next)
    (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R)
    (start : Entry faces) (hSide : ((T.occurrence start).second, (T.occurrence start).first) ∈ S.sides)
    (hPartition : ∀ e, let row := (buildDirectory T).out.find e
      Disjoint (D.faceSet row.left) (D.faceSet row.right) ∧ e.face ∉ D.faceSet row.left ∪ D.faceSet row.right ∧
      D.faceSet (some e) = insert e.face (D.faceSet row.left ∪ D.faceSet row.right)) :
    IndexedTreeEntry.Certified P R T (T.occurrence start).first ⟨(T.occurrence start).second, some start⟩ := by
  let F := D.directedSubtreeCover S B hCycle hLeft hGP hX hCompact hExterior hCW hMesh hCover start hSide hPartition
  have hBoundary := T.boundary_entry_has_no_neighbor S hCover hCW hMesh hSide (e := start) rfl rfl
  have hVisible : Sees R (P.pt (T.occurrence start).first) (P.pt (T.occurrence start).second) := by
    rw [Sees, segment_symm]
    exact fun _ hz => S.closed.closure_eq ▸ frontier_subset_closure (S.onFrontier _ hSide hz)
  apply F.entryCertified (T.occurrence start).second start (Or.inl rfl) rfl
    (T.occurrence_endpoints_ne hCW start) hVisible
  change T.labelsOf (D.faceSet (some start)) \ {(T.occurrence start).first, (T.occurrence start).second} = _
  rw [D.faceSet_of_boundary hBoundary, T.labelsOf_univ S B hLeft hGP hCW hCover, Finset.pair_comm]

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
