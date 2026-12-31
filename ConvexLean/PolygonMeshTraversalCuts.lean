import ConvexLean.PolygonMeshPortalGeometry
import ConvexLean.PolygonFunnelNeighborSlots

/-! The face sets visited from a directory entry are its directed dual components. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

structure MeshTraversalCuts (T : RawTriangles n faces) where
  cut : ∀ (e f : Entry faces), (buildLinks T).get e.address = some f → DirectedDualCut T.dualAdjacent f.face e.face

namespace MeshTraversalCuts

variable {T : RawTriangles n faces}

def ofPolygon (T : RawTriangles n faces) {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ v, C.next v = B.next v) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) : MeshTraversalCuts T where
  cut e f hLink := by
    obtain ⟨hApart, hShared⟩ := (T.conforming_buildLinks_get hMesh e f).mp hLink
    have hNe : e.face ≠ f.face := fun he => hApart (T.same_face_shared_eq hMesh he hShared).symm
    exact Classical.choice (T.directed_dual_cut_exists B C hNext hLeft hCompact hExterior
      hGP hX hClockwise hMesh hCover hNe.symm hShared.symm)

theorem link_adjacent (hMesh : T.Conforming P) {e f : Entry faces} (h : (buildLinks T).get e.address = some f) :
    T.dualAdjacent e.face f.face :=
  (T.dualAdjacent_iff_buildLinks hMesh).mpr ⟨e.incoming, f.incoming, h⟩

private def sideFrom (D : MeshTraversalCuts T) (e : Entry faces) :
    (link : Option (Entry faces)) → (buildLinks T).get e.address = link → Fin faces → Bool
  | none, _ => fun _ => true
  | some f, h => (D.cut e f h).side

def side (D : MeshTraversalCuts T) (e : Entry faces) : Fin faces → Bool :=
  D.sideFrom e ((buildLinks T).get e.address) rfl

private theorem side_eq_from (D : MeshTraversalCuts T) (e : Entry faces)
    (link : Option (Entry faces)) (h : (buildLinks T).get e.address = link) : D.side e = D.sideFrom e link h := by
  subst link
  rfl

theorem side_none (D : MeshTraversalCuts T) {e : Entry faces} (h : (buildLinks T).get e.address = none) :
    D.side e = fun _ => true := D.side_eq_from e none h

theorem side_some (D : MeshTraversalCuts T) {e f : Entry faces} (h : (buildLinks T).get e.address = some f) :
    D.side e = (D.cut e f h).side := D.side_eq_from e (some f) h

def faceSet (D : MeshTraversalCuts T) : Option (Entry faces) → Finset (Fin faces)
  | none => ∅
  | some e => Finset.univ.filter fun i => D.side e i = true

theorem mem_faceSet (D : MeshTraversalCuts T) {e : Entry faces} {i : Fin faces} :
    i ∈ D.faceSet (some e) ↔ D.side e i = true := by simp [faceSet]

theorem entry_mem_faceSet (D : MeshTraversalCuts T) (e : Entry faces) : e.face ∈ D.faceSet (some e) := by
  rw [mem_faceSet]
  cases h : (buildLinks T).get e.address with
  | none => rw [D.side_none h]
  | some f => rw [D.side_some h]; exact (D.cut e f h).target_far

theorem faceSet_of_boundary (D : MeshTraversalCuts T) {e : Entry faces}
    (h : (buildLinks T).get e.address = none) : D.faceSet (some e) = Finset.univ := by
  simp [faceSet, D.side_none h]

theorem crossing_face_intersection (D : MeshTraversalCuts T)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e : Entry faces} {i j : Fin faces} (hAdj : T.dualAdjacent i j)
    (hi : i ∈ D.faceSet (some e)) (hj : j ∉ D.faceSet (some e)) :
    T.faceRegion P i ∩ T.faceRegion P j ⊆
      segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) := by
  cases hl : (buildLinks T).get e.address with
  | none => exact (hj (D.faceSet_of_boundary hl ▸ Finset.mem_univ j)).elim
  | some f =>
    let C := D.cut e f hl
    have he : C.side i = true := D.side_some hl ▸ (D.mem_faceSet.mp hi)
    have hd : C.side i ≠ C.side j := fun h => hj (D.mem_faceSet.mpr ((D.side_some hl).symm ▸ (h.symm.trans he)))
    have hCommon := T.shared_edge_intersection hClockwise hMesh (link_adjacent hMesh hl).1
      ((T.conforming_buildLinks_get hMesh e f).mp hl).2
    rcases C.crossing i j hAdj hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Set.inter_comm, hCommon]
    · rw [hCommon]

end MeshTraversalCuts

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
