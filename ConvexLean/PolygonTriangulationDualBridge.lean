import ConvexLean.PolygonTriangulationFacePartition
import ConvexLean.PolygonNormalizedFrontiers

/-! Cutting along a shared diagonal removes the only dual adjacency across it. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open scoped Topology
noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

theorem RawTriangles.occurrence_endpoints_ne (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (e : Entry faces) :
    (T.occurrence e).first ≠ (T.occurrence e).second := by
  intro he
  have hTurn := (T.occurrence_turn P e).trans_lt (hClockwise e.face)
  simp [he, orient] at hTurn

theorem RawTriangles.shared_edge_crossing_unique (T : RawTriangles n faces)
    {S : PolygonSides P R} (B : S.CyclicBoundary) (C : BoundaryOrder n)
    (hNext : ∀ v, C.next v = B.next v) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) {e f : Entry faces}
    (hNe : e.face ≠ f.face) (hShared : T.sharedEdge e f) :
    ∃ side : Fin faces → Bool, side e.face ≠ side f.face ∧
      ∀ {g h : Entry faces}, g.face ≠ h.face → T.sharedEdge g h → side g.face ≠ side h.face →
        (g = e ∧ h = f) ∨ (g = f ∧ h = e) := by
  let a := (T.occurrence e).first
  let b := (T.occurrence e).second
  have hAB : a ≠ b := T.occurrence_endpoints_ne hClockwise e
  have hStrict := T.shared_edge_open_subset_interior hClockwise hMesh hCover S.closed hNe hShared
  let z := (1/2 : ℝ) • P.pt a + (1/2 : ℝ) • P.pt b
  have hz : z ∈ openSegment ℝ (P.pt a) (P.pt b) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hZ := openSegment_subset_segment ℝ _ _ hz
  have hOff : z ∉ frontier R := Set.disjoint_left.mp disjoint_interior_frontier (hStrict hz)
  have hNoForward : (a,b) ∉ S.sides := fun he => hOff (S.onFrontier _ he hZ)
  have hNoBack : (b,a) ∉ S.sides := fun he =>
    hOff (S.onFrontier _ he (segment_symm ℝ (P.pt a) (P.pt b) ▸ hZ))
  obtain ⟨A, D, hCut, hFront⟩ := PolygonWinding.normalized_diagonal_regions_frontier B C hNext
    hLeft hCompact hExterior hGP hX hAB hNoForward hNoBack hStrict
  obtain ⟨side, hSides, hA, hD⟩ := T.separate_shared_faces S hClockwise hMesh hCover hNe hShared
    hCut.first_compact.isClosed hCut.second_compact.isClosed hCut.exact_union hCut.interiors_disjoint
    hFront.le hCut.chord_on_both
  refine ⟨side, hSides, ?_⟩
  intro g h hGH hLink hCross
  have hOn : T.faceRegion P g.face ∩ T.faceRegion P h.face ⊆ segment ℝ (P.pt a) (P.pt b) := by
    cases hg : side g.face <;> cases hh : side h.face
    · exact (hCross (hg.trans hh.symm)).elim
    · exact T.opposite_partition_shared_in_portal S hClockwise hMesh hCover hGH hLink
        hCut.interiors_disjoint (fun _ hx => hFront.le (Or.inl hx)) (hA _ hg) (hD _ hh)
    · rw [Set.inter_comm]
      exact T.opposite_partition_shared_in_portal S hClockwise hMesh hCover hGH.symm hLink.symm
        hCut.interiors_disjoint (fun _ hx => hFront.le (Or.inl hx)) (hA _ hh) (hD _ hg)
    · exact (hCross (hg.trans hh.symm)).elim
  rw [T.shared_edge_intersection hClockwise hMesh hGH hLink] at hOn
  have hFirst : (T.occurrence g).first = a ∨ (T.occurrence g).first = b :=
    vertex_or_endpoint hGP hAB (segment_collinear (hOn (left_mem_segment ℝ _ _)))
  have hSecond : (T.occurrence g).second = a ∨ (T.occurrence g).second = b :=
    vertex_or_endpoint hGP hAB (segment_collinear (hOn (right_mem_segment ℝ _ _)))
  have hEG : T.sharedEdge e g := by
    apply (EdgeOccurrence.key_eq_iff _ _).mpr
    have hEnds := T.occurrence_endpoints_ne hClockwise g
    rcases hFirst with hf | hf <;> rcases hSecond with hs | hs
    · exact (hEnds (hf.trans hs.symm)).elim
    · exact Or.inl (Prod.ext hf.symm hs.symm)
    · exact Or.inr (Prod.ext hs.symm hf.symm)
    · exact (hEnds (hf.trans hs.symm)).elim
  have hOnly := T.edge_only_two hMesh (fun he => hNe (congrArg Entry.face he)) hShared
  rcases hOnly g hEG with rfl | rfl <;> rcases hOnly h (hEG.trans hLink) with rfl | rfl
  · exact (hGH rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hGH rfl).elim

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
