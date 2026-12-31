import ConvexLean.PolygonTraceCut
import ConvexLean.PolygonShear

/-! Geometric certification of a strict diagonal and its two directed
boundary cycles. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem Trace.isolated_of_polygon_with_chord (S : PolygonSides P R) (K : Trace n)
    (hGP : Projection.GeneralPosition P) {a b : Fin n}
    (hStrict : openSegment ℝ (P.pt a) (P.pt b) ⊆ interior R)
    (hEdges : ∀ e ∈ K.edges, e ∈ S.sides ∨ e = (a,b)) : K.Isolated P := by
  intro e he z hz f hf hNe hzOn
  have hVertex := VisibilityTest.openSegment_nonvertex hGP (K.distinct e he) hz
  rcases hEdges e he with hESide | rfl
  · rcases hEdges f hf with hFSide | rfl
    · exact hNe (S.uniqueSide f hFSide e hESide z hVertex hzOn (openSegment_subset_segment ℝ _ _ hz))
    · have hFront := S.onFrontier e hESide (openSegment_subset_segment ℝ _ _ hz)
      have hInside := hStrict (mem_openSegment_of_ne_left_right (hVertex a).symm (hVertex b).symm hzOn)
      exact (mem_frontier_iff_notMem_interior (interior_subset hInside)).mp hFront hInside
  · have hInside := hStrict hz
    rcases hEdges f hf with hFSide | rfl
    · exact (mem_frontier_iff_notMem_interior (interior_subset hInside)).mp (S.onFrontier f hFSide hzOn) hInside
    · exact hNe rfl

theorem Trace.support_subset_of_polygon_with_chord (S : PolygonSides P R) (K : Trace n)
    {a b : Fin n} (hChord : segment ℝ (P.pt a) (P.pt b) ⊆ R)
    (hEdges : ∀ e ∈ K.edges, e ∈ S.sides ∨ e = (a,b)) : K.support P ⊆ R := by
  rintro z ⟨e,he,hSeg⟩
  rcases hEdges e he with hSide | rfl
  · have hFront : frontier R ⊆ R := by
      simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
    exact hFront (S.onFrontier e hSide hSeg)
  · exact hChord hSeg

structure DiagonalRegions (P : Input n) (R : Set Point) (L M : Trace n) (a b : Fin n) : Prop where
  first_isolated : L.Isolated P
  second_isolated : M.Isolated P
  first_oriented : L.Oriented P
  second_oriented : M.Oriented P
  first_compact : IsCompact (L.filled P)
  second_compact : IsCompact (M.filled P)
  first_frontier : frontier (L.filled P) = L.support P
  second_frontier : frontier (M.filled P) = M.support P
  exact_union : L.filled P ∪ M.filled P = R
  interiors_disjoint : Disjoint (interior (L.filled P)) (interior (M.filled P))
  chord_on_both : segment ℝ (P.pt a) (P.pt b) ⊆ frontier (L.filled P) ∩ frontier (M.filled P)

theorem Trace.Split.diagonal_regions {K L M : Trace n} {a b : Fin n} (D : K.Split L M a b)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hEdges : K.edges = S.sides)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNe : a ≠ b) (hStrict : openSegment ℝ (P.pt a) (P.pt b) ⊆ interior R)
    {original first second : List (Fin n)}
    (hOriginal : original.Nodup) (hFirst : first.Nodup) (hSecond : second.Nodup)
    (hn : 3 ≤ original.length) (hl : 3 ≤ first.length) (hm : 3 ≤ second.length)
    (hK : K = ParentJournal.Trace.ofCycle original hOriginal ((by decide : 2 ≤ 3).trans hn))
    (hL : L = ParentJournal.Trace.ofCycle first hFirst ((by decide : 2 ≤ 3).trans hl))
    (hM : M = ParentJournal.Trace.ofCycle second hSecond ((by decide : 2 ≤ 3).trans hm))
    (hSomeFirst : D.first.Nonempty) (hSomeSecond : D.second.Nonempty) : DiagonalRegions P R L M a b := by
  have hFar := S.farLeft_of_compact hCompact
  have hKIn : K.support P ⊆ R := by
    rw [K.support_eq_polygon_frontier S hEdges]
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hChord : segment ℝ (P.pt a) (P.pt b) ⊆ R :=
    segment_subset_closure_openSegment.trans (closure_minimal (hStrict.trans interior_subset) S.closed)
  have hChordRev : segment ℝ (P.pt b) (P.pt a) ⊆ R := by rwa [segment_symm]
  have hStrictRev : openSegment ℝ (P.pt b) (P.pt a) ⊆ interior R := by rwa [openSegment_symm]
  have hLSource (e : Fin n × Fin n) (he : e ∈ L.edges) : e ∈ S.sides ∨ e = (b,a) := by
    rw [D.left,Finset.mem_insert] at he
    exact he.symm.imp (fun h => hEdges ▸ D.original.symm ▸ Finset.mem_union_left _ h) id
  have hMSource (e : Fin n × Fin n) (he : e ∈ M.edges) : e ∈ S.sides ∨ e = (a,b) := by
    rw [D.right,Finset.mem_insert] at he
    exact he.symm.imp (fun h => hEdges ▸ D.original.symm ▸ Finset.mem_union_right _ h) id
  have hKI := K.isolated_of_polygon S hGP (fun _ he => hEdges ▸ he)
  have hLI := L.isolated_of_polygon_with_chord S hGP hStrictRev hLSource
  have hMI := M.isolated_of_polygon_with_chord S hGP hStrict hMSource
  have hLIn := L.support_subset_of_polygon_with_chord S hChordRev hLSource
  have hMIn := M.support_subset_of_polygon_with_chord S hChord hMSource
  obtain ⟨leftEdge,hLeftEdge⟩ := hSomeFirst
  obtain ⟨rightEdge,hRightEdge⟩ := hSomeSecond
  have hKLeft : leftEdge ∈ K.edges := D.original.symm ▸ Finset.mem_union_left _ hLeftEdge
  have hKRight : rightEdge ∈ K.edges := D.original.symm ▸ Finset.mem_union_right _ hRightEdge
  have hEdgeL : leftEdge ∈ L.edges := D.left.symm ▸ Finset.mem_insert_of_mem hLeftEdge
  have hEdgeM : rightEdge ∈ M.edges := D.right.symm ▸ Finset.mem_insert_of_mem hRightEdge
  have hKO := K.oriented_of_parent_side hOriginal hn S hLeft hK hGP hX hKI hKIn hExterior hFar hKLeft (hEdges ▸ hKLeft)
  have hLO := L.oriented_of_parent_side hFirst hl S hLeft hL hGP hX hLI hLIn hExterior hFar hEdgeL (hEdges ▸ hKLeft)
  have hMO := M.oriented_of_parent_side hSecond hm S hLeft hM hGP hX hMI hMIn hExterior hFar hEdgeM (hEdges ▸ hKRight)
  have hLF := L.frontier_filled_eq_support hX hLI hLO
  have hMF := M.frontier_filled_eq_support hX hMI hMO
  have hKF := K.filled_eq_polygon S hLeft hX hEdges hKO hCompact hExterior hFar
  refine ⟨hLI,hMI,hLO,hMO,L.filled_compact hX,M.filled_compact hX,hLF,hMF,
    D.filled_union hX hNe hKF hChord hExterior hFar,D.disjoint_filled_interiors hX hNe hKO hLO hMO hLI hMI,?_⟩
  rw [hLF,hMF]
  exact D.chord_in_both

end

end ConvexLean.PolygonVisibility.PolygonWinding
