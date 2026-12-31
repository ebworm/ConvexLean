import ConvexLean.PolygonSubdivisionDartRows
import ConvexLean.PolygonSubdivisionExtrema

namespace ConvexLean.PolygonVisibility.HalfEdge

open PolygonSubdivision
open scoped Topology

noncomputable section

variable {n m : ℕ} {P : Input n} {R : Set Point} {edges : Edges n m}

private theorem pairwise_disjoint_of_mem {α β : Type*} [PartialOrder β] [OrderBot β]
    {l : List α} {s : α → β} (hPair : l.Pairwise fun a b => Disjoint (s a) (s b))
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hNe : a ≠ b) : Disjoint (s a) (s b) := by
  obtain ⟨i,hi,ha'⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,hb'⟩ := List.mem_iff_getElem.mp hb
  have hIndex : i ≠ j := by
    intro he
    subst j
    exact hNe (ha'.symm.trans hb')
  rcases lt_or_gt_of_ne hIndex with hij | hji
  · rw [← ha',← hb']
    exact List.pairwise_iff_getElem.mp hPair i j hi hj hij
  · rw [← ha',← hb']
    exact (List.pairwise_iff_getElem.mp hPair j i hj hi hji).symm

theorem face_interiors_of_ne {S : PolygonSides P R} {cuts : List (DirectedEdge n)} {faces : List (Face P)}
    (cert : PolygonSubdivision.Certificate S cuts faces) {f g : Face P} (hf : f ∈ faces) (hg : g ∈ faces)
    (hNe : f ≠ g) : Disjoint (interior f.region) (interior g.region) :=
  pairwise_disjoint_of_mem cert.interiors hf hg hNe

theorem face_edges_of_ne {S : PolygonSides P R} {cuts : List (DirectedEdge n)} {faces : List (Face P)}
    (cert : PolygonSubdivision.Certificate S cuts faces) {f g : Face P} (hf : f ∈ faces) (hg : g ∈ faces)
    (hNe : f ≠ g) : Disjoint f.edges g.edges :=
  pairwise_disjoint_of_mem cert.edges hf hg hNe

theorem face_frontier_off_interior {S : PolygonSides P R} {cuts : List (DirectedEdge n)}
    {faces : List (Face P)} (cert : PolygonSubdivision.Certificate S cuts faces)
    (hX : Function.Injective fun i => (P.pt i).1) {f g : Face P} (hf : f ∈ faces) (hg : g ∈ faces) :
    Disjoint (frontier g.region) (interior f.region) := by
  by_cases hEq : f = g
  · subst g
    exact disjoint_interior_frontier.symm
  refine Set.disjoint_left.mpr fun z hzF hzInterior => ?_
  have hReg := MonotoneTriangulation.polygon_regular_closed g.model.sides g.model.left
    (hX.comp g.loop.index_injective)
  have hzG : z ∈ closure (interior g.region) := by
    rw [hReg,← g.model.sides.closed.closure_eq]
    exact frontier_subset_closure hzF
  obtain ⟨x,hx,hxG⟩ := mem_closure_iff_nhds.mp hzG _ (isOpen_interior.mem_nhds hzInterior)
  exact Set.disjoint_left.mp (face_interiors_of_ne cert hf hg hEq) hx hxG

def EdgeGeometry (model : LoopRegion P R) (cuts : List (DirectedEdge n)) (edges : Edges n m) : Prop :=
  ∀ e : DirectedEdge n, EdgeBetween edges e.1 e.2 ↔
    e ∈ model.sides.sides ∨ e.swap ∈ model.sides.sides ∨ ∃ c ∈ cuts, e = c ∨ e = c.swap

theorem EdgeGeometry.interior_dart_available {model : LoopRegion P R}
    {cuts : List (DirectedEdge n)} {faces : List (Face P)}
    (hEdges : EdgeGeometry model cuts edges) (cert : PolygonSubdivision.Certificate model.sides cuts faces)
    {f : Face P} (hf : f ∈ faces) (e : DirectedEdge n) (he : e ∈ f.edges) : ∃ d, endpoints edges d = e := by
  apply (has_dart_iff_edge_between edges e).mpr
  apply (hEdges e).mpr
  rcases (cert.edge_cover e).mp ⟨f,hf,he⟩ with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem EdgeGeometry.exterior_dart_available {model : LoopRegion P R} {cuts : List (DirectedEdge n)}
    (hEdges : EdgeGeometry model cuts edges) (e : DirectedEdge n) (he : e ∈ model.sides.sides) :
    ∃ d, endpoints edges d = e.swap :=
  (has_dart_iff_edge_between edges e.swap).mpr ((hEdges e.swap).mpr (Or.inr (Or.inl (by simpa using he))))

theorem EdgeGeometry.dart_avoids_face {model : LoopRegion P R}
    {cuts : List (DirectedEdge n)} {faces : List (Face P)}
    (hEdges : EdgeGeometry model cuts edges) (cert : PolygonSubdivision.Certificate model.sides cuts faces)
    (hX : Function.Injective fun i => (P.pt i).1) {f : Face P} (hf : f ∈ faces) (d : Dart m) :
    Disjoint (openEdge P (endpoints edges d)) (interior f.region) := by
  let e := endpoints edges d
  refine Set.disjoint_left.mpr fun z hz hzF => ?_
  have hzSeg : z ∈ closedEdge P e := openSegment_subset_segment ℝ _ _ hz
  have noInside {g} (hg : g ∈ faces) (he : e ∈ g.edges) : False :=
    Set.disjoint_left.mp (face_frontier_off_interior cert hX hf hg) (g.mem_frontier.mpr ⟨e,he,hzSeg⟩) hzF
  rcases (hEdges e).mp (endpoints_adjacent edges d) with h | h | h
  · obtain ⟨g,hg,he⟩ := (cert.edge_cover e).mpr (Or.inl h)
    exact noInside hg he
  · have hzSwap : z ∈ closedEdge P e.swap := by
      change z ∈ segment ℝ (P.pt e.2) (P.pt e.1)
      rwa [segment_symm]
    exact Set.disjoint_left.mp disjoint_interior_frontier (interior_mono (cert.face_subset hf) hzF)
      (model.sides.onFrontier _ h hzSwap)
  · obtain ⟨g,hg,he⟩ := (cert.edge_cover e).mpr (Or.inr h)
    exact noInside hg he

end
end ConvexLean.PolygonVisibility.HalfEdge
