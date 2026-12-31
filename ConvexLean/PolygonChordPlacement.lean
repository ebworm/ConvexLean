import ConvexLean.PolygonCutChildModels

/-! A strict chord that avoids the existing cuts belongs to one cell. -/
namespace ConvexLean.PolygonVisibility.PolygonSubdivision

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

abbrev DirectedEdge (n : ℕ) := Fin n × Fin n

def openEdge (P : Input n) (e : DirectedEdge n) : Set Point :=
  openSegment ℝ (P.pt e.1) (P.pt e.2)

def closedEdge (P : Input n) (e : DirectedEdge n) : Set Point :=
  segment ℝ (P.pt e.1) (P.pt e.2)

structure Face (P : Input n) where
  loop : PolygonLoop n
  length : 3 ≤ loop.size
  region : Set Point
  model : LoopRegion (loop.localInput P) region

private theorem preconnected_locates_interior {s : Set Point} (hs : IsPreconnected s)
    (hNonempty : s.Nonempty) (faces : List (Face P))
    (hPairwise : faces.Pairwise fun a b => Disjoint (interior a.region) (interior b.region))
    (hInside : ∀ z ∈ s, ∃ f ∈ faces, z ∈ interior f.region) :
    ∃ f ∈ faces, s ⊆ interior f.region := by
  induction faces with
  | nil =>
    obtain ⟨z,hz⟩ := hNonempty
    obtain ⟨_,hf,_⟩ := hInside z hz
    simp at hf
  | cons f rest ih =>
    obtain ⟨hDis,hRest⟩ := List.pairwise_cons.mp hPairwise
    let restInterior := ⋃ g ∈ rest, interior (Face.region g)
    have hOpen : IsOpen restInterior := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
    have hDisjoint : Disjoint (interior f.region) restInterior := by
      refine Set.disjoint_left.mpr fun z hz hOther => ?_
      obtain ⟨g,hg,hz'⟩ := Set.mem_iUnion₂.mp hOther
      exact Set.disjoint_left.mp (hDis g hg) hz hz'
    have hCover : s ⊆ interior f.region ∪ restInterior := by
      intro z hz
      obtain ⟨g,hg,hZ⟩ := hInside z hz
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inl hZ
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨g,hg,hZ⟩)
    rcases hs.subset_or_subset isOpen_interior hOpen hDisjoint hCover with h | h
    · exact ⟨f,List.mem_cons_self,h⟩
    · have hInsideRest (z : Point) (hz : z ∈ s) : ∃ g ∈ rest, z ∈ interior g.region := by
        obtain ⟨g,hg,hz'⟩ := Set.mem_iUnion₂.mp (h hz)
        exact ⟨g,hg,hz'⟩
      obtain ⟨g,hg,hSub⟩ := ih hRest hInsideRest
      exact ⟨g,List.mem_cons_of_mem _ hg,hSub⟩

theorem face_of_strict_disjoint_chord (hGP : Projection.GeneralPosition P)
    (faces : List (Face P)) (cuts : List (DirectedEdge n)) {e : DirectedEdge n}
    (hNe : e.1 ≠ e.2) (hStrict : openEdge P e ⊆ interior R)
    (hNoCross : ∀ d ∈ cuts, Disjoint (openEdge P e) (openEdge P d))
    (hCover : (⋃ f ∈ faces, Face.region f) = R)
    (hPairwise : faces.Pairwise fun a b => Disjoint (interior a.region) (interior b.region))
    (hFrontiers : ∀ f ∈ faces, frontier f.region ⊆ frontier R ∪ ⋃ d ∈ cuts, closedEdge P d) :
    ∃ f ∈ faces, openEdge P e ⊆ interior f.region := by
  have hConnected : IsPreconnected (openEdge P e) := (convex_openSegment (𝕜 := ℝ) _ _).isPreconnected
  have hNonempty : (openEdge P e).Nonempty := by
    refine ⟨(1/2 : ℝ) • P.pt e.1 + (1/2 : ℝ) • P.pt e.2, ?_⟩
    exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  refine preconnected_locates_interior hConnected hNonempty faces hPairwise fun z hz => ?_
  have hzR := hStrict hz
  obtain ⟨f,hf,hzRegion⟩ := Set.mem_iUnion₂.mp (hCover.symm ▸ interior_subset hzR)
  refine ⟨f,hf,(mem_interior_iff_notMem_frontier hzRegion).mpr fun hzF => ?_⟩
  rcases hFrontiers f hf hzF with hzOuter | hzCut
  · exact Set.disjoint_left.mp disjoint_interior_frontier hzR hzOuter
  · obtain ⟨d,hd,hzD⟩ := Set.mem_iUnion₂.mp hzCut
    have hVertex := VisibilityTest.openSegment_nonvertex hGP hNe hz
    exact Set.disjoint_left.mp (hNoCross d hd) hz
      (mem_openSegment_of_ne_left_right (hVertex d.1).symm (hVertex d.2).symm hzD)

theorem Face.label_of_vertex_on_frontier (f : Face P) (hGP : Projection.GeneralPosition P)
    {a : Fin n} (ha : P.pt a ∈ frontier f.region) : ∃ i, f.loop.index.get i = a := by
  obtain ⟨e,he,haOn⟩ := f.model.sides.cover (P.pt a) ha
  let u := f.loop.index.get e.1
  let v := f.loop.index.get e.2
  change P.pt a ∈ segment ℝ (P.pt u) (P.pt v) at haOn
  by_cases hU : u = a
  · exact ⟨e.1,hU⟩
  by_cases hV : v = a
  · exact ⟨e.2,hV⟩
  have hNe : u ≠ v := fun h => f.model.sides.distinctEndpoints e he (f.loop.index_injective h)
  have hU' : P.pt u ≠ P.pt a := fun h => hU (P.distinct h)
  have hV' : P.pt v ≠ P.pt a := fun h => hV (P.distinct h)
  have hOpen := mem_openSegment_of_ne_left_right hU' hV' haOn
  exact (VisibilityTest.openSegment_nonvertex hGP hNe hOpen a rfl).elim

theorem Face.labels_of_strict_chord (f : Face P) (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) (hSubset : f.region ⊆ R) {e : DirectedEdge n}
    (hStrict : openEdge P e ⊆ interior f.region) :
    ∃ a b, f.loop.index.get a = e.1 ∧ f.loop.index.get b = e.2 := by
  have hChord : closedEdge P e ⊆ f.region :=
    segment_subset_closure_openSegment.trans
      (closure_minimal (hStrict.trans interior_subset) f.model.sides.closed)
  have onFrontier (a : Fin n) (ha : P.pt a ∈ closedEdge P e) : P.pt a ∈ frontier f.region :=
    (mem_frontier_iff_notMem_interior (hChord ha)).mpr fun h =>
      Set.disjoint_left.mp disjoint_interior_frontier (interior_mono hSubset h) (S.vertices a)
  obtain ⟨a,ha⟩ := f.label_of_vertex_on_frontier hGP (onFrontier _ (left_mem_segment ℝ _ _))
  obtain ⟨b,hb⟩ := f.label_of_vertex_on_frontier hGP (onFrontier _ (right_mem_segment ℝ _ _))
  exact ⟨a,b,ha,hb⟩

end
end ConvexLean.PolygonVisibility.PolygonSubdivision
