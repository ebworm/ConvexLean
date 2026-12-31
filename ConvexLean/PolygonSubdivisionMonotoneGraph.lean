import ConvexLean.PolygonSubdivisionDartGeometry
import ConvexLean.PolygonHalfEdgeMonotoneAssembly

/-! The geometric certificate validates the physical half-edge mesh assembler. -/
namespace ConvexLean.PolygonVisibility.HalfEdge

open PolygonSubdivision

noncomputable section

variable {n m : ℕ} {P : Input n} {R : Set Point} {edges : Edges n m}

private theorem reversed_side_not_in_face {model : LoopRegion P R} (hSize : 3 ≤ n)
    {cuts : List (DirectedEdge n)} {faces : List (Face P)}
    (cert : PolygonSubdivision.Certificate model.sides cuts faces)
    (hStrict : ∀ c ∈ cuts, openEdge P c ⊆ interior R)
    {e : DirectedEdge n} (hExterior : e.swap ∈ model.sides.sides) {f : Face P} (hf : f ∈ faces) :
    e ∉ f.edges := by
  intro he
  rcases (cert.edge_cover e).mp ⟨f,hf,he⟩ with hBoundary | ⟨c,hc,hDir⟩
  · let g := Face.original model hSize
    have hRoot : g.edges = model.sides.sides := Face.original_edges model hSize
    have hForward : e ∈ g.edges := hRoot.symm ▸ hBoundary
    have hReverse : e.swap ∈ g.edges := hRoot.symm ▸ hExterior
    rcases e with ⟨a,b⟩
    exact ParentJournal.Trace.ofCycle_no_reverse g.loop.distinct g.length hForward hReverse
  · have hOpen : openEdge P e ⊆ interior R := by
      rcases hDir with hEq | hEq
      · exact hEq.symm ▸ hStrict c hc
      · rw [hEq]
        simpa only [openEdge,Prod.swap,openSegment_symm ℝ (P.pt c.2) (P.pt c.1)] using hStrict c hc
    let z := (1/2 : ℝ) • P.pt e.1 + (1/2 : ℝ) • P.pt e.2
    have hz : z ∈ openEdge P e := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hSegment : z ∈ closedEdge P e.swap := by
      change z ∈ segment ℝ (P.pt e.2) (P.pt e.1)
      rw [segment_symm]
      exact openSegment_subset_segment ℝ _ _ hz
    exact Set.disjoint_left.mp disjoint_interior_frontier (hOpen hz)
      (model.sides.onFrontier _ hExterior hSegment)

def MonotoneSubdivision.ofGeometric (model : LoopRegion P R) (hSize : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {cuts : List (DirectedEdge n)} {faces : List (Face P)}
    (cert : PolygonSubdivision.Certificate model.sides cuts faces)
    (hStrict : ∀ c ∈ cuts, openEdge P c ⊆ interior R)
    (edges : Edges n m) (hEdges : EdgeGeometry model cuts edges)
    (hInjective : Function.Injective (endpoints edges)) (marker : Dart m)
    (hMarker : (endpoints edges marker).swap ∈ model.sides.sides)
    (hSplit : ∀ v, monotoneVertexKind P model.boundary.next v = .split →
      ∃ dart, source edges dart = v ∧ (P.pt (destination edges dart)).1 < (P.pt v).1)
    (hMerge : ∀ v, monotoneVertexKind P model.boundary.next v = .merge →
      ∃ dart, source edges dart = v ∧ (P.pt v).1 < (P.pt (destination edges dart)).1) :
    MonotoneSubdivision model edges := by
  let encode (item : {f // f ∈ faces}) : InteriorBoundary P edges :=
    InteriorBoundary.ofFace item.val edges hInjective (hEdges.interior_dart_available cert item.property)
  let inside := faces.attach.map encode
  let outside := ExteriorBoundary.ofLoopRegion model edges
    (lt_of_lt_of_le (by decide : 0 < 3) hSize) hInjective hEdges.exterior_dart_available
  have hDart (item : {f // f ∈ faces}) (d : Dart m) :
      d ∈ (encode item).darts ↔ endpoints edges d ∈ item.val.edges :=
    InteriorBoundary.mem_ofFace item.val edges hInjective (hEdges.interior_dart_available cert item.property) d
  have hOutside (d : Dart m) : d ∈ outside.darts ↔ (endpoints edges d).swap ∈ model.sides.sides :=
    ExteriorBoundary.mem_ofLoopRegion _ _ _ _ _ _
  have hHasFace (d : Dart m) (h : ∃ f ∈ faces, endpoints edges d ∈ Face.edges f) :
      ∃ f ∈ inside, d ∈ f.darts := by
    obtain ⟨f,hf,hd⟩ := h
    let item : {f // f ∈ faces} := ⟨f,hf⟩
    exact ⟨encode item,List.mem_map.mpr ⟨item,List.mem_attach _ _,rfl⟩,(hDart item d).mpr hd⟩
  refine {
    faces := inside
    outside := outside
    subset := ?_
    disjoint := ?_
    dart_cover := ?_
    dart_disjoint := ?_
    region_cover := ?_
    exteriorDart := marker
    exterior_mem := (hOutside marker).mpr hMarker
    exterior_separate := ?_
    monotone := ?_ }
  · intro f hf
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp hf
    exact cert.face_subset item.property
  · intro f hf g hg hNe
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
    have hAB : a.val ≠ b.val := fun h => hNe (congrArg encode (Subtype.ext h))
    exact face_interiors_of_ne cert a.property b.property hAB
  · intro d
    let e := endpoints edges d
    rcases (hEdges e).mp (endpoints_adjacent edges d) with h | h | h
    · exact Or.inr (hHasFace d ((cert.edge_cover e).mpr (Or.inl h)))
    · exact Or.inl ((hOutside d).mpr h)
    · exact Or.inr (hHasFace d ((cert.edge_cover e).mpr (Or.inr h)))
  · intro f hf g hg hNe d hd hgD
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
    have hAB : a.val ≠ b.val := fun h => hNe (congrArg encode (Subtype.ext h))
    exact Finset.disjoint_left.mp (face_edges_of_ne cert a.property b.property hAB)
      ((hDart a d).mp hd) ((hDart b d).mp hgD)
  · intro x hx
    obtain ⟨f,hf,hxF⟩ := Set.mem_iUnion₂.mp (cert.cover.symm ▸ hx)
    let item : {f // f ∈ faces} := ⟨f,hf⟩
    exact ⟨encode item,List.mem_map.mpr ⟨item,List.mem_attach _ _,rfl⟩,hxF⟩
  · intro f hf hd
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp hf
    exact reversed_side_not_in_face hSize cert hStrict hMarker item.property ((hDart item marker).mp hd)
  · intro f hf
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp hf
    let g := item.val
    let labels : Fin g.loop.size ↪ Fin n := ⟨g.loop.index.get,g.loop.index_injective⟩
    exact ⟨g.length,subdivision_child_has_no_split_merge model.sides model.boundary model.left
      g.model.sides g.model.boundary g.model.left labels (fun _ => rfl) hGP hX (cert.face_subset item.property)
      edges (hEdges.dart_avoids_face cert hX item.property) hSplit hMerge⟩

end
end ConvexLean.PolygonVisibility.HalfEdge
