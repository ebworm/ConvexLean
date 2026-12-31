import ConvexLean.PolygonChordPlacement

/-! An arbitrary strict chord divides a cell and partitions its directed sides. -/
namespace ConvexLean.PolygonVisibility.PolygonSubdivision

open scoped Topology
open ParentJournal (BoundaryOrder advance)
open PolygonWinding (VertexCycle)

noncomputable section

variable {n k : ℕ} {P : Input n} {R : Set Point}

def mapEdge (f : Fin k → Fin n) (e : DirectedEdge k) : DirectedEdge n := (f e.1, f e.2)

private theorem mapEdge_injective {f : Fin k → Fin n} (hf : Function.Injective f) :
    Function.Injective (mapEdge f) := by
  intro a b h
  exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))

private def relabel (V : VertexCycle k) {f : Fin k → Fin n} (hf : Function.Injective f) : VertexCycle n :=
  ⟨V.labels.map f,V.simple.map hf,by simpa only [List.length_map] using V.length⟩

private theorem relabel_edges (V : VertexCycle k) {f : Fin k → Fin n} (hf : Function.Injective f) :
    (relabel V hf).trace.edges = V.trace.edges.image (mapEdge f) := by
  let nextRank := finRotate V.labels.length
  let nextNew := finRotate (relabel V hf).labels.length
  have hLen : (relabel V hf).labels.length = V.labels.length := List.length_map f
  have hNext (i : Fin (relabel V hf).labels.length) :
      Fin.cast hLen (nextNew i) = nextRank (Fin.cast hLen i) := by
    apply Fin.ext
    change (nextNew i).val = (nextRank (Fin.cast hLen i)).val
    rw [PolygonWinding.rotate_val,PolygonWinding.rotate_val]
    simp only [Fin.val_cast,hLen]
  have hLabel (i : Fin (relabel V hf).labels.length) :
      (relabel V hf).localLabel i = f (V.localLabel (Fin.cast hLen i)) := List.getElem_map _
  ext e
  rw [VertexCycle.trace,ParentJournal.Trace.mem_ofCycle_edges,Finset.mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    let j := Fin.cast hLen i
    have hEdge := V.edge_in_trace (e := (j,nextRank j)) (V.mem_localSideSet.mpr rfl)
    refine ⟨(V.localLabel j,V.localLabel (nextRank j)),hEdge,?_⟩
    change (f (V.localLabel j),f (V.localLabel (nextRank j))) =
      ((relabel V hf).localLabel i,(relabel V hf).localLabel (nextNew i))
    rw [hLabel,hLabel,hNext]
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨i,hi⟩ := (ParentJournal.Trace.mem_ofCycle_edges V.simple _).mp hd
    let j := Fin.cast hLen.symm i
    have hj : Fin.cast hLen j = i := Fin.ext rfl
    refine ⟨j,?_⟩
    change mapEdge f d = ((relabel V hf).localLabel j,(relabel V hf).localLabel (nextNew j))
    rw [hLabel,hLabel,hNext,hj,hi]
    rfl

def Face.cycle (f : Face P) : VertexCycle n := ⟨f.loop.vertices,f.loop.distinct,f.length⟩

def Face.edges (f : Face P) : Finset (DirectedEdge n) := f.cycle.trace.edges

theorem Face.mem_edges (f : Face P) {e : DirectedEdge n} :
    e ∈ f.edges ↔ ∃ i : Fin f.loop.size,
      e = (f.loop.index.get i,f.loop.index.get (f.model.boundary.next i)) := by
  have hNext (i : Fin f.loop.size) : finRotate _ i = f.model.boundary.next i := by
    apply Fin.ext
    rw [PolygonWinding.rotate_val,congrFun f.model.order i]
    rfl
  rw [Face.edges,VertexCycle.trace,ParentJournal.Trace.mem_ofCycle_edges]
  change (∃ i : Fin f.loop.size, e = (f.loop.vertices[i.val],f.loop.vertices[(finRotate _ i).val])) ↔ _
  simp_rw [hNext,← f.loop.index_get]

theorem Face.edges_eq_image (f : Face P) :
    f.edges = f.model.sides.sides.image (mapEdge f.loop.index.get) := by
  ext e
  rw [f.mem_edges,Finset.mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(i,f.model.boundary.next i),f.model.boundary.outgoing i,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    rcases f.model.boundary.incident d.1 d hd (Or.inl rfl) with h | h
    · exact (f.model.sides.distinctEndpoints _ (f.model.boundary.incoming d.1)
        (congrArg Prod.fst h).symm).elim
    · rw [h]
      exact ⟨d.1,rfl⟩

theorem Face.mem_frontier (f : Face P) {z : Point} :
    z ∈ frontier f.region ↔ ∃ e ∈ f.edges, z ∈ closedEdge P e := by
  rw [f.edges_eq_image]
  constructor
  · intro hz
    obtain ⟨e,he,hz'⟩ := f.model.sides.cover z hz
    exact ⟨mapEdge f.loop.index.get e,Finset.mem_image_of_mem _ he,hz'⟩
  · rintro ⟨e,he,hz⟩
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    exact f.model.sides.onFrontier d hd hz

structure FaceCut (f : Face P) (e : DirectedEdge n) (a b : Face P) : Prop where
  union : a.region ∪ b.region = f.region
  disjoint : Disjoint (interior a.region) (interior b.region)
  edges_union : a.edges ∪ b.edges = insert e (insert e.swap f.edges)
  edges_disjoint : Disjoint a.edges b.edges

theorem Face.cut_strict_chord (f : Face P) (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hSubset : f.region ⊆ R) {e : DirectedEdge n} (hNe : e.1 ≠ e.2)
    (hStrict : openEdge P e ⊆ interior f.region) :
    ∃ a b : Face P, FaceCut f e a b := by
  obtain ⟨u,v,hu,hv⟩ := f.labels_of_strict_chord S hGP hSubset hStrict
  have hCoordU : (f.loop.localInput P).pt u = P.pt e.1 := congrArg P.pt hu
  have hCoordV : (f.loop.localInput P).pt v = P.pt e.2 := congrArg P.pt hv
  have hLocal : openEdge (f.loop.localInput P) (u,v) ⊆ interior f.region := by
    simpa only [openEdge,hCoordU,hCoordV] using hStrict
  have hNeLocal : u ≠ v := fun h => hNe (hu.symm.trans ((congrArg f.loop.index.get h).trans hv))
  have notBoundary {p q : Fin f.loop.size}
      (h : openEdge (f.loop.localInput P) (p,q) ⊆ interior f.region) : (p,q) ∉ f.model.sides.sides := by
    intro hEdge
    let z := (1/2 : ℝ) • (f.loop.localInput P).pt p + (1/2 : ℝ) • (f.loop.localInput P).pt q
    have hz : z ∈ openEdge (f.loop.localInput P) (p,q) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    exact Set.disjoint_left.mp disjoint_interior_frontier (h hz)
      (f.model.sides.onFrontier _ hEdge (openSegment_subset_segment ℝ _ _ hz))
  have hReverse : openEdge (f.loop.localInput P) (v,u) ⊆ interior f.region := by
    simpa only [openEdge,openSegment_symm ℝ ((f.loop.localInput P).pt v) ((f.loop.localInput P).pt u)]
      using hLocal
  have hThree := f.length
  let _ : NeZero f.loop.size := ⟨by omega⟩
  let C := BoundaryOrder.ofEnumeration (Equiv.refl (Fin f.loop.size)) (by omega)
  have hNext (i : Fin f.loop.size) : C.next i = f.model.boundary.next i := (congrFun f.model.order i).symm
  obtain ⟨hn,A,B,_,_,_,_,_,hRegions,hParent,⟨cut⟩⟩ :=
    PolygonWinding.normalized_diagonal_regions_with_split f.model.boundary C hNext f.model.left
      f.model.compact f.model.exterior (f.loop.localInput_general P hGP) (hX.comp f.loop.index_injective)
      hNeLocal (notBoundary hLocal) (notBoundary hReverse) hLocal
  let newFace (V : VertexCycle f.loop.size) (hIso : V.trace.Isolated (f.loop.localInput P))
      (hOri : V.trace.Oriented (f.loop.localInput P)) : Face P :=
    let W := relabel V f.loop.index_injective
    ⟨W.toLoop,W.length,V.trace.filled (f.loop.localInput P),f.loop.rebaseChild W.toLoop P V rfl hGP hX hIso hOri⟩
  let a := newFace A hRegions.first_isolated hRegions.first_oriented
  let b := newFace B hRegions.second_isolated hRegions.second_oriented
  have hA : a.edges = A.trace.edges.image (mapEdge f.loop.index.get) := relabel_edges A f.loop.index_injective
  have hB : b.edges = B.trace.edges.image (mapEdge f.loop.index.get) := relabel_edges B f.loop.index_injective
  have hForward : mapEdge f.loop.index.get (u,v) = e := Prod.ext hu hv
  have hBackward : mapEdge f.loop.index.get (v,u) = e.swap := Prod.ext hv hu
  refine ⟨a,b,hRegions.exact_union,hRegions.interiors_disjoint,?_,?_⟩
  · rw [hA,hB,cut.left,cut.right,Finset.image_insert,Finset.image_insert,hForward,hBackward,f.edges_eq_image,
      ← hParent,cut.original,Finset.image_union]
    ext d
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto
  · rw [hA,hB]
    refine Finset.disjoint_left.mpr fun d hL hR => ?_
    obtain ⟨dL,hL,hDL⟩ := Finset.mem_image.mp hL
    obtain ⟨dR,hR,hDR⟩ := Finset.mem_image.mp hR
    have hSame := mapEdge_injective f.loop.index_injective (hDL.trans hDR.symm)
    subst dR
    rw [cut.left] at hL
    rw [cut.right] at hR
    have hF := cut.cut_new.1
    have hB := cut.cut_new.2
    rw [cut.original,Finset.mem_union] at hF hB
    rcases Finset.mem_insert.mp hL with rfl | hL <;> rcases Finset.mem_insert.mp hR with hR | hR
    · exact hNeLocal (congrArg Prod.snd hR)
    · exact hB (Or.inr hR)
    · exact hF (Or.inl (hR ▸ hL))
    · exact Finset.disjoint_left.mp cut.disjoint hL hR

end
end ConvexLean.PolygonVisibility.PolygonSubdivision
