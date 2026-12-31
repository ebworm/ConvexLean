import ConvexLean.PolygonDiagonalSplit
import ConvexLean.PolygonCutCycles
import ConvexLean.PolygonTriangulationLoop

/-! A filled child trace gives a boundary certificate on its compact
loop-local vertex coordinates. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ}

def VertexCycle.toLoop (V : VertexCycle n) : PolygonLoop n :=
  ⟨V.labels,V.simple⟩

abbrev VertexCycle.localLabel (V : VertexCycle n) (i : Fin V.labels.length) : Fin n :=
  V.labels[i.val]

def VertexCycle.localSideSet (V : VertexCycle n) : Finset (Fin V.labels.length × Fin V.labels.length) :=
  Finset.univ.image fun i : Fin V.labels.length => (i,finRotate V.labels.length i)

theorem VertexCycle.mem_localSideSet (V : VertexCycle n) {e : Fin V.labels.length × Fin V.labels.length} :
    e ∈ V.localSideSet ↔ e.2 = finRotate V.labels.length e.1 := by
  simp only [localSideSet,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    rfl
  · intro he
    exact ⟨e.1,Prod.ext rfl he.symm⟩

theorem VertexCycle.edge_in_trace (V : VertexCycle n) {e : Fin V.labels.length × Fin V.labels.length}
    (he : e ∈ V.localSideSet) : (V.localLabel e.1,V.localLabel e.2) ∈ V.trace.edges := by
  apply (ParentJournal.Trace.mem_ofCycle_edges V.simple _).mpr
  exact ⟨e.1,Prod.ext rfl (congrArg V.localLabel ((V.mem_localSideSet).mp he))⟩

theorem VertexCycle.trace_edge_lifts_local (V : VertexCycle n) {e : Fin n × Fin n}
    (he : e ∈ V.trace.edges) :
    ∃ f ∈ V.localSideSet, e = (V.localLabel f.1,V.localLabel f.2) := by
  obtain ⟨i,hi⟩ := (ParentJournal.Trace.mem_ofCycle_edges V.simple _).mp he
  exact ⟨(i,finRotate _ i),V.mem_localSideSet.mpr rfl,hi⟩

theorem VertexCycle.localLabel_injective (V : VertexCycle n) : Function.Injective V.localLabel := by
  intro i j h
  exact Fin.ext (V.simple.eq_of_getElem_eq i.isLt j.isLt h)

theorem VertexCycle.local_pt (V : VertexCycle n) (P : Input n) (i : Fin V.toLoop.size) :
    (V.toLoop.localInput P).pt i = P.pt (V.localLabel i) := by
  change P.pt (V.toLoop.index.get i) = _
  rw [V.toLoop.index_get]
  rfl

theorem VertexCycle.local_abscissa_injective (V : VertexCycle n) (P : Input n)
    (hX : Function.Injective fun i => (P.pt i).1) :
    Function.Injective fun i => ((V.toLoop.localInput P).pt i).1 := by
  intro i j h
  simp only [V.local_pt] at h
  exact V.localLabel_injective (hX h)

def VertexCycle.polygonSides (V : VertexCycle n) (P : Input n)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : V.trace.Isolated P) (hOri : V.trace.Oriented P) :
    PolygonSides (V.toLoop.localInput P) (V.trace.filled P) where
  sides := V.localSideSet
  closed := V.trace.filled_closed hX
  vertices := by
    intro i
    rw [V.trace.frontier_filled_eq_support hX hIso hOri,V.local_pt]
    let e : Fin V.labels.length × Fin V.labels.length := (i,finRotate _ i)
    exact ⟨_,V.edge_in_trace (e := e) (V.mem_localSideSet.mpr rfl),left_mem_segment ℝ _ _⟩
  distinctEndpoints := by
    intro e he h
    exact V.trace.distinct _ (V.edge_in_trace he) (congrArg V.localLabel h)
  onFrontier := by
    intro e he z hz
    rw [V.trace.frontier_filled_eq_support hX hIso hOri]
    simp only [V.local_pt] at hz
    exact ⟨_,V.edge_in_trace he,hz⟩
  cover := by
    intro z hz
    rw [V.trace.frontier_filled_eq_support hX hIso hOri] at hz
    obtain ⟨e,he,hSeg⟩ := hz
    obtain ⟨f,hf,rfl⟩ := V.trace_edge_lifts_local he
    exact ⟨f,hf,by simpa only [V.local_pt] using hSeg⟩
  uniqueSide := by
    intro e he f hf z hNonvertex hz hz'
    have hzOpen := mem_openSegment_of_ne_left_right (hNonvertex e.1).symm (hNonvertex e.2).symm hz
    simp only [V.local_pt] at hzOpen hz'
    by_contra hDiff
    apply hIso (V.localLabel e.1,V.localLabel e.2) (V.edge_in_trace he) z hzOpen
      (V.localLabel f.1,V.localLabel f.2) (V.edge_in_trace hf) _ hz'
    intro hEq
    exact hDiff (Prod.ext (V.localLabel_injective (congrArg Prod.fst hEq)).symm
      (V.localLabel_injective (congrArg Prod.snd hEq)).symm)

theorem VertexCycle.polygonSides_left (V : VertexCycle n) (P : Input n)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : V.trace.Isolated P) (hOri : V.trace.Oriented P) :
    (V.polygonSides P hX hIso hOri).LeftNeighborhood := by
  intro e he z hz
  simp only [V.local_pt] at hz ⊢
  exact V.trace.filled_left_neighborhood hIso hOri (V.edge_in_trace he) hz

def VertexCycle.polygonBoundary (V : VertexCycle n) (P : Input n)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : V.trace.Isolated P) (hOri : V.trace.Oriented P) :
    (V.polygonSides P hX hIso hOri).CyclicBoundary where
  next := finRotate V.labels.length
  outgoing := fun _ => V.mem_localSideSet.mpr rfl
  incoming := fun i => V.mem_localSideSet.mpr ((finRotate V.labels.length).apply_symm_apply i).symm
  distinctNeighbors := by
    intro i hi
    let j := finRotate V.labels.length i
    have hReturn : finRotate V.labels.length j = i :=
      (congrArg (finRotate V.labels.length) hi).symm.trans ((finRotate V.labels.length).apply_symm_apply i)
    have hFirst := V.edge_in_trace (e := (i,j)) (V.mem_localSideSet.mpr rfl)
    have hSecond := V.edge_in_trace (e := (j,i)) (V.mem_localSideSet.mpr hReturn.symm)
    exact ParentJournal.Trace.ofCycle_no_reverse V.simple V.length hFirst hSecond
  incident := by
    intro i e he hEnd
    have h := V.mem_localSideSet.mp he
    rcases hEnd with hI | hI
    · exact Or.inr (Prod.ext hI (h.trans (congrArg (finRotate V.labels.length) hI)))
    · have heq := (finRotate V.labels.length).injective (h.symm.trans (hI.trans ((finRotate V.labels.length).apply_symm_apply i).symm))
      exact Or.inl (Prod.ext heq hI)

end

end ConvexLean.PolygonVisibility.PolygonWinding
