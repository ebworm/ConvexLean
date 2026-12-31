import ConvexLean.PolygonFunnelWindingPropagation

/-! Isolating the individual edges and corners of a geodesic funnel trace. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem endpoints_not_both_collinear (hGP : Projection.GeneralPosition P)
    {a b c d : Fin n} (hAB : a ≠ b) (hCD : c ≠ d)
    (hDiff : (c,d) ≠ (a,b)) (hRev : (c,d) ≠ (b,a)) :
    ¬ (orient (P.pt a) (P.pt b) (P.pt c) = 0 ∧ orient (P.pt a) (P.pt b) (P.pt d) = 0) := by
  intro hZero
  rcases vertex_or_endpoint hGP hAB hZero.1 with hc | hc <;>
    rcases vertex_or_endpoint hGP hAB hZero.2 with hd | hd
  · exact hCD (hc.trans hd.symm)
  · exact hDiff (Prod.ext hc hd)
  · exact hRev (Prod.ext hc hd)
  · exact hCD (hc.trans hd.symm)

/-- An open contact between different nonreversed edges of a trace is a
proper crossing in general position. -/
theorem Trace.cross_at_open_edge_contact (K : Trace n) (hGP : Projection.GeneralPosition P)
    {e f : Fin n × Fin n} (he : e ∈ K.edges) (hf : f ∈ K.edges)
    (hDiff : f ≠ e) (hRev : f ≠ (e.2,e.1)) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2))
    (hOn : z ∈ segment ℝ (P.pt f.1) (P.pt f.2)) :
    VisibilityTest.Crosses (P.pt e.1) (P.pt e.2) (P.pt f.1) (P.pt f.2) := by
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  have hAB : a ≠ b := K.distinct _ he
  have hCD : c ≠ d := K.distinct _ hf
  have hNonvertex := VisibilityTest.openSegment_nonvertex hGP hAB hz
  have hProper := mem_openSegment_of_ne_left_right (hNonvertex c).symm (hNonvertex d).symm hOn
  exact VisibilityTest.crosses_of_intersection hz hProper
    (endpoints_not_both_collinear hGP hAB hCD hDiff hRev)
    (endpoints_not_both_collinear hGP hCD hAB hDiff.symm (fun h =>
      hRev (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm)))

/-- At a vertex of a directed trace in general position, a small ball can
meet only its incoming and outgoing edges. -/
theorem Trace.corner_ball_avoids_other_edges (K : Trace n)
    (hGP : Projection.GeneralPosition P) {a v b : Fin n}
    (hIn : (a,v) ∈ K.edges) (hOut : (v,b) ∈ K.edges) :
    ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball (P.pt v) r, x ∈ K.support P →
      x ∈ segment ℝ (P.pt a) (P.pt v) ∪ segment ℝ (P.pt v) (P.pt b) := by
  obtain ⟨a',b',ha,hb,hInc⟩ := K.incident v ⟨(a,v),hIn,Or.inr rfl⟩
  have hA : a' = a := by
    rcases hInc (a,v) hIn (Or.inr rfl) with h | h
    · exact (congrArg Prod.fst h).symm
    · exact False.elim (K.distinct (a,v) hIn (congrArg Prod.fst h))
  have hB : b' = b := by
    rcases hInc (v,b) hOut (Or.inl rfl) with h | h
    · exact False.elim (K.distinct (v,b) hOut (congrArg Prod.snd h).symm)
    · exact (congrArg Prod.snd h).symm
  subst a'
  subst b'
  let other := {e : Fin n × Fin n // e ∈ K.edges ∧ e ≠ (a,v) ∧ e ≠ (v,b)}
  let support : Set Point := ⋃ e : other, segment ℝ (P.pt e.1.1) (P.pt e.1.2)
  have hClosed : IsClosed support := isClosed_iUnion_of_finite fun _ => closed_edge_segment _ _
  have hOutside : P.pt v ∉ support := by
    intro hSupp
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp hSupp
    have hEnd := vertex_or_endpoint hGP (K.distinct e.1 e.2.1) (segment_collinear he)
    exact (hInc e.1 e.2.1 (hEnd.imp Eq.symm Eq.symm)).elim e.2.2.1 e.2.2.2
  obtain ⟨r,hr,hClear⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds hOutside)
  refine ⟨r,hr,?_⟩
  intro x hx hTrace
  obtain ⟨e,he,hEdge⟩ := hTrace
  by_cases hFirst : e = (a,v)
  · subst e
    exact Or.inl hEdge
  by_cases hLast : e = (v,b)
  · subst e
    exact Or.inr hEdge
  exact False.elim (hClear hx (Set.mem_iUnion.mpr ⟨⟨e,he,hFirst,hLast⟩,hEdge⟩))

end

end ConvexLean.PolygonVisibility.PolygonWinding

namespace ConvexLean.PolygonVisibility.ParentJournal

open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- Distinct edges of an actual funnel never meet on the open part of either
edge. The two arms are in one noncrossing shortest-path tree, and the portal
interior is isolated by the adjacent triangle. -/
theorem FunnelBoundary.open_trace_edges_isolated {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hPortal : ∀ z ∈ openSegment ℝ (P.pt p) (P.pt q),
      ∀ f ∈ B.trace.edges, f ≠ (p,q) → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {e : Fin n × Fin n} (he : e ∈ B.trace.edges)
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2))
    {f : Fin n × Fin n} (hf : f ∈ B.trace.edges) (hDiff : f ≠ e) :
    z ∉ segment ℝ (P.pt f.1) (P.pt f.2) := by
  intro hOn
  rcases B.trace_edge_provenance he with rfl | hTreeE
  · exact hPortal z hz f hf hDiff hOn
  rcases B.trace_edge_provenance hf with rfl | hTreeF
  · have hNe := VisibilityTest.openSegment_nonvertex hGP (B.trace.distinct e he) hz
    have hz' := mem_openSegment_of_ne_left_right (hNe p).symm (hNe q).symm hOn
    exact hPortal z hz' e he hDiff.symm (openSegment_subset_segment ℝ _ _ hz)
  have hRev : f ≠ (e.2,e.1) := by
    intro hEq
    exact Trace.ofCycle_no_reverse B.cycleVertices_nodup B.cycleVertices_length he (hEq ▸ hf)
  exact F.geometrically_noncrossing_of_compact S hLeft hCompact hGP hTreeE hTreeF
    (B.trace.cross_at_open_edge_contact hGP he hf hDiff hRev hz hOn)

end

end ConvexLean.PolygonVisibility.ParentJournal
