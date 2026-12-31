import ConvexLean.PolygonFunnelRightWinding
import ConvexLean.PolygonFunnelFilledTrace

/-! The side of an actual funnel trace facing the next triangle has zero
winding along both arms. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- Along the reversed trace the zero side is on the left, seeded by the
far half-ball at the portal. -/
theorem FunnelBoundary.right_winding_zero_of_right_triangle {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt p) (P.pt q), z ∈ frontier R)
    {t : Fin n} (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hSign : orient (P.pt p) (P.pt q) (P.pt t) < 0) :
    ∀ e ∈ B.trace.reversed.edges, B.trace.reversed.LeftEdgeWinding P e 0 := by
  let a := P.pt p
  let b := P.pt q
  let target := P.pt t
  have hIncluded := B.trace_stays_near S hLeft hCompact split hRoot
  have hSwapped : 0 < orient b a target := by rw [orient_swap b a]; exact neg_pos.mpr hSign
  have hSwap : Projection.triangle b a target = Projection.triangle a b target := by
    unfold Projection.triangle
    rw [Set.insert_comm]
  have hHalfball (z : Point) (hz : z ∈ openSegment ℝ a b) :
      ∃ r > (0 : ℝ), ∀ w ∈ Metric.ball z r, 0 < orient b a w → w ∈ split.far := by
    have hz' : z ∈ openSegment ℝ b a := by rw [openSegment_symm]; exact hz
    obtain ⟨r,hr,hBall⟩ := triangle_near_base hSwapped hz'
    exact ⟨r,hr,fun w hw h => hCell (hSwap ▸ hBall w hw h.le)⟩
  have hPortal (z : Point) (hz : z ∈ openSegment ℝ a b) :
      ∀ f ∈ B.trace.edges, f ≠ (p,q) → z ∉ segment ℝ (P.pt f.1) (P.pt f.2) := by
    obtain ⟨r,hr,hBall⟩ := hHalfball z hz
    exact B.portal_isolated hGP split hIncluded hz hr true (fun w hw h => hBall w hw (by
      rw [orient_swap b a]
      exact neg_pos.mpr (show orient a b w < 0 from h)))
  have hIsolated : ∀ e ∈ B.trace.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ B.trace.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2) :=
    fun _ he _ hz _ hf hDiff => B.open_trace_edges_isolated S hGP hLeft hCompact hPortal he hz hf hDiff
  let z : Point := (1/2 : ℝ) • a+(1/2 : ℝ) • b
  have hz : z ∈ openSegment ℝ a b := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hz' : z ∈ openSegment ℝ b a := by rw [openSegment_symm]; exact hz
  obtain ⟨r,hr,hBall⟩ := hHalfball z hz
  have hZero := B.trace.winding_zero_on_far_without_portal hX hExterior hFar split hIncluded hConnected hAnchor
  have hBase : B.trace.reversed.LeftEdgeWindingAt P (q,p) z 0 := by
    refine ⟨r,hr,fun w hw hPos => ?_⟩
    have hOutside : w ∉ segment ℝ a b := by
      intro hOn
      have hFlat : orient b a w = 0 := by rw [orient_swap b a,segment_collinear hOn,neg_zero]
      exact (show 0 < orient b a w from hPos).ne' hFlat
    rw [B.trace.reversed_winding hX w,hZero w ⟨hBall w hw hPos,hOutside⟩,neg_zero]
  exact left_edge_winding_reversed_cycle B.cycleVertices_nodup B.cycleVertices_length hGP hX B.trace rfl
    (B.trace.open_edges_isolated_reversed hIsolated) (B.trace.mem_reversed.mpr B.portal_mem_trace) hz' hBase

end

end ConvexLean.PolygonVisibility.ParentJournal
