import ConvexLean.PolygonFunnelCycleWinding

/-! A triangle on the right of a funnel portal places nonzero winding on
the left of every directed edge of that funnel. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem right_triangle_halfball {a b t z : Point} (hSign : orient a b t < 0)
    (hz : z ∈ openSegment ℝ a b) :
    ∃ r > (0 : ℝ), ∀ w ∈ Metric.ball z r, orient a b w < 0 →
      w ∈ Projection.triangle a b t := by
  have hSwapped : 0 < orient b a t := by rw [orient_swap b a]; exact neg_pos.mpr hSign
  have hz' : z ∈ openSegment ℝ b a := by rw [openSegment_symm]; exact hz
  obtain ⟨r,hr,hCell⟩ := triangle_near_base hSwapped hz'
  have hSwap : Projection.triangle b a t = Projection.triangle a b t := by
    unfold Projection.triangle
    rw [Set.insert_comm]
  refine ⟨r,hr,fun w hw h => hSwap ▸ hCell w hw ?_⟩
  rw [orient_swap b a]
  exact (neg_pos.mpr h).le

private theorem open_edge_x_bounds {a b z : Point} (hDx : b.1 ≠ a.1)
    (hz : z ∈ openSegment ℝ a b) : min a.1 b.1 < z.1 ∧ z.1 < max a.1 b.1 := by
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hz
  change min a.1 b.1 < s*a.1+t*b.1 ∧ s*a.1+t*b.1 < max a.1 b.1
  rcases lt_or_gt_of_ne hDx with hLt | hGt
  · rw [min_eq_right hLt.le,max_eq_left hLt.le]
    constructor
    · nlinarith only [mul_pos hs (sub_pos.mpr hLt),hSum,show s*b.1+t*b.1=b.1 by linear_combination b.1*hSum]
    · nlinarith only [mul_pos ht (sub_pos.mpr hLt),hSum,show s*a.1+t*a.1=a.1 by linear_combination a.1*hSum]
  · rw [min_eq_left hGt.le,max_eq_right hGt.le]
    constructor
    · nlinarith only [mul_pos ht (sub_pos.mpr hGt),hSum,show s*a.1+t*a.1=a.1 by linear_combination a.1*hSum]
    · nlinarith only [mul_pos hs (sub_pos.mpr hGt),hSum,show s*b.1+t*b.1=b.1 by linear_combination b.1*hSum]

/-- If the next triangle lies to the right of the directed portal, a single
nonzero winding fills the left side along both directed arms and the portal. -/
theorem FunnelBoundary.left_winding_of_right_triangle {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt p) (P.pt q), z ∈ frontier R)
    {t : Fin n} (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hSign : orient (P.pt p) (P.pt q) (P.pt t) < 0) :
    ∃ value : ℤ, value ≠ 0 ∧ ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value := by
  let a := P.pt p
  let b := P.pt q
  have hIncluded := B.trace_stays_near S hLeft hCompact split hRoot
  have hPortal (z : Point) (hz : z ∈ openSegment ℝ a b) :
      ∀ f ∈ B.trace.edges, f ≠ (p,q) → z ∉ segment ℝ (P.pt f.1) (P.pt f.2) := by
    obtain ⟨r,hr,hBall⟩ := right_triangle_halfball hSign hz
    exact B.portal_isolated hGP split hIncluded hz hr true
      (fun w hw h => hCell (hBall w hw (show orient a b w < 0 from h)))
  let z : Point := (1/2 : ℝ) • a+(1/2 : ℝ) • b
  have hz : z ∈ openSegment ℝ a b := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hD : b.1 ≠ a.1 := fun h => B.trace.distinct _ B.portal_mem_trace (hX h.symm)
  obtain ⟨hLo,hHi⟩ := open_edge_x_bounds hD hz
  have hZero : orient a b z = 0 := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  have hOn : z.2 = height a b z.1 := by
    rw [orient_eq_height hD,mul_eq_zero] at hZero
    exact sub_eq_zero.mp (hZero.resolve_left (sub_ne_zero.mpr hD))
  obtain ⟨r,hr,hBall⟩ := right_triangle_halfball hSign hz
  obtain ⟨ρ,hρ,hClear⟩ := B.trace.portal_ball_avoids_other_edges (hPortal z hz)
  let δ := min r ρ
  have hδ : 0 < δ := lt_min hr hρ
  have hTrace : ∀ w ∈ Metric.ball z δ, w ∈ B.trace.support P → orient a b w = 0 := by
    intro w hw hIn
    obtain ⟨f,hf,hLine⟩ := hIn
    have hEq : f = (p,q) := by
      by_contra hNe
      exact hClear w (Metric.ball_subset_ball (min_le_right r ρ) hw) f hf hNe hLine
    subst f
    exact segment_collinear hLine
  have hNonzero := B.trace.winding_nonzero_on_near_portal_cap hX hExterior hFar B.portal_mem_trace
    split hIncluded hConnected hAnchor hLo hHi hOn (hPortal z hz) hδ hTrace true
    (fun w hw h => hCell (hBall w (Metric.ball_subset_ball (min_le_left r ρ) hw)
      (show orient a b w < 0 from h)))
  obtain ⟨x,hx,_,_,hPos,_,_⟩ := B.trace.opposite_winding_samples_at_portal hX B.portal_mem_trace
    hLo hHi hOn (hPortal z hz) hδ
  let cap := Metric.ball z δ ∩ {w | 0 < orient a b w}
  have hConn : IsPreconnected cap := ((point_ball_convex z δ).inter (convex_strict_orientation a b)).isPreconnected
  have hOff : cap ⊆ (B.trace.support P)ᶜ := fun w hw h =>
    (show 0 < orient a b w from hw.2).ne' (hTrace w hw.1 h)
  have hBase : B.trace.LeftEdgeWindingAt P (p,q) z (B.trace.winding P x) :=
    ⟨δ,hδ,fun w hw h => B.trace.winding_constant_on hX hConn hOff ⟨hw,h⟩ ⟨hx,hPos⟩⟩
  refine ⟨B.trace.winding P x,hNonzero x hx hPos,?_⟩
  exact left_edge_winding_cycle B.cycleVertices_nodup B.cycleVertices_length hGP hX B.trace rfl
    (fun e he w hw f hf hNe => B.open_trace_edges_isolated S hGP hLeft hCompact hPortal he hw hf hNe)
    B.portal_mem_trace hz hBase

end

end ConvexLean.PolygonVisibility.ParentJournal
