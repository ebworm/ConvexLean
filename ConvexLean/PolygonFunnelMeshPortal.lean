import ConvexLean.PolygonFunnelPathSupport
import ConvexLean.PolygonFunnelFarSide

/-! An interior point of a triangulation portal has the far triangle on one
side and no other part of the funnel trace nearby. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

private theorem portal_orient_continuous (a b : Point) : Continuous (orient a b) := by
  unfold orient
  fun_prop

/-- A nondegenerate triangle covers the inward half of a small ball at every
point in the open segment of its base. -/
theorem triangle_near_base {p q t z : Point} (hOrient : 0 < orient p q t)
    (hOpen : z ∈ openSegment ℝ p q) :
    ∃ r > 0, ∀ w ∈ Metric.ball z r, 0 ≤ orient p q w → w ∈ Projection.triangle p q t := by
  obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hOpen
  have hA : 0 < orient q t (a • p+b • q) := by
    rw [orientation_combination _ _ _ _ hSum,← orient_cycle p q t]
    have h0 : orient q t q = 0 := by simp [orient]
    rw [h0,mul_zero,add_zero]
    exact mul_pos ha hOrient
  have hB : 0 < orient t p (a • p+b • q) := by
    rw [orientation_combination _ _ _ _ hSum,orient_cycle t p q]
    have h0 : orient t p p = 0 := by simp [orient,mul_comm]
    rw [h0,mul_zero,zero_add]
    exact mul_pos hb hOrient
  have hOpen : IsOpen ({w | 0 < orient q t w} ∩ {w | 0 < orient t p w}) :=
    (isOpen_lt continuous_const (portal_orient_continuous _ _)).inter
      (isOpen_lt continuous_const (portal_orient_continuous _ _))
  have hZIn : a • p+b • q ∈ {w | 0 < orient q t w} ∩ {w | 0 < orient t p w} := ⟨hA,hB⟩
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hZIn)
  exact ⟨r,hr,fun w hw hBase => (Projection.mem_triangle_iff hOrient).mpr
    ⟨hBase,(show 0 < orient q t w from (hBall hw).1).le,(show 0 < orient t p w from (hBall hw).2).le⟩⟩

private theorem edge_collinear_of_no_positive_cap {p q a b z : Point}
    (hZero : orient p q z = 0) (hEdge : z ∈ openSegment ℝ a b) {r : ℝ} (hr : 0 < r)
    (hNoPos : ∀ w ∈ Metric.ball z r, w ∈ segment ℝ a b → ¬ 0 < orient p q w) :
    orient p q a = 0 ∧ orient p q b = 0 := by
  have hNonpositive {x : Point} (hx : x ∈ segment ℝ a b) : orient p q x ≤ 0 := by
    by_contra! hPos
    have hClosure : z ∈ closure (openSegment ℝ z x) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ z x)
    obtain ⟨w,hw,hSeg⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds z hr)
    have hOnEdge := (convex_segment a b).segment_subset
      (openSegment_subset_segment ℝ _ _ hEdge) hx (openSegment_subset_segment ℝ _ _ hSeg)
    have hW : 0 < orient p q w := by
      obtain ⟨s,t,_,ht,hSum,rfl⟩ := hSeg
      rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,zero_add]
      exact mul_pos ht hPos
    exact hNoPos w hw hOnEdge hW
  have hA := hNonpositive (left_mem_segment ℝ a b)
  have hB := hNonpositive (right_mem_segment ℝ a b)
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hEdge
  rw [orientation_combination _ _ _ _ hSum] at hZero
  constructor
  · by_contra hNe
    linarith only [hZero,mul_neg_of_pos_of_neg hs (lt_of_le_of_ne hA hNe),mul_nonpos_of_nonneg_of_nonpos ht.le hB]
  · by_contra hNe
    linarith only [hZero,mul_nonpos_of_nonneg_of_nonpos hs.le hA,mul_neg_of_pos_of_neg ht (lt_of_le_of_ne hB hNe)]

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- A genuine funnel's side paths cannot meet the interior of its portal. An
intersection would either enter the far triangle or traverse the portal twice. -/
theorem FunnelBoundary.portal_isolated {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (hGP : Projection.GeneralPosition P)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hIncluded : B.trace.support P ⊆ split.near)
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt p) (P.pt q)) {r : ℝ} (hr : 0 < r)
    (nearPositive : Bool) (hFarCap : ∀ w ∈ Metric.ball z r,
      (if nearPositive then orient (P.pt p) (P.pt q) w < 0 else 0 < orient (P.pt p) (P.pt q) w) →
      w ∈ split.far) :
    ∀ edge ∈ B.trace.edges, edge ≠ (p,q) → z ∉ segment ℝ (P.pt edge.1) (P.pt edge.2) := by
  have hDistinct : p ≠ q := B.trace.distinct _ B.portal_mem_trace
  have hNotVertex := VisibilityTest.openSegment_nonvertex hGP hDistinct hz
  have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  intro edge he hOther hOnEdge
  have hEdge := mem_openSegment_of_ne_left_right (hNotVertex edge.1).symm (hNotVertex edge.2).symm hOnEdge
  have hNoFar : ∀ w ∈ Metric.ball z r, w ∈ segment ℝ (P.pt edge.1) (P.pt edge.2) →
      ¬ (if nearPositive then orient (P.pt p) (P.pt q) w < 0 else 0 < orient (P.pt p) (P.pt q) w) := by
    intro w hw hOnSide hFarSign
    have hBoth : w ∈ split.near ∩ split.far := ⟨hIncluded ⟨edge,he,hOnSide⟩,hFarCap w hw hFarSign⟩
    have hLine := segment_collinear (show w ∈ segment ℝ (P.pt p) (P.pt q) from split.shared ▸ hBoth)
    cases nearPositive <;> simp [hLine] at hFarSign
  have hCollinear : orient (P.pt p) (P.pt q) (P.pt edge.1) = 0 ∧
      orient (P.pt p) (P.pt q) (P.pt edge.2) = 0 := by
    cases nearPositive
    · exact edge_collinear_of_no_positive_cap hZero hEdge hr (fun w hw he => by simpa using hNoFar w hw he)
    · have hZero' : orient (P.pt q) (P.pt p) z = 0 := by rw [orient_swap (P.pt q) (P.pt p),hZero,neg_zero]
      have hNoPos (w) (hw : w ∈ Metric.ball z r) (hEdgeW : w ∈ segment ℝ (P.pt edge.1) (P.pt edge.2)) :
          ¬ 0 < orient (P.pt q) (P.pt p) w := by
        intro hPos
        have hNeg : orient (P.pt p) (P.pt q) w < 0 := by rw [orient_swap (P.pt p) (P.pt q)]; exact neg_neg_of_pos hPos
        exact hNoFar w hw hEdgeW (by simpa using hNeg)
      obtain ⟨ha,hb⟩ := edge_collinear_of_no_positive_cap hZero' hEdge hr hNoPos
      constructor
      · rw [orient_swap (P.pt p) (P.pt q),ha,neg_zero]
      · rw [orient_swap (P.pt p) (P.pt q),hb,neg_zero]
  rcases vertex_or_endpoint hGP hDistinct hCollinear.1 with hA | hA <;>
    rcases vertex_or_endpoint hGP hDistinct hCollinear.2 with hB | hB
  · exact B.trace.distinct edge he (hA.trans hB.symm)
  · exact hOther (Prod.ext hA hB)
  · have hNoReverse := Trace.ofCycle_no_reverse B.cycleVertices_nodup B.cycleVertices_length B.portal_mem_trace
    change (q,p) ∉ B.trace.edges at hNoReverse
    have hRev : edge = (q,p) := Prod.ext hA hB
    exact hNoReverse (by simpa only [hRev] using he)
  · exact B.trace.distinct edge he (hA.trans hB.symm)

private theorem open_portal_x_bounds {p q z : Point} (hDx : q.1 ≠ p.1)
    (hz : z ∈ openSegment ℝ p q) : min p.1 q.1 < z.1 ∧ z.1 < max p.1 q.1 := by
  obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hz
  change min p.1 q.1 < a*p.1+b*q.1 ∧ a*p.1+b*q.1 < max p.1 q.1
  rcases lt_or_gt_of_ne hDx with hLt | hGt
  · rw [min_eq_right hLt.le,max_eq_left hLt.le]
    have hA : a*p.1+b*q.1-q.1 = a*(p.1-q.1) := by linear_combination q.1*hSum
    have hB : p.1-(a*p.1+b*q.1) = b*(p.1-q.1) := by linear_combination -p.1*hSum
    exact ⟨sub_pos.mp (hA.symm ▸ mul_pos ha (sub_pos.mpr hLt)),
      sub_pos.mp (hB.symm ▸ mul_pos hb (sub_pos.mpr hLt))⟩
  · rw [min_eq_left hGt.le,max_eq_right hGt.le]
    have hA : a*p.1+b*q.1-p.1 = b*(q.1-p.1) := by linear_combination p.1*hSum
    have hB : q.1-(a*p.1+b*q.1) = a*(q.1-p.1) := by linear_combination -q.1*hSum
    exact ⟨sub_pos.mp (hA.symm ▸ mul_pos hb (sub_pos.mpr hGt)),
      sub_pos.mp (hB.symm ▸ mul_pos ha (sub_pos.mpr hGt))⟩

/-- For a crossing of the open portal into the next triangle, the last edge
starts at a vertex of one of the two shortest arms or their common cusp. -/
theorem FunnelBoundary.predecessor_on_trace {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt p) (P.pt q), z ∈ frontier R)
    {v t : Fin n} (hNe : v ≠ t) (hParent : F.TreeEdge v t)
    (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hOrient : orient (P.pt p) (P.pt q) (P.pt t) ≠ 0)
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt p) (P.pt q))
    (hCross : z ∈ openSegment ℝ (P.pt v) (P.pt t)) : ∃ edge ∈ B.trace.edges, v = edge.1 ∨ v = edge.2 := by
  let a := P.pt p
  let b := P.pt q
  let target := P.pt t
  have hTarget : target ∈ split.far := hCell (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
  let farSign (nearPositive : Bool) := if nearPositive then orient a b target < 0 else 0 < orient a b target
  let farCap (nearPositive : Bool) (r : ℝ) := ∀ w ∈ Metric.ball z r,
    (if nearPositive then orient a b w < 0 else 0 < orient a b w) → w ∈ split.far
  obtain ⟨nearPositive,hSign,r,hr,hFarCap⟩ : ∃ nearPositive, farSign nearPositive ∧
      ∃ r > 0, farCap nearPositive r := by
    rcases lt_or_gt_of_ne hOrient with hNeg | hPos
    · have hSwapped : 0 < orient b a target := by rw [orient_swap b a]; exact neg_pos.mpr hNeg
      have hz' : z ∈ openSegment ℝ b a := by rw [openSegment_symm]; exact hz
      obtain ⟨r,hr,hBall⟩ := triangle_near_base hSwapped hz'
      have hSwap : Projection.triangle b a target = Projection.triangle a b target := by
        unfold Projection.triangle
        rw [Set.insert_comm]
      refine ⟨true,by simpa [farSign] using hNeg,r,hr,?_⟩
      intro w hw hSign
      have hInside : 0 ≤ orient b a w := by
        rw [orient_swap b a]
        exact neg_nonneg.mpr (show orient a b w < 0 from hSign).le
      exact hCell (hSwap ▸ hBall w hw hInside)
    · obtain ⟨r,hr,hBall⟩ := triangle_near_base hPos hz
      exact ⟨false,by simpa [farSign] using hPos,r,hr,fun w hw h => hCell (hBall w hw (show 0 < orient a b w from h).le)⟩
  have hIncluded := B.trace_stays_near S hLeft hCompact split hRoot
  have hOnly := B.portal_isolated hGP split hIncluded hz hr nearPositive hFarCap
  obtain ⟨δ,hδ,hAvoid⟩ := B.trace.portal_ball_avoids_other_edges hOnly
  let ρ := min δ r
  have hρ : 0 < ρ := lt_min hδ hr
  have hOnlyPortal : ∀ w ∈ Metric.ball z ρ, w ∈ B.trace.support P → orient a b w = 0 := by
    intro w hw hIn
    obtain ⟨edge,he,hEdge⟩ := hIn
    have hEq : edge = (p,q) := by
      by_contra hOther
      exact hAvoid w (Metric.ball_subset_ball (min_le_left _ _) hw) edge he hOther hEdge
    exact segment_collinear (show w ∈ segment ℝ a b by simpa [hEq] using hEdge)
  have hDX : b.1 ≠ a.1 := fun he => B.trace.distinct _ B.portal_mem_trace (hX he.symm)
  obtain ⟨hLo,hHi⟩ := open_portal_x_bounds hDX hz
  have hOn : z.2 = height a b z.1 := by
    have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
    rw [orient_eq_height hDX,mul_eq_zero] at hZero
    exact sub_eq_zero.mp (hZero.resolve_left (sub_ne_zero.mpr hDX))
  exact B.trace.predecessor_of_portal_crossing S hGP hX hExterior hFar F hLeft hCompact B.portal_mem_trace
    split hIncluded hConnected hAnchor (fun _ h => B.trace_edge_provenance h)
    hNe hParent hTarget hCross hLo hHi hOn hOnly hρ hOnlyPortal nearPositive hSign
    (fun w hw => hFarCap w (Metric.ball_subset_ball (min_le_right _ _) hw))

end

end ConvexLean.PolygonVisibility.ParentJournal
