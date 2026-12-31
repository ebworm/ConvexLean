import ConvexLean.PolygonFunnelSimpleCap

/-! A supporting closing edge seeds a nonzero inward winding and zero
outward winding for a simple arm cap. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem contact_x_strict {a b z : Point} (hDx : b.1 ≠ a.1)
    (hz : z ∈ openSegment ℝ a b) : min a.1 b.1 < z.1 ∧ z.1 < max a.1 b.1 := by
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hz
  change min a.1 b.1 < s*a.1+t*b.1 ∧ s*a.1+t*b.1 < max a.1 b.1
  rcases lt_or_gt_of_ne hDx with h | h
  · rw [min_eq_right h.le,max_eq_left h.le]
    have h₁ : s*a.1+t*b.1-b.1 = s*(a.1-b.1) := by linear_combination b.1*hSum
    have h₂ : a.1-(s*a.1+t*b.1) = t*(a.1-b.1) := by linear_combination -a.1*hSum
    exact ⟨sub_pos.mp (h₁.symm ▸ mul_pos hs (sub_pos.mpr h)),
      sub_pos.mp (h₂.symm ▸ mul_pos ht (sub_pos.mpr h))⟩
  · rw [min_eq_left h.le,max_eq_right h.le]
    have h₁ : s*a.1+t*b.1-a.1 = t*(b.1-a.1) := by linear_combination a.1*hSum
    have h₂ : b.1-(s*a.1+t*b.1) = s*(b.1-a.1) := by linear_combination -b.1*hSum
    exact ⟨sub_pos.mp (h₁.symm ▸ mul_pos ht (sub_pos.mpr h)),
      sub_pos.mp (h₂.symm ▸ mul_pos hs (sub_pos.mpr h))⟩

/-- If the trace lies in the closed left half-plane of an isolated edge,
that edge has nonzero left winding and zero right winding. -/
theorem Trace.seed_windings_at_supporting_edge (K : Trace n)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ K.edges)
    (hSupport : ∀ w ∈ K.support P, 0 ≤ orient (P.pt e.1) (P.pt e.2) w)
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2))
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2)) :
    ∃ value : ℤ, value ≠ 0 ∧ K.LeftEdgeWindingAt P e z value ∧
      K.reversed.LeftEdgeWindingAt P (e.2,e.1) z 0 := by
  let a := P.pt e.1
  let b := P.pt e.2
  let d : Point := (b.2-a.2,a.1-b.1)
  have hProject (w : Point) : d.1*w.1+d.2*w.2-(d.1*a.1+d.2*a.2) = -orient a b w := by
    unfold d orient
    dsimp
    ring
  have hBound : ∀ w ∈ K.support P, d.1*w.1+d.2*w.2 ≤ d.1*a.1+d.2*a.2 := by
    intro w hw
    have h := hSupport w hw
    linarith only [h,hProject w]
  have hZeroRight (w : Point) (h : orient a b w < 0) : K.winding P w = 0 := by
    have hAbove : d.1*a.1+d.2*a.2 < d.1*w.1+d.2*w.2 := by linarith only [h,hProject w]
    exact K.winding_zero_beyond_support hX d hBound hAbove
  have hDx : b.1 ≠ a.1 := fun h => K.distinct e he (hX h.symm)
  obtain ⟨hLo,hHi⟩ := contact_x_strict hDx hz
  have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  have hOn : z.2 = height a b z.1 := by
    rw [orient_eq_height hDx,mul_eq_zero] at hZero
    exact sub_eq_zero.mp (hZero.resolve_left (sub_ne_zero.mpr hDx))
  obtain ⟨r,hr,hClear⟩ := K.portal_ball_avoids_other_edges hOnly
  have hLocal : ∀ w ∈ Metric.ball z r, w ∈ K.support P → orient a b w = 0 := by
    intro w hw hIn
    obtain ⟨f,hf,hSeg⟩ := hIn
    by_cases hEq : f = e
    · subst f
      exact segment_collinear hSeg
    · exact False.elim ((hClear w hw f hf hEq) hSeg)
  have hSamples := K.opposite_winding_samples_at_portal hX he hLo hHi hOn hOnly hr
  obtain ⟨value,rightValue,hDiff,hLeft,hRight⟩ := K.halfball_windings_of_samples hX hLocal hSamples
  obtain ⟨_,_,w,hw,_,hNeg,_⟩ := hSamples
  have hR : rightValue = 0 := (hRight w hw hNeg).symm.trans (hZeroRight w hNeg)
  refine ⟨value,hR ▸ hDiff,⟨r,hr,hLeft⟩,r,hr,?_⟩
  intro y hy hPos
  have hNegY : orient a b y < 0 := by
    rw [orient_swap a b]
    exact neg_neg_of_pos hPos
  rw [K.reversed_winding hX,hZeroRight y hNegY,neg_zero]

/-- The closed cap of a positive-turn simple cycle with a supporting edge
is convex. Its inward and outward labels are derived from that edge. -/
theorem convex_filled_of_supporting_edge_cycle {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 3 ≤ cycle.length) (K : Trace n)
    (hK : K = ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hTurns : ∀ a v b, (a,v) ∈ K.edges → (v,b) ∈ K.edges →
      0 < orient (P.pt a) (P.pt v) (P.pt b))
    (hIsolated : ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {base : Fin n × Fin n} (hBase : base ∈ K.edges)
    (hSupport : ∀ w ∈ K.support P, 0 ≤ orient (P.pt base.1) (P.pt base.2) w) :
    Convex ℝ (K.filled P) := by
  let z := (1/2 : ℝ) • P.pt base.1+(1/2 : ℝ) • P.pt base.2
  have hz : z ∈ openSegment ℝ (P.pt base.1) (P.pt base.2) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hz' : z ∈ openSegment ℝ (P.pt base.2) (P.pt base.1) := by rw [openSegment_symm]; exact hz
  obtain ⟨value,hNonzero,hLeft,hRight⟩ :=
    K.seed_windings_at_supporting_edge hX hBase hSupport hz (hIsolated base hBase z hz)
  have hBase' : (base.2,base.1) ∈ K.reversed.edges :=
    K.mem_reversed.mpr (show (base.1,base.2) ∈ K.edges from hBase)
  exact convex_filled_of_positive_turn_cycle hSimple ((by decide : 2 ≤ 3).trans hLength) K hK hGP hX hTurns
    hIsolated (left_edge_winding_cycle hSimple hLength hGP hX K hK hIsolated hBase hz hLeft) hNonzero
    (left_edge_winding_reversed_cycle hSimple hLength hGP hX K hK
      (K.open_edges_isolated_reversed hIsolated) hBase' hz' hRight)

/-- Every edge of a convex filled trace with zero outward winding supports
the filled region on its left. -/
theorem Trace.convex_filled_left_support (K : Trace n)
    (hX : Function.Injective fun u => (P.pt u).1) (hConvex : Convex ℝ (K.filled P))
    (hIsolated : ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    (hRight : ∀ e ∈ K.reversed.edges, K.reversed.LeftEdgeWinding P e 0) :
    ∀ e ∈ K.edges, ∀ w ∈ K.filled P, 0 ≤ orient (P.pt e.1) (P.pt e.2) w := by
  intro e he w hw
  let A := P.pt e.1
  let B := P.pt e.2
  let z := (1/2 : ℝ) • A+(1/2 : ℝ) • B
  have hz : z ∈ openSegment ℝ A B := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hz' : z ∈ openSegment ℝ B A := by rw [openSegment_symm]; exact hz
  have hzSeg := openSegment_subset_segment ℝ _ _ hz
  have hV : orient A B z = 0 := segment_collinear hzSeg
  have hRev : (e.2,e.1) ∈ K.reversed.edges := K.mem_reversed.mpr (show (e.1,e.2) ∈ K.edges from he)
  obtain ⟨r,hr,hGerm⟩ := hRight _ hRev z hz'
  obtain ⟨ρ,hρ,hAvoid⟩ := K.portal_ball_avoids_other_edges (hIsolated e he z hz)
  by_contra! hOutside
  have hClosure : z ∈ closure (openSegment ℝ z w) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ z w)
  obtain ⟨x,hx,hOpen⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds z (lt_min hr hρ))
  have hNeg : orient A B x < 0 := by
    obtain ⟨s,t,_,ht,hSum,rfl⟩ := hOpen
    rw [orientation_combination _ _ _ _ hSum,hV,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg ht hOutside
  have hIn := hConvex.segment_subset (show z ∈ K.filled P from Or.inl ⟨e,he,hzSeg⟩)
    hw (openSegment_subset_segment ℝ _ _ hOpen)
  rcases hIn with hTrace | hWind
  · obtain ⟨f,hf,hSeg⟩ := hTrace
    by_cases hEq : f = e
    · subst f
      exact hNeg.ne (segment_collinear hSeg)
    · exact hAvoid x (Metric.ball_subset_ball (min_le_right r ρ) hx) f hf hEq hSeg
  · have hPos : 0 < orient B A x := by rw [orient_swap B A]; exact neg_pos.mpr hNeg
    have hZero := hGerm x (Metric.ball_subset_ball (min_le_left r ρ) hx) hPos
    rw [K.reversed_winding hX] at hZero
    exact hWind (neg_eq_zero.mp hZero)

/-- A supporting closed cap is convex and all its directed edges are
supporting lines for the cap. -/
theorem filled_support_of_supporting_edge_cycle {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 3 ≤ cycle.length) (K : Trace n)
    (hK : K = ParentJournal.Trace.ofCycle cycle hSimple ((by decide : 2 ≤ 3).trans hLength))
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    (hTurns : ∀ a v b, (a,v) ∈ K.edges → (v,b) ∈ K.edges →
      0 < orient (P.pt a) (P.pt v) (P.pt b))
    (hIsolated : ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {base : Fin n × Fin n} (hBase : base ∈ K.edges)
    (hSupport : ∀ w ∈ K.support P, 0 ≤ orient (P.pt base.1) (P.pt base.2) w) :
    Convex ℝ (K.filled P) ∧ ∀ e ∈ K.edges, ∀ w ∈ K.filled P, 0 ≤ orient (P.pt e.1) (P.pt e.2) w := by
  have hConvex := convex_filled_of_supporting_edge_cycle hSimple hLength K hK hGP hX hTurns hIsolated hBase hSupport
  let z := (1/2 : ℝ) • P.pt base.1+(1/2 : ℝ) • P.pt base.2
  have hz : z ∈ openSegment ℝ (P.pt base.1) (P.pt base.2) :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hz' : z ∈ openSegment ℝ (P.pt base.2) (P.pt base.1) := by rw [openSegment_symm]; exact hz
  obtain ⟨_,_,_,hRight⟩ := K.seed_windings_at_supporting_edge hX hBase hSupport hz (hIsolated base hBase z hz)
  have hBase' : (base.2,base.1) ∈ K.reversed.edges :=
    K.mem_reversed.mpr (show (base.1,base.2) ∈ K.edges from hBase)
  exact ⟨hConvex,K.convex_filled_left_support hX hConvex hIsolated
    (left_edge_winding_reversed_cycle hSimple hLength hGP hX K hK
      (K.open_edges_isolated_reversed hIsolated) hBase' hz' hRight)⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
