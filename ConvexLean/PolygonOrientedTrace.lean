import ConvexLean.PolygonVerticalContact
import ConvexLean.PolygonFunnelRightWinding
import ConvexLean.PolygonFunnelRegularPortal

/-! A directed trace with fixed left and right side windings fills exactly
its support and the points on its inward side. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

def Trace.Isolated (K : Trace n) (P : Input n) : Prop :=
  ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
    ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2)

def Trace.Oriented (K : Trace n) (P : Input n) : Prop :=
  ∀ e ∈ K.edges, ∀ z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
    ∃ r > (0 : ℝ), ∀ y ∈ Metric.ball z r,
      (0 < orient (P.pt e.1) (P.pt e.2) y → K.winding P y = -1) ∧
      (orient (P.pt e.1) (P.pt e.2) y < 0 → K.winding P y = 0)

theorem Trace.winding_eq_neg_one_or_zero (K : Trace n)
    (hX : Function.Injective fun i => (P.pt i).1) (hOriented : K.Oriented P)
    {x : Point} (hOff : x ∉ K.support P) : K.winding P x = -1 ∨ K.winding P x = 0 := by
  have hNear := Filter.inter_mem (K.winding_near_off_support hX hOff)
    ((K.support_closed P).isOpen_compl.mem_nhds hOff)
  obtain ⟨y,⟨hValue,hYOff⟩,hGeneric⟩ := generic_abscissa_near (P := P) x hNear
  change K.winding P y = K.winding P x at hValue
  rw [← hValue]
  rcases K.verticalContact hX hYOff with hClear | ⟨w,hOn,hXw,hWY,hClear⟩
  · exact Or.inr (K.winding_zero_on_clear_upward_ray hX hClear)
  obtain ⟨e,he,hw⟩ := hOn
  have hEnds (i : Fin n) : w ≠ P.pt i := fun h => hGeneric i (hXw.symm.trans (congrArg Prod.fst h))
  have hwOpen := mem_openSegment_of_ne_left_right (hEnds e.1).symm (hEnds e.2).symm hw
  obtain ⟨r,hr,hGerm⟩ := hOriented e he w hwOpen
  let d := min r (w.2-y.2)/2
  have hMin : (0 : ℝ) < min r (w.2-y.2) := lt_min hr (sub_pos.mpr hWY)
  have hd : 0 < d := half_pos hMin
  have hSmall : d < min r (w.2-y.2) := half_lt_self hMin
  have hR : d < r := hSmall.trans_le (min_le_left _ _)
  have hY : d < w.2-y.2 := hSmall.trans_le (min_le_right _ _)
  let v : Point := (w.1,w.2-d)
  have hVNear : v ∈ Metric.ball w r := point_below_in_ball w hd hR
  have hVInt : v.2 ∈ Set.Ico y.2 w.2 := ⟨by dsimp [v]; linarith,by dsimp [v]; linarith⟩
  have hWind := K.winding_vertical_interval hX (convex_Ico y.2 w.2) hClear ⟨le_rfl,hWY⟩ hVInt
  have hV : (y.1,v.2) = v := Prod.ext hXw.symm rfl
  rw [hV] at hWind
  change K.winding P y = K.winding P v at hWind
  rw [hWind]
  have hOrient : orient (P.pt e.1) (P.pt e.2) v ≠ 0 := by
    rw [orient_vertical_move (segment_collinear hw) (show v.1 = w.1 from rfl)]
    exact mul_ne_zero (sub_ne_zero.mpr fun hf => K.distinct e he (hX hf.symm))
      (sub_ne_zero.mpr (ne_of_lt hVInt.2))
  exact (lt_or_gt_of_ne hOrient).elim
    (fun h => Or.inr ((hGerm v hVNear).2 h)) (fun h => Or.inl ((hGerm v hVNear).1 h))

theorem Trace.open_edge_frontier_filled (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : K.Isolated P) (hOriented : K.Oriented P) {e : Fin n × Fin n} (he : e ∈ K.edges) :
    openSegment ℝ (P.pt e.1) (P.pt e.2) ⊆ frontier (K.filled P) := by
  intro z hz
  have hzSeg := openSegment_subset_segment ℝ _ _ hz
  have hzIn : z ∈ K.filled P := Or.inl ⟨e,he,hzSeg⟩
  apply (mem_frontier_iff_notMem_interior hzIn).mpr
  intro hzInt
  obtain ⟨r,hr,hIn⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzInt)
  obtain ⟨s,hs,hGerm⟩ := hOriented e he z hz
  obtain ⟨t,ht,hClear⟩ := K.portal_ball_avoids_other_edges (hIso e he z hz)
  let d := min r (min s t)/2
  have hMin : (0 : ℝ) < min r (min s t) := lt_min hr (lt_min hs ht)
  have hd : 0 < d := half_pos hMin
  have hSmall := half_lt_self hMin
  have hR : d < r := hSmall.trans_le (min_le_left _ _)
  have hS : d < s := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hT : d < t := hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let a := P.pt e.1
  let b := P.pt e.2
  rcases lt_or_gt_of_ne (show b.1 ≠ a.1 from fun h => K.distinct e he (hX h.symm)) with hSlope | hSlope
  · let y : Point := (z.1,z.2+d)
    have hNeg : orient a b y < 0 := by
      rw [orient_vertical_move (segment_collinear hzSeg) (show y.1 = z.1 from rfl)]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hSlope) (by dsimp [y]; linarith)
    rcases hIn (point_above_in_ball z hd hR) with ⟨f,hf,hSeg⟩ | hNonzero
    · by_cases hEq : f = e
      · subst f
        exact hNeg.ne (segment_collinear hSeg)
      · exact hClear y (point_above_in_ball z hd hT) f hf hEq hSeg
    · exact hNonzero ((hGerm y (point_above_in_ball z hd hS)).2 hNeg)
  · let y : Point := (z.1,z.2-d)
    have hNeg : orient a b y < 0 := by
      rw [orient_vertical_move (segment_collinear hzSeg) (show y.1 = z.1 from rfl)]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hSlope) (by dsimp [y]; linarith)
    rcases hIn (point_below_in_ball z hd hR) with ⟨f,hf,hSeg⟩ | hNonzero
    · by_cases hEq : f = e
      · subst f
        exact hNeg.ne (segment_collinear hSeg)
      · exact hClear y (point_below_in_ball z hd hT) f hf hEq hSeg
    · exact hNonzero ((hGerm y (point_below_in_ball z hd hS)).2 hNeg)

theorem Trace.frontier_filled_eq_support (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : K.Isolated P) (hOriented : K.Oriented P) : frontier (K.filled P) = K.support P := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hOff
    have hIn : z ∈ K.filled P := by
      have h := frontier_subset_closure hz
      rwa [(K.filled_closed hX).closure_eq] at h
    have hNonzero : K.winding P z ≠ 0 := hIn.resolve_left hOff
    have hNear := (K.winding_near_off_support hX hOff).mono fun w hw =>
      (show w ∈ K.filled P from Or.inr fun h => hNonzero (hw.symm.trans h))
    exact (mem_frontier_iff_notMem_interior hIn).mp hz (mem_interior_iff_mem_nhds.mpr hNear)
  · rintro z ⟨e,he,hz⟩
    exact closure_minimal (K.open_edge_frontier_filled hX hIso hOriented he) isClosed_frontier
      (segment_subset_closure_openSegment hz)

theorem Trace.filled_left_neighborhood (K : Trace n) (hIso : K.Isolated P) (hOriented : K.Oriented P)
    {e : Fin n × Fin n} (he : e ∈ K.edges) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) :
    ∃ r > (0 : ℝ), ∀ y ∈ Metric.ball z r,
      (0 < orient (P.pt e.1) (P.pt e.2) y → y ∈ K.filled P) ∧
      (orient (P.pt e.1) (P.pt e.2) y < 0 → y ∉ K.filled P) := by
  obtain ⟨r,hr,hGerm⟩ := hOriented e he z hz
  obtain ⟨s,hs,hClear⟩ := K.portal_ball_avoids_other_edges (hIso e he z hz)
  refine ⟨min r s,lt_min hr hs,fun y hy => ⟨?_,?_⟩⟩
  · intro h
    apply Or.inr
    change K.winding P y ≠ 0
    rw [(hGerm y (Metric.ball_subset_ball (min_le_left _ _) hy)).1 h]
    decide
  · intro h hIn
    rcases hIn with ⟨f,hf,hSeg⟩ | hNonzero
    · by_cases hEq : f = e
      · subst f
        exact h.ne (segment_collinear hSeg)
      · exact hClear y (Metric.ball_subset_ball (min_le_right _ _) hy) f hf hEq hSeg
    · exact hNonzero ((hGerm y (Metric.ball_subset_ball (min_le_left _ _) hy)).2 h)

end

end ConvexLean.PolygonVisibility.PolygonWinding
