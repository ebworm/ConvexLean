import ConvexLean.PolygonCutChildModels

/-! An isolated polygonal boundary can be oriented from its coordinates.
Above its highest crossing of a generic vertical line the winding is zero.
The winding jump and propagation around the cycle determine the two sides. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem Trace.top_contact (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1)
    {z : Point} (hz : z ∈ K.support P) :
    ∃ w ∈ K.support P, w.1 = z.1 ∧ ∀ t > w.2, (w.1,t) ∉ K.support P := by
  let fiber := K.support P ∩ ((Prod.fst : Point → ℝ) ⁻¹' {z.1})
  have hClosed : IsClosed fiber :=
    (K.support_closed P).inter (isClosed_singleton.preimage continuous_fst)
  have hCompact := (K.filled_compact hX).of_isClosed_subset hClosed
    (show fiber ⊆ K.filled P from fun _ hx => Or.inl hx.1)
  obtain ⟨w,hw,hMax⟩ := hCompact.exists_isMaxOn
    (show fiber.Nonempty from ⟨z,hz,rfl⟩) continuous_snd.continuousOn
  refine ⟨w,hw.1,hw.2,fun t ht hOn => ?_⟩
  exact (not_lt_of_ge ((isMaxOn_iff.mp hMax) _ (show (w.1,t) ∈ fiber from ⟨hOn,hw.2⟩))) ht

private theorem Trace.side_winding_at_top (K : Trace n)
    (hX : Function.Injective fun i => (P.pt i).1) (hIso : K.Isolated P)
    {e : Fin n × Fin n} (he : e ∈ K.edges) {z : Point}
    (hz : z ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) (hGeneric : ∀ i, z.1 ≠ (P.pt i).1)
    (hTop : ∀ t > z.2, (z.1,t) ∉ K.support P) :
    (K.LeftEdgeWindingAt P e z (-1) ∧ K.reversed.LeftEdgeWindingAt P (e.2,e.1) z 0) ∨
    (K.LeftEdgeWindingAt P e z 0 ∧ K.reversed.LeftEdgeWindingAt P (e.2,e.1) z (-1)) := by
  have hSeg := openSegment_subset_segment ℝ _ _ hz
  have hRev := K.mem_reversed.mpr he
  have hzRev : z ∈ openSegment ℝ (P.pt e.2) (P.pt e.1) := by rwa [openSegment_symm]
  obtain ⟨a,r,hr,hA⟩ := K.left_edge_winding_exists hX he hSeg (hIso e he z hz)
  obtain ⟨b,s,hs,hB⟩ := K.reversed.left_edge_winding_exists hX hRev
    (openSegment_subset_segment ℝ _ _ hzRev) (K.open_edges_isolated_reversed hIso _ hRev z hzRev)
  obtain ⟨t,ht,hJump⟩ := K.open_edge_winding_jump_exact hX hIso he hz hGeneric
  let d := min r (min s t) / 2
  have hPositive := lt_min hr (lt_min hs ht)
  have hd : 0 < d := half_pos hPositive
  have hSmall : d < min r (min s t) := half_lt_self hPositive
  let lower : Point := (z.1,z.2-d)
  let upper : Point := (z.1,z.2+d)
  have hUpper : K.winding P upper = 0 := by
    apply K.winding_zero_on_clear_upward_ray hX
    intro y hy
    apply hTop y
    change z.2+d ≤ y at hy
    linarith
  have hLower := hJump d hd (hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  change K.winding P lower = K.winding P upper + _ at hLower
  have hTurnBelow : orient (P.pt e.1) (P.pt e.2) lower =
      ((P.pt e.2).1-(P.pt e.1).1)*(-d) := by
    rw [orient_vertical_move (segment_collinear hSeg) (show lower.1 = z.1 from rfl)]
    congr 1
    change z.2-d-z.2 = -d
    ring
  have hTurnAbove : orient (P.pt e.1) (P.pt e.2) upper =
      ((P.pt e.2).1-(P.pt e.1).1)*d := by
    rw [orient_vertical_move (segment_collinear hSeg) (show upper.1 = z.1 from rfl)]
    congr 1
    change z.2+d-z.2 = d
    ring
  have hAnear : d < r := hSmall.trans_le (min_le_left _ _)
  have hBnear : d < s := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hDx : (P.pt e.1).1 ≠ (P.pt e.2).1 := fun h => K.distinct e he (hX h)
  rcases lt_or_gt_of_ne hDx with hInc | hDec
  · have ha : a = 0 := (hA upper (point_above_in_ball z hd hAnear) (by
      rw [hTurnAbove]
      exact mul_pos (sub_pos.mpr hInc) hd)).symm.trans hUpper
    have hLo : K.winding P lower = 1 := by simpa [hUpper,hInc] using hLower
    have hb : b = -1 := by
      rw [← hB lower (point_below_in_ball z hd hBnear) (by
        rw [orient_swap (P.pt e.2) (P.pt e.1),hTurnBelow]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hInc) (neg_neg_of_pos hd))),
        K.reversed_winding hX,hLo]
    exact Or.inr ⟨⟨r,hr,ha ▸ hA⟩,⟨s,hs,hb ▸ hB⟩⟩
  · have hLo : K.winding P lower = -1 := by simpa [hUpper,hDec.not_gt] using hLower
    have ha : a = -1 := (hA lower (point_below_in_ball z hd hAnear) (by
      rw [hTurnBelow]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hDec) (neg_neg_of_pos hd))).symm.trans hLo
    have hb : b = 0 := by
      rw [← hB upper (point_above_in_ball z hd hBnear) (by
        rw [orient_swap (P.pt e.2) (P.pt e.1),hTurnAbove]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hDec) hd)),
        K.reversed_winding hX,hUpper,neg_zero]
    exact Or.inl ⟨⟨r,hr,ha ▸ hA⟩,⟨s,hs,hb ▸ hB⟩⟩

private theorem Trace.oriented_of_side_windings (K : Trace n)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hLeft : ∀ e ∈ K.edges, K.LeftEdgeWinding P e (-1))
    (hRight : ∀ e ∈ K.reversed.edges, K.reversed.LeftEdgeWinding P e 0) :
    K.Oriented P := by
  intro e he z hz
  obtain ⟨r,hr,hL⟩ := hLeft e he z hz
  have hzRev : z ∈ openSegment ℝ (P.pt e.2) (P.pt e.1) := by rwa [openSegment_symm]
  obtain ⟨s,hs,hR⟩ := hRight (e.2,e.1) (K.mem_reversed.mpr he) z hzRev
  refine ⟨min r s,lt_min hr hs,fun y hy => ⟨?_,?_⟩⟩
  · exact hL y (Metric.ball_subset_ball (min_le_left _ _) hy)
  · intro hNeg
    have hW := hR y (Metric.ball_subset_ball (min_le_right _ _) hy) (by
      rw [orient_swap (P.pt e.2) (P.pt e.1)]
      exact neg_pos.mpr hNeg)
    rwa [K.reversed_winding hX,neg_eq_zero] at hW

private theorem Trace.reversed_oriented_of_side_windings (K : Trace n)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hLeft : ∀ e ∈ K.edges, K.LeftEdgeWinding P e 0)
    (hRight : ∀ e ∈ K.reversed.edges, K.reversed.LeftEdgeWinding P e (-1)) :
    K.reversed.Oriented P := by
  intro e he z hz
  obtain ⟨s,hs,hR⟩ := hRight e he z hz
  have hzRev : z ∈ openSegment ℝ (P.pt e.2) (P.pt e.1) := by rwa [openSegment_symm]
  obtain ⟨r,hr,hL⟩ := hLeft (e.2,e.1) (K.mem_reversed.mp he) z hzRev
  refine ⟨min s r,lt_min hs hr,fun y hy => ⟨?_,?_⟩⟩
  · exact hR y (Metric.ball_subset_ball (min_le_left _ _) hy)
  · intro hNeg
    rw [K.reversed_winding hX,hL y (Metric.ball_subset_ball (min_le_right _ _) hy) (by
      rw [orient_swap (P.pt e.2) (P.pt e.1)]
      exact neg_pos.mpr hNeg),neg_zero]

theorem VertexCycle.orient_either (V : VertexCycle n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hIso : V.trace.Isolated P) :
    V.trace.Oriented P ∨ V.trace.reversed.Oriented P := by
  let first : Fin V.labels.length := ⟨0,by have := V.length; omega⟩
  let edge := (V.localLabel first,V.localLabel (finRotate _ first))
  have hEdge : edge ∈ V.trace.edges :=
    V.edge_in_trace (e := (first,finRotate _ first)) (V.mem_localSideSet.mpr rfl)
  obtain ⟨z,hz,hGen⟩ := generic_open_edge_point hX (V.trace.distinct edge hEdge)
  obtain ⟨w,hw,hWX,hTop⟩ := V.trace.top_contact hX ⟨edge,hEdge,openSegment_subset_segment ℝ _ _ hz⟩
  obtain ⟨e,he,hSeg⟩ := hw
  have hGeneric (i : Fin n) : w.1 ≠ (P.pt i).1 := hWX.symm ▸ hGen i
  have hOpen : w ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) := mem_openSegment_of_ne_left_right
    (fun h => hGeneric e.1 (congrArg Prod.fst h.symm)) (fun h => hGeneric e.2 (congrArg Prod.fst h.symm)) hSeg
  have hOpenRev : w ∈ openSegment ℝ (P.pt e.2) (P.pt e.1) := by rwa [openSegment_symm]
  have hL {value} (h : V.trace.LeftEdgeWindingAt P e w value) :=
    left_edge_winding_cycle V.simple V.length hGP hX V.trace rfl hIso he hOpen h
  have hR {value} (h : V.trace.reversed.LeftEdgeWindingAt P (e.2,e.1) w value) :=
    left_edge_winding_reversed_cycle V.simple V.length hGP hX V.trace rfl
      (V.trace.open_edges_isolated_reversed hIso) (V.trace.mem_reversed.mpr he) hOpenRev h
  rcases V.trace.side_winding_at_top hX hIso he hOpen hGeneric hTop with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact Or.inl (V.trace.oriented_of_side_windings hX (hL hl) (hR hr))
  · exact Or.inr (V.trace.reversed_oriented_of_side_windings hX (hL hl) (hR hr))

end
end ConvexLean.PolygonVisibility.PolygonWinding
