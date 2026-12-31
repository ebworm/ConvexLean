import ConvexLean.PolygonMonotoneSlabOrder
import ConvexLean.PolygonFunnelReflection

/-! Identify the upper side facing an active lower polygon edge. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem first_vertical_frontier_above (hCompact : IsCompact R) {x y : ℝ} (hInside : (x,y) ∈ interior R) :
    ∃ z > y, (x,z) ∈ frontier R ∧ ∀ t, y ≤ t → t < z → (x,t) ∈ interior R := by
  let image := reflect '' R
  have hImage : IsCompact image := hCompact.image reflectionHomeomorph.continuous
  have hIn : (x,-y) ∈ interior image := by
    change (x,-y) ∈ interior (reflectionHomeomorph '' R)
    rw [← reflectionHomeomorph.image_interior]
    exact ⟨(x,y),hInside,rfl⟩
  obtain ⟨z,hz,hFront,hAll⟩ := last_vertical_frontier_below hImage hIn
  refine ⟨-z, by linarith, ?_, ?_⟩
  · change (x,z) ∈ frontier (reflectionHomeomorph '' R) at hFront
    rw [← reflectionHomeomorph.image_frontier] at hFront
    obtain ⟨w,hw,he⟩ := hFront
    have hEq : w = (x,-z) := by
      have hx := congrArg (fun u : Point => u.1) he
      have hy := congrArg (fun u : Point => u.2) he
      change w.1 = x at hx
      change -w.2 = z at hy
      exact Prod.ext hx (by linarith)
    exact hEq ▸ hw
  · intro t hyt htz
    have hPoint := hAll (-t) (by linarith) (by linarith)
    change (x,-t) ∈ interior (reflectionHomeomorph '' R) at hPoint
    rw [← reflectionHomeomorph.image_interior] at hPoint
    obtain ⟨w,hw,he⟩ := hPoint
    have hEq : w = (x,t) := by
      apply reflectionHomeomorph.injective
      exact he
    exact hEq ▸ hw

theorem ascending_side_has_upper_mate (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hX : Function.Injective fun i => (P.pt i).1) {x : ℝ}
    (hGeneric : ∀ v : Fin n, x ≠ (P.pt v).1) {e : Fin n}
    (hAX : (P.pt e).1 < x) (hXB : x < (P.pt (B.next e)).1) :
    ∃ f, (P.pt (B.next f)).1 < x ∧ x < (P.pt f).1 ∧
      lowerHeight P B.next e x < lowerHeight P B.next f x ∧
      ∀ y, lowerHeight P B.next e x < y → y < lowerHeight P B.next f x → (x,y) ∈ interior R := by
  let p := P.pt e
  let q := P.pt (B.next e)
  let y := lowerHeight P B.next e x
  let base : Point := (x,y)
  have hXpq : p.1 < q.1 := hAX.trans hXB
  have hSeg : base ∈ segment ℝ p q := vertical_section_mem (convex_segment _ _)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hXpq hAX.le hXB.le
  have hOpen : base ∈ openSegment ℝ p q := mem_openSegment_of_ne_left_right
    (fun he => hAX.ne (congrArg Prod.fst he)) (fun he => hXB.ne (congrArg Prod.fst he).symm) hSeg
  obtain ⟨r,hr,hLocal⟩ := hLeft _ (B.outgoing e) base hOpen
  have hSmall (d : ℝ) (hd : 0 < d) (hD : d < r) : (x,y+d) ∈ interior R := by
    let U := Metric.ball base r ∩ {w | 0 < orient p q w}
    have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const (by unfold orient; fun_prop))
    have hSub : U ⊆ R := fun w hw => (hLocal w hw.1).1 hw.2
    apply interior_maximal hSub hU
    refine ⟨PolygonWinding.point_above_in_ball base hd hD, ?_⟩
    change 0 < orient p q (x,y+d)
    rw [orient_eq_height hXpq.ne']
    exact mul_pos (sub_pos.mpr hXpq) (by change 0 < y+d-y; linarith)
  let probe := y+r/2
  have hProbe : (x,probe) ∈ interior R := hSmall _ (by linarith) (by linarith)
  obtain ⟨u, hu, hFront, hClear⟩ := first_vertical_frontier_above hCompact hProbe
  have hEvery (w : ℝ) (hw : y < w) (hwu : w < u) : (x,w) ∈ interior R := by
    by_cases h : probe ≤ w
    · exact hClear _ h hwu
    · have hd : w-y < r := by dsimp [probe] at h; linarith
      have hh := hSmall (w-y) (sub_pos.mpr hw) hd
      rwa [show y+(w-y) = w by ring] at hh
  obtain ⟨side, hSide, hTop⟩ := S.cover (x,u) hFront
  let f := side.1
  have hEdge : side = (f,B.next f) := by
    rcases B.incident f side hSide (Or.inl rfl) with h | h
    · exact (S.distinctEndpoints _ (B.incoming f) (congrArg Prod.fst h).symm).elim
    · exact h
  rw [hEdge] at hTop
  let a := P.pt f
  let b := P.pt (B.next f)
  have hNon (i : Fin n) : (x,u) ≠ P.pt i := fun he => hGeneric i (congrArg Prod.fst he)
  have hTopOpen := mem_openSegment_of_ne_left_right (hNon f).symm (hNon (B.next f)).symm hTop
  obtain ⟨ε,hε,hTopLocal⟩ := hLeft _ (B.outgoing f) (x,u) hTopOpen
  let δ := min ε (u-probe)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith [lt_min hε (sub_pos.mpr hu)]
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε (u-probe)]
  have hδu : probe ≤ u-δ := by dsimp [δ]; linarith [min_le_right ε (u-probe)]
  have hBelow := hClear (u-δ) hδu (by linarith)
  have hBall := PolygonWinding.point_below_in_ball (x,u) hδ hδε
  have hSign : 0 ≤ orient a b (x,u-δ) := by
    by_contra! hNeg
    exact (hTopLocal _ hBall).2 hNeg (interior_subset hBelow)
  have hN : b.1 ≠ a.1 := fun h => S.distinctEndpoints _ (B.outgoing f) (hX h).symm
  have hOn := segment_collinear hTop
  have hShift : orient a b (x,u-δ) = orient a b (x,u) + δ*(a.1-b.1) := by unfold orient; dsimp; ring
  have hAB : b.1 < a.1 := by
    rw [hShift, hOn, zero_add] at hSign
    exact sub_pos.mp (lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left hδ).mp hSign) (sub_ne_zero.mpr hN.symm).symm)
  have hSpan := spans_of_side_point (e := f) B hGeneric hTop
  have hHeight : lowerHeight P B.next f x = u := (side_height_of_point hN hTop).symm
  change min a.1 b.1 < x ∧ x < max a.1 b.1 at hSpan
  rw [min_eq_right hAB.le,max_eq_left hAB.le] at hSpan
  refine ⟨f, hSpan.1, hSpan.2, ?_, ?_⟩
  · rw [hHeight]
    exact (show y < probe by dsimp [probe]; linarith).trans hu
  · rw [hHeight]
    exact hEvery

end
end ConvexLean.PolygonVisibility.MonotoneStatus
