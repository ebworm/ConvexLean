import ConvexLean.PolygonMonotoneEventGeometry

/-! At a convex horizontal extremum the incident forward side is below the
incident backward side. A band cannot bypass either side at a finish. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

private theorem height_rebase_right {a b : Point} (h : b.1 ≠ a.1) (x : ℝ) :
    height a b x = b.2+slope a b*(x-b.1) := by
  have he := height_right h
  unfold height at he ⊢
  linear_combination he

theorem start_outgoing_below_incoming {p z q : Point}
    (hp : z.1 < p.1) (hq : z.1 < q.1) (hTurn : 0 < orient p z q) {x : ℝ} (hx : z.1 < x) :
    height z q x < height p z x := by
  have hAtQ : q.2 < height p z q.1 := by
    rw [orient_eq_height hp.ne] at hTurn
    by_contra! h
    exact hTurn.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.le) (sub_nonneg.mpr h))
  have hY : q.2 = z.2+slope z q*(q.1-z.1) := (height_right hq.ne').symm
  rw [height_rebase_right hp.ne q.1,hY] at hAtQ
  have hSlope : slope z q < slope p z := by
    by_contra! h
    linarith only [hAtQ,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hq.le)]
  rw [height_rebase_right hp.ne x,height]
  linarith only [mul_lt_mul_of_pos_right hSlope (sub_pos.mpr hx)]

theorem finish_incoming_below_outgoing {p z q : Point}
    (hp : p.1 < z.1) (hq : q.1 < z.1) (hTurn : 0 < orient p z q) {x : ℝ} (hx : x < z.1) :
    height p z x < height z q x := by
  have hAtQ : height p z q.1 < q.2 := by
    rw [orient_eq_height hp.ne'] at hTurn
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hp)).mp hTurn)
  have hY : q.2 = z.2+slope z q*(q.1-z.1) := (height_right hq.ne).symm
  rw [height_rebase_right hp.ne' q.1,hY] at hAtQ
  have hSlope : slope z q < slope p z :=
    (mul_lt_mul_right_of_neg (sub_neg.mpr hq)).mp (by linarith)
  rw [height_rebase_right hp.ne' x,height]
  linarith only [mul_lt_mul_of_neg_right hSlope (sub_neg.mpr hx)]

theorem lower_finish_has_no_gap_above (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (v : Fin n)
    (hFinish : monotoneVertexKind P B.next v = .finish) {lo : ℝ} {a b : Point} (hLo : lo < (P.pt v).1)
    (hBand : helperBand lo (P.pt v).1 (P.pt (B.next.symm v)) (P.pt v) a b ⊆ R) :
    height a b (P.pt v).1 ≤ (P.pt v).2 := by
  let z := P.pt v
  let p := P.pt (B.next.symm v)
  let q := P.pt (B.next v)
  have hSign := monotoneVertexKind_signature B hGP hX v
  simp only [hFinish] at hSign
  obtain ⟨hp,hq,hTurn⟩ : p.1 < z.1 ∧ q.1 < z.1 ∧ 0 < orient p z q := hSign
  by_contra! hHigh
  let U : Set ℝ := {x | height z q x < height a b x}
  have hCont (p q : Point) : Continuous (height p q) := by unfold height; fun_prop
  have hU : IsOpen U := isOpen_lt (hCont z q) (hCont a b)
  have hzU : z.1 ∈ U := by change height z q z.1 < height a b z.1; rwa [height_left]
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  let t := max (z.1-r) (max lo q.1)
  have ht : t < z.1 := max_lt (by linarith) (max_lt hLo hq)
  let x := (t+z.1)/2
  have hTx : t < x := by dsimp [x]; linarith
  have hx : x < z.1 := by dsimp [x]; linarith
  have hNear : x ∈ Metric.ball z.1 r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hx)]
    have hDist := (le_max_left (z.1-r) (max lo q.1)).trans_lt hTx
    linarith
  have hLX : lo < x := ((le_max_left _ _).trans (le_max_right (z.1-r) _)).trans_lt hTx
  have hQX : q.1 < x := ((le_max_right _ _).trans (le_max_right (z.1-r) _)).trans_lt hTx
  have hIn : (x,height z q x) ∈ interior R := helperBand_interior hBand hLX hx
    (finish_incoming_below_outgoing hp hq hTurn hx) (hBall hNear)
  have hEdge : (x,height z q x) ∈ segment ℝ z q := by
    have hSwap : height z q x = height q z x := by
      unfold height
      rw [← slope_symm z q]
      linear_combination slope_mul_dx hq.ne
    rw [hSwap,segment_symm]
    exact vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hq hQX.le hx.le
  exact Set.disjoint_left.mp disjoint_interior_frontier hIn (S.onFrontier _ (B.outgoing v) hEdge)

end

end ConvexLean.PolygonVisibility.MonotoneStatus
