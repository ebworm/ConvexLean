import ConvexLean.PolygonFunnelMaskedPivot

/-! A nonzero left winding forbids a supporting line at a reflex corner.
This confines exposed funnel vertices to the cusp and portal endpoints. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology BigOperators
open ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

private def dot (dir p : Point) : ℝ := dir.1*p.1+dir.2*p.2

private theorem dot_combo (dir a b : Point) (s t : ℝ) :
    dot dir (s • a+t • b) = s*dot dir a+t*dot dir b := by
  unfold dot
  change dir.1*(s*a.1+t*b.1)+dir.2*(s*a.2+t*b.2) = _
  ring

private theorem winding_zero_far_right (K : Trace n) {z : Point}
    (hz : ∀ i, (P.pt i).1 < z.1) : K.winding P z = 0 := by
  unfold Trace.winding
  apply Finset.sum_eq_zero
  intro e _
  change (if z.2 < height (P.pt e.1) (P.pt e.2) z.1 then
    (if (P.pt e.1).1 ≤ z.1 then (1 : ℤ) else 0) -
      (if (P.pt e.2).1 ≤ z.1 then 1 else 0) else 0) = 0
  simp [(hz e.1).le,(hz e.2).le]

private theorem anchor_in_open_halfspace (dir : Point) {c : ℝ} {x : Point}
    (hx : c < dot dir x) :
    ∃ z : Point, c < dot dir z ∧
      ((∀ i, z.1 < (P.pt i).1) ∨ (∀ i, (P.pt i).1 < z.1)) := by
  obtain ⟨lo,hLo⟩ := (Set.finite_range (fun i => (P.pt i).1)).bddBelow
  obtain ⟨hi,hHi⟩ := (Set.finite_range (fun i => (P.pt i).1)).bddAbove
  have hLow (i : Fin n) : lo-1 < (P.pt i).1 := by
    have h := hLo (Set.mem_range_self i)
    linarith
  have hHigh (i : Fin n) : (P.pt i).1 < hi+1 := by
    have h := hHi (Set.mem_range_self i)
    linarith
  by_cases hY : dir.2 = 0
  · change c < dir.1*x.1+dir.2*x.2 at hx
    rw [hY,zero_mul,add_zero] at hx
    by_cases hPos : 0 ≤ dir.1
    · let z : Point := (max x.1 (hi+1),0)
      have hX : x.1 ≤ z.1 := le_max_left _ _
      have hLift := mul_le_mul_of_nonneg_left hX hPos
      refine ⟨z,?_,Or.inr (fun i => (hHigh i).trans_le (le_max_right _ _))⟩
      simpa [dot,hY] using hx.trans_le hLift
    · let z : Point := (min x.1 (lo-1),0)
      have hX : z.1 ≤ x.1 := min_le_left _ _
      have hLift := mul_le_mul_of_nonpos_left hX (le_of_not_ge hPos)
      refine ⟨z,?_,Or.inl (fun i => (min_le_right _ _).trans_lt (hLow i))⟩
      simpa [dot,hY] using hx.trans_le hLift
  · let z : Point := (lo-1,(c-dir.1*(lo-1)+1)/dir.2)
    have hValue : dot dir z = c+1 := by
      change dir.1*(lo-1)+dir.2*((c-dir.1*(lo-1)+1)/dir.2) = c+1
      field_simp
      <;> ring
    exact ⟨z,by rw [hValue]; linarith,Or.inl hLow⟩

/-- The winding of a trace vanishes beyond every linear bound of its support. -/
theorem Trace.winding_zero_beyond_support (K : Trace n)
    (hX : Function.Injective fun u => (P.pt u).1) (dir : Point) {c : ℝ}
    (hBound : ∀ w ∈ K.support P, dot dir w ≤ c) {x : Point} (hx : c < dot dir x) :
    K.winding P x = 0 := by
  let H : Set Point := {z | c < dot dir z}
  have hConvex : Convex ℝ H := by
    intro u hu v hv s t hs ht hSum
    change c < dot dir (s • u+t • v)
    rw [dot_combo]
    have hu' : c < dot dir u := hu
    have hv' : c < dot dir v := hv
    calc
      c < min (dot dir u) (dot dir v) := lt_min hu' hv'
      _ = s*min (dot dir u) (dot dir v)+t*min (dot dir u) (dot dir v) := by rw [← add_mul,hSum,one_mul]
      _ ≤ s*dot dir u+t*dot dir v :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  have hOff : H ⊆ (K.support P)ᶜ := fun w hw h => (not_lt_of_ge (hBound w h)) hw
  obtain ⟨z,hz,hFar⟩ := anchor_in_open_halfspace dir hx
  exact (K.winding_constant_on hX hConvex.isPreconnected hOff hx hz).trans
    (hFar.elim (K.winding_zero_far_left (P := P)) (winding_zero_far_right K))

private theorem reflex_wedge_has_value (K : Trace n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {a v b : Fin n}
    (hA : (a,v) ∈ K.edges) (hB : (v,b) ∈ K.edges)
    (hReflex : orient (P.pt a) (P.pt v) (P.pt b) < 0)
    {value : ℤ} (hValue : K.LeftEdgeWinding P (a,v) value) :
    ∃ r > (0 : ℝ), ∀ x ∈ leftCornerWedge (P.pt a) (P.pt v) (P.pt b) r, K.winding P x = value := by
  let A := P.pt a
  let V := P.pt v
  let B := P.pt b
  obtain ⟨r,hr,hBall⟩ := K.corner_ball_avoids_other_edges hGP hA hB
  obtain ⟨z,hz,_,_,hNear,_⟩ := open_edge_samples_near_corner A V B hr
  obtain ⟨ρ,hρ,hGerm⟩ := hValue z hz
  let y := (2 : ℝ) • V - B
  have hPos : 0 < orient A V y := by
    have hEq : orient A V y = -orient A V B := by unfold y orient; dsimp; ring
    rw [hEq]
    exact neg_pos.mpr hReflex
  have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hz)
  let N := Metric.ball V r ∩ Metric.ball z ρ
  have hN : N ∈ 𝓝 z := Filter.inter_mem (Metric.isOpen_ball.mem_nhds hNear) (Metric.ball_mem_nhds z hρ)
  obtain ⟨w,hw,hSide⟩ := left_halfball_reaches hZero hPos hN
  have hWedge : w ∈ leftCornerWedge A V B r := by
    rw [leftCornerWedge,if_neg hReflex.not_gt]
    exact ⟨hw.1,Or.inl hSide⟩
  exact ⟨r,hr,fun x hx => (K.winding_constant_on_left_corner hX hReflex.ne hr hBall hx hWedge).trans
    (hGerm w hw.2 hSide)⟩

/-- A supporting linear functional cannot strictly expose a reflex arm
vertex, because its nonzero left wedge reaches beyond the support line. -/
theorem Trace.reflex_corner_not_strictly_exposed (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {a v b : Fin n} (hA : (a,v) ∈ K.edges) (hB : (v,b) ∈ K.edges)
    (hReflex : orient (P.pt a) (P.pt v) (P.pt b) < 0)
    {value : ℤ} (hValue : K.LeftEdgeWinding P (a,v) value) (hNonzero : value ≠ 0)
    (dir : Point) (hLower : dot dir (P.pt a) < dot dir (P.pt v)) :
    ∃ w ∈ K.support P, dot dir (P.pt v) < dot dir w := by
  by_contra! hBound
  let A := P.pt a
  let V := P.pt v
  let B := P.pt b
  let y := (2 : ℝ) • V - A
  have hOut : dot dir V < dot dir y := by
    have hEq : dot dir y = 2*dot dir V-dot dir A := by unfold y dot; dsimp; ring
    rw [hEq]
    linarith
  have hPos : 0 < orient V B y := by
    have hEq : orient V B y = -orient V B A := by unfold y orient; dsimp; ring
    rw [hEq,← orient_cycle A V B]
    exact neg_pos.mpr hReflex
  obtain ⟨r,hr,hWinding⟩ := reflex_wedge_has_value K hGP hX hA hB hReflex hValue
  have hClosure : V ∈ closure (openSegment ℝ V y) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ V y)
  obtain ⟨w,hw,hSeg⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds V hr)
  have hPosW : 0 < orient V B w := by
    obtain ⟨s,t,_,ht,hSum,rfl⟩ := hSeg
    have hZero : orient V B V = 0 := by simp [orient]
    rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,zero_add]
    exact mul_pos ht hPos
  have hW : dot dir V < dot dir w := by
    obtain ⟨s,t,_,ht,hSum,rfl⟩ := hSeg
    rw [dot_combo]
    nlinarith only [mul_pos ht (sub_pos.mpr hOut),show s*dot dir V+t*dot dir V=dot dir V by
      linear_combination dot dir V*hSum]
  have hWedge : w ∈ leftCornerWedge A V B r := by
    rw [leftCornerWedge,if_neg hReflex.not_gt]
    exact ⟨hw,Or.inr hPosW⟩
  exact hNonzero ((hWinding w hWedge).symm.trans (K.winding_zero_beyond_support hX dir hBound hW))

/-- A reflex corner cannot maximize any nonconstant linear projection over
the trace. At least one incident edge can be extended beyond the proposed
supporting line while remaining in the wound wedge. -/
theorem Trace.reflex_corner_not_projection_max (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {a v b : Fin n} (hA : (a,v) ∈ K.edges) (hB : (v,b) ∈ K.edges)
    (hReflex : orient (P.pt a) (P.pt v) (P.pt b) < 0)
    {value : ℤ} (hValue : K.LeftEdgeWinding P (a,v) value) (hNonzero : value ≠ 0)
    (dir : Point) (hDir : dir ≠ (0,0)) :
    ∃ w ∈ K.support P, dir.1*(P.pt v).1+dir.2*(P.pt v).2 < dir.1*w.1+dir.2*w.2 := by
  change ∃ w ∈ K.support P, dot dir (P.pt v) < dot dir w
  by_contra! hBound
  let A := P.pt a
  let V := P.pt v
  let B := P.pt b
  have hA₀ : dot dir A ≤ dot dir V := hBound A ⟨(a,v),hA,left_mem_segment ℝ A V⟩
  have hB₀ : dot dir B ≤ dot dir V := hBound B ⟨(v,b),hB,right_mem_segment ℝ V B⟩
  by_cases hALower : dot dir A < dot dir V
  · obtain ⟨w,hw,hBeyond⟩ := K.reflex_corner_not_strictly_exposed hGP hX hA hB hReflex
      hValue hNonzero dir hALower
    exact (not_lt_of_ge (hBound w hw)) hBeyond
  have hBLower : dot dir B < dot dir V := by
    by_contra! hNot
    have hFirst := le_antisymm hA₀ (le_of_not_gt hALower)
    have hSecond := le_antisymm hB₀ hNot
    have hDX : dir.1*orient A V B = 0 := by
      unfold dot at hFirst hSecond
      unfold orient
      linear_combination (A.2-V.2)*hSecond - (B.2-V.2)*hFirst
    have hDY : dir.2*orient A V B = 0 := by
      unfold dot at hFirst hSecond
      unfold orient
      linear_combination (B.1-V.1)*hFirst - (A.1-V.1)*hSecond
    exact hDir (Prod.ext ((mul_eq_zero.mp hDX).resolve_right hReflex.ne)
      ((mul_eq_zero.mp hDY).resolve_right hReflex.ne))
  let y := (2 : ℝ) • V - B
  have hOut : dot dir V < dot dir y := by
    have hEq : dot dir y = 2*dot dir V-dot dir B := by unfold y dot; dsimp; ring
    rw [hEq]
    linarith
  have hPos : 0 < orient A V y := by
    have hEq : orient A V y = -orient A V B := by unfold y orient; dsimp; ring
    rw [hEq]
    exact neg_pos.mpr hReflex
  obtain ⟨r,hr,hWinding⟩ := reflex_wedge_has_value K hGP hX hA hB hReflex hValue
  have hClosure : V ∈ closure (openSegment ℝ V y) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ V y)
  obtain ⟨w,hw,hSeg⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds V hr)
  have hPosW : 0 < orient A V w := by
    obtain ⟨s,t,_,ht,hSum,rfl⟩ := hSeg
    have hZero : orient A V V = 0 := by simp [orient,mul_comm]
    rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,zero_add]
    exact mul_pos ht hPos
  have hW : dot dir V < dot dir w := by
    obtain ⟨s,t,_,ht,hSum,rfl⟩ := hSeg
    rw [dot_combo]
    nlinarith only [mul_pos ht (sub_pos.mpr hOut),show s*dot dir V+t*dot dir V=dot dir V by
      linear_combination dot dir V*hSum]
  have hWedge : w ∈ leftCornerWedge A V B r := by
    rw [leftCornerWedge,if_neg hReflex.not_gt]
    exact ⟨hw,Or.inl hPosW⟩
  exact hNonzero ((hWinding w hWedge).symm.trans (K.winding_zero_beyond_support hX dir hBound hW))

end

end ConvexLean.PolygonVisibility.PolygonWinding
