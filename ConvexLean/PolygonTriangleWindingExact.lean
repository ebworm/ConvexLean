import ConvexLean.PolygonTraceOrientationSeed
import ConvexLean.PolygonFunnelConformingLinks
import ConvexLean.AreaConformGeometry
import ConvexLean.PolygonMonotoneBoundaryWeight
import ConvexLean.PolygonTriangulationBoundaryIncidence

/-! A clockwise triangular boundary contributes one exactly inside the
triangle, at every point off its three sides. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open Projection (triangle mem_triangle_iff mem_interior_triangle_iff)
open scoped Topology BigOperators Classical

noncomputable section

variable {n : ℕ} {P : Input n}

theorem edgeWeight_reversed {a b : Point} (hDx : b.1 ≠ a.1) (z : Point) :
    edgeWeight b a z = -edgeWeight a b z := by
  have hHeight : height b a z.1 = height a b z.1 := by
    have hSlope := slope_mul_dx (a := a) (b := b) hDx
    unfold height
    rw [← slope_symm a b]
    linear_combination -hSlope
  unfold edgeWeight
  rw [hHeight]
  split
  · ring
  · simp

private theorem trace_winding_zero_right_of_support (K : Trace n)
    (hX : Function.Injective fun i => (P.pt i).1) (a b : Point)
    (hBound : ∀ w ∈ K.support P, 0 ≤ orient a b w)
    {z : Point} (hz : orient a b z < 0) : K.winding P z = 0 := by
  let d : Point := (b.2-a.2,a.1-b.1)
  let c := d.1*a.1+d.2*a.2
  have hLinear (w : Point) : d.1*w.1+d.2*w.2-c = -orient a b w := by
    unfold d c orient
    dsimp only
    ring
  apply K.winding_zero_beyond_support hX d (c := c)
  · intro w hw
    change d.1*w.1+d.2*w.2 ≤ c
    linarith [hBound w hw,hLinear w]
  · change c < d.1*z.1+d.2*z.2
    linarith [hLinear z]

private def triangleTrace (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Trace n :=
  ParentJournal.Trace.ofCycle [a,b,c] (by simp [hab,hac,hbc]) (by simp)

private theorem triangleTrace_edges {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {e : Fin n × Fin n} :
    e ∈ (triangleTrace a b c hab hac hbc).edges ↔ e = (a,b) ∨ e = (b,c) ∨ e = (c,a) := by
  rw [triangleTrace,ParentJournal.Trace.mem_ofCycle_edges]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

private theorem triangleTrace_support {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (triangleTrace a b c hab hac hbc).support P =
      segment ℝ (P.pt a) (P.pt b) ∪ segment ℝ (P.pt b) (P.pt c) ∪ segment ℝ (P.pt c) (P.pt a) := by
  ext x
  constructor
  · rintro ⟨e,he,hSeg⟩
    rcases (triangleTrace_edges hab hac hbc).mp he with rfl | rfl | rfl
    · exact Or.inl (Or.inl hSeg)
    · exact Or.inl (Or.inr hSeg)
    · exact Or.inr hSeg
  · rintro ((h | h) | h)
    · exact ⟨(a,b),(triangleTrace_edges hab hac hbc).mpr (Or.inl rfl),h⟩
    · exact ⟨(b,c),(triangleTrace_edges hab hac hbc).mpr (Or.inr (Or.inl rfl)),h⟩
    · exact ⟨(c,a),(triangleTrace_edges hab hac hbc).mpr (Or.inr (Or.inr rfl)),h⟩

private theorem triangleTrace_isolated {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hPos : 0 < orient (P.pt a) (P.pt b) (P.pt c)) : (triangleTrace a b c hab hac hbc).Isolated P := by
  have hBC : 0 < orient (P.pt b) (P.pt c) (P.pt a) := by rwa [← orient_cycle]
  have hCA : 0 < orient (P.pt c) (P.pt a) (P.pt b) := by rw [← orient_cycle]; exact hBC
  intro e he z hz f hf hNe hfOn
  rcases (triangleTrace_edges hab hac hbc).mp he with rfl | rfl | rfl <;>
    rcases (triangleTrace_edges hab hac hbc).mp hf with rfl | rfl | rfl
  · exact hNe rfl
  · exact (AreaPointLocation.open_side_signs hPos hz).2.1.ne' (segment_collinear hfOn)
  · exact (AreaPointLocation.open_side_signs hPos hz).2.2.ne' (segment_collinear hfOn)
  · exact (AreaPointLocation.open_side_signs hBC hz).2.2.ne' (segment_collinear hfOn)
  · exact hNe rfl
  · exact (AreaPointLocation.open_side_signs hBC hz).2.1.ne' (segment_collinear hfOn)
  · exact (AreaPointLocation.open_side_signs hCA hz).2.1.ne' (segment_collinear hfOn)
  · exact (AreaPointLocation.open_side_signs hCA hz).2.2.ne' (segment_collinear hfOn)
  · exact hNe rfl

private theorem triangleTrace_winding_eq_weight {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (z : Point) :
    (triangleTrace a b c hab hac hbc).winding P z =
      edgeWeight (P.pt a) (P.pt b) z+edgeWeight (P.pt b) (P.pt c) z+edgeWeight (P.pt c) (P.pt a) z := by
  have hEdges : (triangleTrace a b c hab hac hbc).edges = {(a,b),(b,c),(c,a)} := by
    ext e
    rw [triangleTrace_edges hab hac hbc]
    simp
  have ha : (a,b) ∉ ({(b,c),(c,a)} : Finset (Fin n × Fin n)) := by simp [hab,hac]
  have hb : (b,c) ∉ ({(c,a)} : Finset (Fin n × Fin n)) := by simp [hbc]
  rw [Trace.winding,hEdges,Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_singleton]
  dsimp only
  omega

private theorem triangleTrace_winding_outside {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hPos : 0 < orient (P.pt a) (P.pt b) (P.pt c)) {z : Point}
    (hz : z ∉ triangle (P.pt a) (P.pt b) (P.pt c)) :
    (triangleTrace a b c hab hac hbc).winding P z = 0 := by
  let K := triangleTrace a b c hab hac hbc
  have hIn : K.support P ⊆ triangle (P.pt a) (P.pt b) (P.pt c) := by
    rw [triangleTrace_support hab hac hbc]
    exact Set.union_subset
      (Set.union_subset ((convex_convexHull ℝ _).segment_subset (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp)))
        ((convex_convexHull ℝ _).segment_subset (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))))
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp)))
  have hSpec (w : Point) (hw : w ∈ K.support P) := (mem_triangle_iff hPos).mp (hIn hw)
  have hn := mt (mem_triangle_iff hPos).mpr hz
  push Not at hn
  by_cases hAB : orient (P.pt a) (P.pt b) z < 0
  · exact trace_winding_zero_right_of_support K hX _ _ (fun w hw => (hSpec w hw).1) hAB
  · by_cases hBC : orient (P.pt b) (P.pt c) z < 0
    · exact trace_winding_zero_right_of_support K hX _ _ (fun w hw => (hSpec w hw).2.1) hBC
    · exact trace_winding_zero_right_of_support K hX _ _ (fun w hw => (hSpec w hw).2.2)
        (hn (le_of_not_gt hAB) (le_of_not_gt hBC))

private theorem triangleTrace_winding_inside {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hX : Function.Injective fun i => (P.pt i).1)
    (hPos : 0 < orient (P.pt a) (P.pt b) (P.pt c)) {z : Point}
    (hz : z ∈ interior (triangle (P.pt a) (P.pt b) (P.pt c))) :
    (triangleTrace a b c hab hac hbc).winding P z = -1 := by
  let K := triangleTrace a b c hab hac hbc
  let A := P.pt a
  let B := P.pt b
  let C := P.pt c
  have hOff : interior (triangle A B C) ⊆ (K.support P)ᶜ := by
    intro w hw hSupp
    obtain ⟨hAB,hBC,hCA⟩ := (mem_interior_triangle_iff hPos).mp hw
    rw [triangleTrace_support hab hac hbc] at hSupp
    rcases hSupp with (h | h) | h
    · exact hAB.ne' (segment_collinear h)
    · exact hBC.ne' (segment_collinear h)
    · exact hCA.ne' (segment_collinear h)
  obtain ⟨x,hx,hGeneric⟩ := generic_open_edge_point hX hab
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hx)
  have he : (a,b) ∈ K.edges := (triangleTrace_edges hab hac hbc).mpr (Or.inl rfl)
  obtain ⟨r,hr,hJump⟩ := K.open_edge_winding_jump_exact hX
    (triangleTrace_isolated hab hac hbc hPos) he hx hGeneric
  obtain ⟨s,hs,hNear⟩ := ParentJournal.FunnelTraversal.triangle_interior_near_open_base hPos hx
  let d := min r s/2
  have hm := lt_min hr hs
  have hd : 0 < d := half_pos hm
  have hSmall := half_lt_self hm
  have hR : d < r := hSmall.trans_le (min_le_left _ _)
  have hS : d < s := hSmall.trans_le (min_le_right _ _)
  let low : Point := (x.1,x.2-d)
  let high : Point := (x.1,x.2+d)
  have hLow : orient A B low = (B.1-A.1)*(-d) := by
    rw [orient_vertical_move hLine (show low.1 = x.1 from rfl)]
    congr 1
    dsimp [low]
    ring
  have hHigh : orient A B high = (B.1-A.1)*d := by
    rw [orient_vertical_move hLine (show high.1 = x.1 from rfl)]
    congr 1
    dsimp [high]
    ring
  have hConst (w : Point) (hw : w ∈ interior (triangle A B C)) : K.winding P z = K.winding P w :=
    K.winding_constant_on hX (convex_convexHull ℝ _).interior.isPreconnected hOff hz hw
  have hEq := hJump d hd hR
  change K.winding P low = K.winding P high+(if A.1 < B.1 then 1 else -1) at hEq
  rcases lt_or_gt_of_ne (show A.1 ≠ B.1 from fun h => hab (hX h)) with hAB | hAB
  · have hp : orient A B low < 0 := by
      rw [hLow]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hAB) (neg_neg_of_pos hd)
    have hq : 0 < orient A B high := by rw [hHigh]; exact mul_pos (sub_pos.mpr hAB) hd
    have hLowOut : low ∉ triangle A B C := fun h => hp.not_ge ((mem_triangle_iff hPos).mp h).1
    rw [triangleTrace_winding_outside hab hac hbc hX hPos hLowOut,ite_eq_left hAB] at hEq
    rw [hConst high (hNear high (point_above_in_ball x hd hS) hq)]
    omega
  · have hp : 0 < orient A B low := by
      rw [hLow]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hAB) (neg_neg_of_pos hd)
    have hq : orient A B high < 0 := by rw [hHigh]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hAB) hd
    have hHighOut : high ∉ triangle A B C := fun h => hq.not_ge ((mem_triangle_iff hPos).mp h).1
    rw [triangleTrace_winding_outside hab hac hbc hX hPos hHighOut,ite_eq_right hAB.not_gt] at hEq
    rw [hConst low (hNear low (point_below_in_ball x hd hS) hp)]
    omega

theorem positive_triangle_weight (hX : Function.Injective fun i => (P.pt i).1)
    {a b c : Fin n} (hPos : 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {z : Point} (hOff :
      z ∉ segment ℝ (P.pt a) (P.pt b) ∪ segment ℝ (P.pt b) (P.pt c) ∪ segment ℝ (P.pt c) (P.pt a)) :
    edgeWeight (P.pt a) (P.pt b) z+edgeWeight (P.pt b) (P.pt c) z+edgeWeight (P.pt c) (P.pt a) z =
      if z ∈ interior (triangle (P.pt a) (P.pt b) (P.pt c)) then -1 else 0 := by
  have hab : a ≠ b := fun h => hPos.ne' (by rw [h]; simp [orient])
  have hac : a ≠ c := fun h => hPos.ne' (by rw [h]; simp [orient])
  have hbc : b ≠ c := fun h => hPos.ne' (by rw [h]; simp [orient,mul_comm])
  rw [← triangleTrace_winding_eq_weight hab hac hbc]
  split
  · rename_i h
    exact triangleTrace_winding_inside hab hac hbc hX hPos h
  · rename_i h
    exact triangleTrace_winding_outside hab hac hbc hX hPos
      (fun hz => hOff (frontier_triangle hPos ((mem_frontier_iff_notMem_interior hz).mpr h)))

theorem clockwise_triangle_weight (hX : Function.Injective fun i => (P.pt i).1)
    {a b c : Fin n} (hNeg : orient (P.pt a) (P.pt b) (P.pt c) < 0)
    {z : Point} (hOff :
      z ∉ segment ℝ (P.pt a) (P.pt b) ∪ segment ℝ (P.pt b) (P.pt c) ∪ segment ℝ (P.pt c) (P.pt a)) :
    edgeWeight (P.pt a) (P.pt b) z+edgeWeight (P.pt b) (P.pt c) z+edgeWeight (P.pt c) (P.pt a) z =
      if z ∈ interior (triangle (P.pt a) (P.pt b) (P.pt c)) then 1 else 0 := by
  have hPos : 0 < orient (P.pt b) (P.pt a) (P.pt c) := by rw [orient_swap]; exact neg_pos.mpr hNeg
  have hab : a ≠ b := fun h => hPos.ne' (by rw [h]; simp [orient])
  have hac : a ≠ c := fun h => hPos.ne' (by rw [h]; simp [orient,mul_comm])
  have hbc : b ≠ c := fun h => hPos.ne' (by rw [h]; simp [orient])
  have hz :
      z ∉ segment ℝ (P.pt b) (P.pt a) ∪ segment ℝ (P.pt a) (P.pt c) ∪ segment ℝ (P.pt c) (P.pt b) := by
    rw [segment_symm ℝ (P.pt b) (P.pt a),segment_symm ℝ (P.pt a) (P.pt c),segment_symm ℝ (P.pt c) (P.pt b)]
    rintro ((h | h) | h)
    · exact hOff (Or.inl (Or.inl h))
    · exact hOff (Or.inr h)
    · exact hOff (Or.inl (Or.inr h))
  have h := positive_triangle_weight hX hPos hz
  rw [ParentJournal.FunnelTraversal.triangle_swap_first,
    edgeWeight_reversed (a := P.pt a) (b := P.pt b) (fun he => hab (hX he.symm)),
    edgeWeight_reversed (a := P.pt c) (b := P.pt a) (fun he => hac (hX he)),
    edgeWeight_reversed (a := P.pt b) (b := P.pt c) (fun he => hbc (hX he.symm))] at h
  by_cases hInt : z ∈ interior (triangle (P.pt a) (P.pt b) (P.pt c)) <;> simp [hInt] at h ⊢ <;> omega

end

end ConvexLean.PolygonVisibility.PolygonWinding
