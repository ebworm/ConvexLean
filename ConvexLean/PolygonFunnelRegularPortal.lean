import ConvexLean.PolygonFunnelWindingCaps

/-! A portal contact does not need a generic horizontal coordinate. A nearby
regular point on the same edge witnesses the winding of both sides. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

/-- A point off the other trace edges has a ball disjoint from all those edges. -/
theorem Trace.portal_ball_avoids_other_edges (K : Trace n) {e : Fin n × Fin n} {z : Point}
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2)) :
    ∃ δ > 0, ∀ y ∈ Metric.ball z δ, ∀ f ∈ K.edges, f ≠ e →
      y ∉ segment ℝ (P.pt f.1) (P.pt f.2) := by
  let others := {f : Fin n × Fin n // f ∈ K.edges ∧ f ≠ e}
  let support : Set Point := ⋃ f : others, segment ℝ (P.pt f.1.1) (P.pt f.1.2)
  have hClosed : IsClosed support := isClosed_iUnion_of_finite (fun _ => closed_edge_segment _ _)
  have hOff : z ∉ support := by
    intro hz
    obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hz
    exact hOnly f.1 f.2.1 f.2.2 hf
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds hOff)
  exact ⟨δ,hδ,fun y hy f hf hNe hSeg => hBall hy (Set.mem_iUnion.mpr ⟨⟨f,hf,hNe⟩,hSeg⟩)⟩

/-- At every isolated interior contact of a portal, both sides have arbitrarily
close samples whose winding values differ. -/
theorem Trace.opposite_winding_samples_at_portal (K : Trace n)
    (hX : Function.Injective fun p => (P.pt p).1) {e : Fin n × Fin n} (he : e ∈ K.edges) {z : Point}
    (hlo : min (P.pt e.1).1 (P.pt e.2).1 < z.1) (hhi : z.1 < max (P.pt e.1).1 (P.pt e.2).1)
    (hOn : z.2 = height (P.pt e.1) (P.pt e.2) z.1)
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {r : ℝ} (hr : 0 < r) :
    ∃ pos ∈ Metric.ball z r, ∃ neg ∈ Metric.ball z r,
      0 < orient (P.pt e.1) (P.pt e.2) pos ∧ orient (P.pt e.1) (P.pt e.2) neg < 0 ∧
      K.winding P pos ≠ K.winding P neg := by
  obtain ⟨δ,hδ,hOther⟩ := K.portal_ball_avoids_other_edges hOnly
  let a := P.pt e.1
  let b := P.pt e.2
  let onLine (u : ℝ) : Point := (u,height a b u)
  have hContinuous : Continuous onLine := by unfold onLine height; fun_prop
  have hSame : onLine z.1 = z := Prod.ext rfl hOn.symm
  have hz : onLine z.1 ∈ Metric.ball z (min δ (r/2)) := by
    rw [hSame]
    exact Metric.mem_ball_self (lt_min hδ (half_pos hr))
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp ((Metric.isOpen_ball.preimage hContinuous).mem_nhds hz)
  let lo := max (min a.1 b.1) (z.1-ε)
  let hi := min (max a.1 b.1) (z.1+ε)
  have hBelow : lo < z.1 := max_lt hlo (by linarith)
  have hAbove : z.1 < hi := lt_min hhi (by linarith)
  let forbidden := Finset.univ.image fun i : Fin n => (P.pt i).1
  obtain ⟨u,hu,hGeneric⟩ := (Set.Ioo_infinite (hBelow.trans hAbove)).exists_notMem_finset forbidden
  have huNear : u ∈ Metric.ball z.1 ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have hLower := (le_max_right (min a.1 b.1) (z.1-ε)).trans_lt hu.1
    have hUpper := hu.2.trans_le (min_le_right (max a.1 b.1) (z.1+ε))
    exact ⟨by linarith,by linarith⟩
  let y := onLine u
  have hy : y ∈ Metric.ball z (min δ (r/2)) := hNear huNear
  have hyOther := Metric.ball_subset_ball (min_le_left δ (r/2)) hy
  have hyHalf := Metric.ball_subset_ball (min_le_right δ (r/2)) hy
  have huLow : min a.1 b.1 < y.1 := (le_max_left _ _).trans_lt hu.1
  have huHigh : y.1 < max a.1 b.1 := hu.2.trans_le (min_le_left _ _)
  have hGenericY (i : Fin n) : y.1 ≠ (P.pt i).1 := by
    intro hEq
    apply hGeneric
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hEq.symm⟩
  obtain ⟨pos,hPosBall,neg,hNegBall,hPos,hNeg,hWind⟩ := K.opposite_winding_samples hX he
    huLow huHigh rfl hGenericY (hOther y hyOther) (half_pos hr)
  have hExpand (w : Point) (hw : w ∈ Metric.ball y (r/2)) : w ∈ Metric.ball z r := by
    change dist w y < r/2 at hw
    have hDist : dist y z < r/2 := hyHalf
    change dist w z < r
    have hTriangle := dist_triangle w y z
    linarith
  exact ⟨pos,hExpand pos hPosBall,neg,hExpand neg hNegBall,hPos,hNeg,hWind⟩

end

end ConvexLean.PolygonVisibility.PolygonWinding
