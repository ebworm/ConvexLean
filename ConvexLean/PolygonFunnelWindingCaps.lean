import ConvexLean.PolygonFunnelWinding

/-! The two local sides of an isolated portal carry distinct winding values. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n}

theorem convex_strict_orientation (a b : Point) : Convex ℝ {w | 0 < orient a b w} := by
  intro x hx y hy r s hr hs hSum
  change 0 < orient a b (r • x + s • y)
  rw [orientation_combination _ _ _ _ hSum]
  change 0 < orient a b x at hx
  change 0 < orient a b y at hy
  let m := min (orient a b x) (orient a b y)
  calc
    0 < m := lt_min hx hy
    _ = r*m+s*m := by rw [← add_mul,hSum,one_mul]
    _ ≤ r*orient a b x + s*orient a b y :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)

/-- At a regular isolated point of a trace edge, each neighborhood contains
two opposite-side samples with different winding. -/
theorem Trace.opposite_winding_samples (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    {e : Fin n × Fin n} (he : e ∈ K.edges) {z : Point}
    (hlo : min (P.pt e.1).1 (P.pt e.2).1 < z.1) (hhi : z.1 < max (P.pt e.1).1 (P.pt e.2).1)
    (hOn : z.2 = height (P.pt e.1) (P.pt e.2) z.1) (hVertex : ∀ u, z.1 ≠ (P.pt u).1)
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {r : ℝ} (hr : 0 < r) :
    ∃ pos ∈ Metric.ball z r, ∃ neg ∈ Metric.ball z r,
      0 < orient (P.pt e.1) (P.pt e.2) pos ∧ orient (P.pt e.1) (P.pt e.2) neg < 0 ∧
      K.winding P pos ≠ K.winding P neg := by
  obtain ⟨ε,hε,hJump⟩ := K.winding_jump hX he hlo hhi hOn hVertex hOnly
  let δ := min ε r / 2
  have hδ : 0 < δ := half_pos (lt_min hε hr)
  have hδE : δ < ε := (half_lt_self (lt_min hε hr)).trans_le (min_le_left _ _)
  have hδR : δ < r := (half_lt_self (lt_min hε hr)).trans_le (min_le_right _ _)
  let low : Point := (z.1,z.2-δ)
  let high : Point := (z.1,z.2+δ)
  have hLowDist : dist low z = δ := by
    simp only [low,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero]
    rw [show z.2-δ-z.2 = -δ by ring,abs_neg,abs_of_pos hδ,max_eq_right hδ.le]
  have hHighDist : dist high z = δ := by
    simp only [high,Prod.dist_eq,Real.dist_eq,sub_self,abs_zero]
    rw [show z.2+δ-z.2 = δ by ring,abs_of_pos hδ,max_eq_right hδ.le]
  have hLowNear {ρ : ℝ} (h : δ < ρ) : low ∈ Metric.ball z ρ := by simpa [hLowDist,Metric.mem_ball] using h
  have hHighNear {ρ : ℝ} (h : δ < ρ) : high ∈ Metric.ball z ρ := by simpa [hHighDist,Metric.mem_ball] using h
  have hLowY : low.2 < z.2 := by dsimp [low]; linarith
  have hHighY : z.2 < high.2 := by dsimp [high]; linarith
  have hDistinct : (P.pt e.2).1 ≠ (P.pt e.1).1 := fun h => K.distinct e he (hX h.symm)
  have hLow : orient (P.pt e.1) (P.pt e.2) low = ((P.pt e.2).1-(P.pt e.1).1) * (-δ) := by
    rw [orient_eq_height hDistinct]
    change _ * (z.2-δ-height (P.pt e.1) (P.pt e.2) z.1) = _
    rw [← hOn]
    ring
  have hHigh : orient (P.pt e.1) (P.pt e.2) high = ((P.pt e.2).1-(P.pt e.1).1) * δ := by
    rw [orient_eq_height hDistinct]
    change _ * (z.2+δ-height (P.pt e.1) (P.pt e.2) z.1) = _
    rw [← hOn]
    ring
  have hWinding := hJump low (hLowNear hδE) high (hHighNear hδE) rfl rfl hLowY hHighY
  rcases lt_or_gt_of_ne hDistinct with hDx | hDx
  · exact ⟨low,hLowNear hδR,high,hHighNear hδR,
      hLow.symm ▸ mul_pos_of_neg_of_neg (sub_neg.mpr hDx) (neg_neg_of_pos hδ),
      hHigh.symm ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hDx) hδ,hWinding⟩
  · exact ⟨high,hHighNear hδR,low,hLowNear hδR,
      hHigh.symm ▸ mul_pos (sub_pos.mpr hDx) hδ,
      hLow.symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hDx) (neg_neg_of_pos hδ),hWinding.symm⟩

/-- Winding is constant in each open half-ball when the trace in the ball lies
on the separating line. -/
theorem Trace.halfball_windings_of_samples (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    {e : Fin n × Fin n} {z : Point} {r : ℝ}
    (hSupport : ∀ w ∈ Metric.ball z r, w ∈ K.support P → orient (P.pt e.1) (P.pt e.2) w = 0)
    (hSamples : ∃ pos ∈ Metric.ball z r, ∃ neg ∈ Metric.ball z r,
      0 < orient (P.pt e.1) (P.pt e.2) pos ∧ orient (P.pt e.1) (P.pt e.2) neg < 0 ∧
      K.winding P pos ≠ K.winding P neg) :
    ∃ upper lower : ℤ, upper ≠ lower ∧
      (∀ w ∈ Metric.ball z r, 0 < orient (P.pt e.1) (P.pt e.2) w → K.winding P w = upper) ∧
      ∀ w ∈ Metric.ball z r, orient (P.pt e.1) (P.pt e.2) w < 0 → K.winding P w = lower := by
  let a := P.pt e.1
  let b := P.pt e.2
  let posCap := Metric.ball z r ∩ {w | 0 < orient a b w}
  let negCap := Metric.ball z r ∩ {w | 0 < orient b a w}
  have hNeg {w : Point} : orient a b w < 0 → 0 < orient b a w := by
    rw [orient_swap a b]
    exact neg_lt_zero.mp
  obtain ⟨pos,hPos,neg,hNegBall,hPosSign,hNegSign,hWind⟩ := hSamples
  have hPosConn := ((point_ball_convex z r).inter (convex_strict_orientation a b)).isPreconnected
  have hNegConn := ((point_ball_convex z r).inter (convex_strict_orientation b a)).isPreconnected
  have hPosOff : posCap ⊆ (K.support P)ᶜ := by
    intro w hw hOnTrace
    exact (show 0 < orient a b w from hw.2).ne' (hSupport w hw.1 hOnTrace)
  have hNegOff : negCap ⊆ (K.support P)ᶜ := by
    intro w hw hOnTrace
    have hEq := hSupport w hw.1 hOnTrace
    change orient a b w = 0 at hEq
    have hEq' : orient b a w = 0 := by rw [orient_swap b a,hEq,neg_zero]
    exact (show 0 < orient b a w from hw.2).ne' hEq'
  exact ⟨K.winding P pos,K.winding P neg,hWind,
    fun w hw hs => K.winding_constant_on hX hPosConn hPosOff ⟨hw,hs⟩ ⟨hPos,hPosSign⟩,
    fun w hw hs => K.winding_constant_on hX hNegConn hNegOff ⟨hw,hNeg hs⟩ ⟨hNegBall,hNeg hNegSign⟩⟩

/-- Near a regular portal with no other trace edge in the ball, winding is
constant on each open half-ball and the two constants differ. -/
theorem Trace.portal_halfball_windings (K : Trace n) (hX : Function.Injective fun p => (P.pt p).1)
    {e : Fin n × Fin n} (he : e ∈ K.edges) {z : Point}
    (hlo : min (P.pt e.1).1 (P.pt e.2).1 < z.1) (hhi : z.1 < max (P.pt e.1).1 (P.pt e.2).1)
    (hOn : z.2 = height (P.pt e.1) (P.pt e.2) z.1) (hVertex : ∀ u, z.1 ≠ (P.pt u).1)
    (hOnly : ∀ f ∈ K.edges, f ≠ e → z ∉ segment ℝ (P.pt f.1) (P.pt f.2))
    {r : ℝ} (hr : 0 < r)
    (hSupport : ∀ w ∈ Metric.ball z r, w ∈ K.support P → orient (P.pt e.1) (P.pt e.2) w = 0) :
    ∃ upper lower : ℤ, upper ≠ lower ∧
      (∀ w ∈ Metric.ball z r, 0 < orient (P.pt e.1) (P.pt e.2) w → K.winding P w = upper) ∧
      ∀ w ∈ Metric.ball z r, orient (P.pt e.1) (P.pt e.2) w < 0 → K.winding P w = lower :=
  K.halfball_windings_of_samples hX hSupport (K.opposite_winding_samples hX he hlo hhi hOn hVertex hOnly hr)

end

end ConvexLean.PolygonVisibility.PolygonWinding
