import ConvexLean.PolygonFunnelWoundRegion

/-! Vertical access to the boundary of a finite polygonal trace. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n}

theorem generic_abscissa_near (x : Point) {U : Set Point} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, ∀ i : Fin n, y.1 ≠ (P.pt i).1 := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
  let banned := Finset.univ.image fun i : Fin n => (P.pt i).1
  obtain ⟨u,hu,hAvoid⟩ :=
    (Set.Ioo_infinite (show x.1-ε < x.1+ε by linarith)).exists_notMem_finset banned
  refine ⟨(u,x.2),hBall ?_,fun i hi => hAvoid ?_⟩
  · change dist (u,x.2) x < ε
    rw [Prod.dist_eq]
    simp only [dist_self,Real.dist_eq,max_lt_iff]
    exact ⟨abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩,hε⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩

theorem vertical_fiber_preconnected (u : ℝ) {J : Set ℝ} (hJ : Convex ℝ J) :
    IsPreconnected ((fun t : ℝ => ((u,t) : Point)) '' J) :=
  hJ.isPreconnected.image _ ((continuous_const.prodMk continuous_id).continuousOn)

theorem Trace.verticalContact (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1)
    {x : Point} (hOff : x ∉ K.support P) :
    (∀ t ≥ x.2, (x.1,t) ∉ K.support P) ∨
    ∃ w ∈ K.support P, w.1 = x.1 ∧ x.2 < w.2 ∧
      ∀ t ∈ Set.Ico x.2 w.2, (x.1,t) ∉ K.support P := by
  by_cases hEmpty : ∀ t ≥ x.2, (x.1,t) ∉ K.support P
  · exact Or.inl hEmpty
  · push Not at hEmpty
    obtain ⟨t,ht,htOn⟩ := hEmpty
    let U := K.support P ∩ ((Prod.fst : Point → ℝ) ⁻¹' {x.1} ∩
      (Prod.snd : Point → ℝ) ⁻¹' Set.Ici x.2)
    have hClosed : IsClosed U := (K.support_closed P).inter
      ((isClosed_singleton.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd))
    have hCompact := (K.filled_compact hX).of_isClosed_subset hClosed
      (show U ⊆ K.filled P from fun _ hw => Or.inl hw.1)
    have hNonempty : U.Nonempty := ⟨(x.1,t),htOn,rfl,ht⟩
    obtain ⟨w,hw,hMin⟩ := hCompact.exists_isMinOn hNonempty continuous_snd.continuousOn
    have hXw : w.1 = x.1 := hw.2.1
    have hYw : x.2 < w.2 := lt_of_le_of_ne hw.2.2 fun h =>
      hOff ((Prod.ext hXw h.symm : w = x) ▸ hw.1)
    refine Or.inr ⟨w,hw.1,hXw,hYw,fun s hs hsOn => ?_⟩
    have hS : (x.1,s) ∈ U := ⟨hsOn,rfl,hs.1⟩
    exact (not_lt_of_ge ((isMinOn_iff.mp hMin) _ hS)) hs.2

theorem Trace.winding_vertical_interval (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1)
    {u : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hClear : ∀ t ∈ J, (u,t) ∉ K.support P) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    K.winding P (u,s) = K.winding P (u,t) := by
  apply K.winding_constant_on hX (vertical_fiber_preconnected u hJ)
  · rintro _ ⟨v,hv,rfl⟩
    exact hClear v hv
  · exact ⟨s,hs,rfl⟩
  · exact ⟨t,ht,rfl⟩

theorem Trace.winding_zero_on_clear_upward_ray (K : Trace n)
    (hX : Function.Injective fun i => (P.pt i).1) {x : Point}
    (hClear : ∀ t ≥ x.2, (x.1,t) ∉ K.support P) : K.winding P x = 0 := by
  obtain ⟨b,hBound⟩ := ((K.filled_compact hX).image continuous_snd).bddAbove
  let t := max x.2 (b+1)
  have hTop : K.winding P (x.1,t) = 0 := by
    apply K.winding_zero_beyond_support hX (0,1) (c := b)
    · intro w hw
      change 0*w.1+1*w.2 ≤ b
      simpa using hBound (show w.2 ∈ Prod.snd '' K.filled P from ⟨w,Or.inl hw,rfl⟩)
    · change b < 0*x.1+1*t
      simp only [zero_mul,one_mul,zero_add]
      exact (show b < b+1 by linarith).trans_le (le_max_right x.2 (b+1))
  have hFrom : x.2 ∈ Set.Ici x.2 := Set.mem_Ici.mpr le_rfl
  have hTo : t ∈ Set.Ici x.2 := Set.mem_Ici.mpr (le_max_left _ _)
  exact (K.winding_vertical_interval hX (convex_Ici x.2) hClear hFrom hTo).trans hTop

theorem point_below_in_ball (z : Point) {r d : ℝ} (hd : 0 < d) (hdr : d < r) :
    (z.1,z.2-d) ∈ Metric.ball z r := by
  change dist (z.1,z.2-d) z < r
  rw [Prod.dist_eq]
  simp only [dist_self,Real.dist_eq,max_lt_iff]
  rw [show z.2-d-z.2 = -d by ring,abs_neg,abs_of_pos hd]
  exact ⟨hd.trans hdr,hdr⟩

theorem point_above_in_ball (z : Point) {r d : ℝ} (hd : 0 < d) (hdr : d < r) :
    (z.1,z.2+d) ∈ Metric.ball z r := by
  change dist (z.1,z.2+d) z < r
  rw [Prod.dist_eq]
  simp only [dist_self,Real.dist_eq,max_lt_iff]
  rw [show z.2+d-z.2 = d by ring,abs_of_pos hd]
  exact ⟨hd.trans hdr,hdr⟩

theorem orient_vertical_move {a b z w : Point} (hz : orient a b z = 0)
    (hw : w.1 = z.1) : orient a b w = (b.1-a.1)*(w.2-z.2) := by
  unfold orient at hz ⊢
  rw [hw]
  linear_combination hz

end

end ConvexLean.PolygonVisibility.PolygonWinding
