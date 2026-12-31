import ConvexLean.PolygonTravel

/-! A shortest route through a compact locally convex region is a straight
segment. This form only needs a feasible route between the two endpoints. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {R : Set Point}

private def lineFormula (c : Point × Point) (t : ℝ) : Point := t • c.1+c.2

private theorem lineFormula_unique {a b : Point × Point} {x : ℝ}
    (h : lineFormula a =ᶠ[𝓝 x] lineFormula b) : a = b := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp h
  let y := x+ε/2
  have hY : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,Real.dist_eq]
    change |x+ε/2-x| < ε
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hXEq := hBall (Metric.mem_ball_self hε)
  have hYEq := hBall hY
  have hNe : y-x ≠ 0 := by dsimp [y]; linarith
  have hx₁ : x*a.1.1+a.2.1 = x*b.1.1+b.2.1 := congrArg Prod.fst hXEq
  have hy₁ : y*a.1.1+a.2.1 = y*b.1.1+b.2.1 := congrArg Prod.fst hYEq
  have hx₂ : x*a.1.2+a.2.2 = x*b.1.2+b.2.2 := congrArg Prod.snd hXEq
  have hy₂ : y*a.1.2+a.2.2 = y*b.1.2+b.2.2 := congrArg Prod.snd hYEq
  have h₁ : (y-x)*(a.1.1-b.1.1) = 0 := by linear_combination hy₁-hx₁
  have h₂ : (y-x)*(a.1.2-b.1.2) = 0 := by linear_combination hy₂-hx₂
  have hFirst := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hNe)
  have hSecond := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hNe)
  refine Prod.ext (Prod.ext hFirst hSecond) (Prod.ext ?_ ?_)
  · rw [hFirst] at hx₁
    exact add_left_cancel hx₁
  · rw [hSecond] at hx₂
    exact add_left_cancel hx₂

private theorem global_line_formula {f : ℝ → Point} (hCont : Continuous f) {s t : ℝ} (hst : s < t)
    (hLocal : ∀ x ∈ Set.Ioo s t, ∃ c : Point × Point, f =ᶠ[𝓝 x] lineFormula c) :
    ∃ c, Set.EqOn f (lineFormula c) (Set.Icc s t) := by
  obtain ⟨u,hu⟩ := exists_between hst
  obtain ⟨c,hInitial⟩ := hLocal u hu
  let A := {x | f =ᶠ[𝓝 x] lineFormula c}
  let B := {x | ∃ d ≠ c, f =ᶠ[𝓝 x] lineFormula d}
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show f =ᶠ[𝓝 x] lineFormula c from hx).eventuallyEq_nhds
  have hB : IsOpen B := isOpen_iff_mem_nhds.mpr fun _ ⟨d,hd,hLine⟩ =>
    hLine.eventuallyEq_nhds.mono fun _ h => ⟨d,hd,h⟩
  have hDisj : Disjoint A B := Set.disjoint_left.mpr fun _ h ⟨_,hNe,hOther⟩ =>
    hNe (lineFormula_unique (hOther.symm.trans h))
  have hCover : Set.Ioo s t ⊆ A ∪ B := by
    intro x hx
    obtain ⟨d,hLine⟩ := hLocal x hx
    by_cases he : d = c
    · subst d
      exact Or.inl hLine
    · exact Or.inr ⟨d,he,hLine⟩
  have hAll : Set.Ioo s t ⊆ A := by
    rcases isPreconnected_Ioo.subset_or_subset hA hB hDisj hCover with h | h
    · exact h
    · exact False.elim ((Set.disjoint_left.mp hDisj) hInitial (h hu))
  have hLineCont : Continuous (lineFormula c) := by unfold lineFormula; fun_prop
  refine ⟨c,?_⟩
  rw [← closure_Ioo hst.ne]
  exact closure_minimal (fun x hx => (show f =ᶠ[𝓝 x] lineFormula c from hAll hx).eq_of_nhds)
    (isClosed_eq hCont hLineCont)

private theorem local_visible_time {a b : Point} {T : ℝ} {f : ℝ → Point}
    (h : Travel R a b T f) {x : ℝ} (hx : x ∈ Set.Ioo 0 T)
    (hConvex : ∃ ε > (0 : ℝ), Convex ℝ (Metric.ball (f x) ε ∩ R)) :
    ∃ s t, 0 ≤ s ∧ s < x ∧ x < t ∧ t ≤ T ∧ Sees R (f s) (f t) := by
  obtain ⟨ε,hε,hK⟩ := hConvex
  let U := Set.Ioo 0 T ∩ f ⁻¹' Metric.ball (f x) ε
  have hOpen : IsOpen U := isOpen_Ioo.inter (Metric.isOpen_ball.preimage h.continuous)
  have hX : x ∈ U := ⟨hx,show f x ∈ Metric.ball (f x) ε from Metric.mem_ball_self hε⟩
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hX)
  let s := x-δ/2
  let t := x+δ/2
  have hS : s ∈ Metric.ball x δ := by
    rw [Metric.mem_ball,Real.dist_eq,show s-x = -δ/2 by dsimp [s]; ring,abs_of_nonpos (by linarith)]
    linarith
  have hT : t ∈ Metric.ball x δ := by
    rw [Metric.mem_ball,Real.dist_eq,show t-x = δ/2 by dsimp [t]; ring,abs_of_nonneg (by linarith)]
    linarith
  have hs := hBall hS
  have ht := hBall hT
  exact ⟨s,t,hs.1.1.le,by dsimp [s]; linarith,by dsimp [t]; linarith,ht.1.2.le,
    (hK.segment_subset ⟨hs.2,h.stays s⟩ ⟨ht.2,h.stays t⟩).trans Set.inter_subset_right⟩

/-- A compact region that is locally convex contains the line segment
between any two endpoints joined by a finite or Lipschitz route. -/
theorem segment_of_local_convexity_and_travel {a b : Point} {L : ℝ} {route : ℝ → Point}
    (hCompact : IsCompact R) (hRoute : Travel R a b L route)
    (hLocal : ∀ w ∈ R, ∃ ε > (0 : ℝ), Convex ℝ (Metric.ball w ε ∩ R)) :
    Sees R a b := by
  obtain ⟨T,f,h,hOptimal⟩ := travel_exists_minimum hCompact hRoute
  by_cases hT : T = 0
  · have hEnd := h.arrivesAt
    rw [hT,h.starts] at hEnd
    rw [← hEnd,Sees,segment_same]
    exact Set.singleton_subset_iff.mpr (by simpa only [h.starts] using h.stays 0)
  have hTime : 0 < T := lt_of_le_of_ne h.time_nonneg (Ne.symm hT)
  obtain ⟨c,hEq⟩ := global_line_formula h.continuous hTime (fun x hx => by
    obtain ⟨s,t,hs,hsx,hxt,ht,hSee⟩ := local_visible_time h hx (hLocal (f x) (h.stays x))
    have hNear : ∀ᶠ u in 𝓝 x, u ∈ Set.Ioo s t := isOpen_Ioo.mem_nhds ⟨hsx,hxt⟩
    refine ⟨((t-s)⁻¹ • (f t-f s),f s-(s*(t-s)⁻¹) • (f t-f s)),hNear.mono fun u hu => ?_⟩
    rw [h.affine_on_visible_interval hOptimal hs (hsx.trans hxt) ht ⟨hu.1.le,hu.2.le⟩ hSee]
    apply Prod.ext
    · change (1-(u-s)/(t-s))*(f s).1+((u-s)/(t-s))*(f t).1 =
        u*((t-s)⁻¹*((f t).1-(f s).1))+((f s).1-(s*(t-s)⁻¹)*((f t).1-(f s).1))
      rw [div_eq_mul_inv]
      ring
    · change (1-(u-s)/(t-s))*(f s).2+((u-s)/(t-s))*(f t).2 =
        u*((t-s)⁻¹*((f t).2-(f s).2))+((f s).2-(s*(t-s)⁻¹)*((f t).2-(f s).2))
      rw [div_eq_mul_inv]
      ring)
  intro z hz
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hz
  have hRead : t*T ∈ Set.Icc 0 T := ⟨mul_nonneg ht hTime.le,
    by simpa using mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) hTime.le⟩
  have hStart : a = lineFormula c 0 := h.starts.symm.trans (hEq ⟨le_rfl,hTime.le⟩)
  have hEnd : b = lineFormula c T := h.arrivesAt.symm.trans (hEq ⟨hTime.le,le_rfl⟩)
  have hAt : s • a+t • b = f (t*T) := by
    rw [hStart,hEnd,hEq hRead]
    apply Prod.ext
    · change s*(0*c.1.1+c.2.1)+t*(T*c.1.1+c.2.1) = (t*T)*c.1.1+c.2.1
      rw [show s = 1-t from by linarith]
      ring
    · change s*(0*c.1.2+c.2.2)+t*(T*c.1.2+c.2.2) = (t*T)*c.1.2+c.2.2
      rw [show s = 1-t from by linarith]
      ring
  rw [hAt]
  exact h.stays _

end

end ConvexLean.PolygonVisibility.ParentJournal
