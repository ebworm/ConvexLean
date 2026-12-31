import ConvexLean.AreaUpperHullOutput

/-! Strictly optimal writes are extreme vertices of the convex hull of
the retained upper sites. This supplies each child's face certificate. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open AreaEnvelope (Lift objective objective_apply value)
open scoped Classical BigOperators

theorem StrictSupport.extreme {S : Set Lift} (hFinite : S.Finite) {u : Lift} (hu : u ∈ S) {q : Point}
    (hStrict : StrictSupport S u q) : u ∈ (convexHull ℝ S).extremePoints ℝ := by
  let f := objective q
  let H := convexHull ℝ S
  let sites := hFinite.toFinset
  have hSites : (sites : Set Lift) = S := hFinite.coe_toFinset
  have huSites : u ∈ sites := hFinite.mem_toFinset.mpr hu
  have hCap (z : Lift) (hz : z ∈ S) : f z ≤ f u := by
    by_cases he : z = u
    · rw [he]
    · exact (hStrict z hz he).le
  have hHullCap (z : Lift) (hz : z ∈ H) : f z ≤ f u :=
    AreaEnvelope.optimum_extends_to_hull q S u hCap z hz
  have hUnique (z : Lift) (hz : z ∈ H) (he : f z = f u) : z = u := by
    change z ∈ convexHull ℝ S at hz
    rw [← hSites] at hz
    obtain ⟨weight, hWeight, hTotal, hCombo⟩ := Finset.mem_convexHull'.mp hz
    have hEval := congrArg f hCombo
    simp only [map_sum, map_smul, smul_eq_mul] at hEval
    have hZero : ∑ v ∈ sites, weight v * (f u - f v) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hTotal, one_mul, hEval, he, sub_self]
    have hOnly (v : Lift) (hv : v ∈ sites) : weight v * (f u - f v) = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg (fun w hw =>
        mul_nonneg (hWeight w hw) (sub_nonneg.mpr (hCap w (hFinite.mem_toFinset.mp hw))))).mp hZero v hv
    have hOther (v : Lift) (hv : v ∈ sites) (hNe : v ≠ u) : weight v = 0 :=
      (mul_eq_zero.mp (hOnly v hv)).resolve_right (sub_pos.mpr (hStrict v (hFinite.mem_toFinset.mp hv) hNe)).ne'
    have hOne : weight u = 1 := by
      rw [Finset.sum_eq_single u hOther (fun h => (h huSites).elim)] at hTotal
      exact hTotal
    rw [Finset.sum_eq_single u (fun v hv hNe => by rw [hOther v hv hNe, zero_smul])
      (fun h => (h huSites).elim), hOne, one_smul] at hCombo
    exact hCombo.symm
  have hEq : H \ {u} = H ∩ {z | f z < f u} := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, (hHullCap z hz.1).lt_of_ne (fun he => hz.2 (Set.mem_singleton_iff.mpr (hUnique z hz.1 he)))⟩
    · intro hz
      refine ⟨hz.1, fun he => ?_⟩
      have hLt : f z < f u := hz.2
      rw [Set.mem_singleton_iff.mp he] at hLt
      exact (lt_irrefl _) hLt
  have hConvex : Convex ℝ H := convex_convexHull _ _
  apply hConvex.mem_extremePoints_iff_convex_sdiff.mpr
  refine ⟨subset_convexHull ℝ S hu, ?_⟩
  rw [hEq]
  exact hConvex.inter (convex_halfSpace_lt f.isLinear _)

def UpperHullOutput.retainedSites {ws : List Write} (hull : UpperHullOutput ws) : Set Lift :=
  liftedSites (hull.rows.map UpperWriteRow.site)

theorem UpperHullOutput.retainedSites_extreme {ws : List Write} (hull : UpperHullOutput ws) :
    hull.retainedSites ⊆ (convexHull ℝ hull.retainedSites).extremePoints ℝ := by
  have hSub : hull.retainedSites ⊆ liftedSites ws := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hw
    exact hull.row_site hr
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hw
  have hStrict : StrictSupport hull.retainedSites row.site.lift row.strictQuery :=
    fun v hv hNe => hull.strict row hr v (hSub hv) hNe
  exact StrictSupport.extreme ((liftedSites_finite ws).subset hSub) ⟨row.site, List.mem_map_of_mem hr, rfl⟩ hStrict

end ConvexLean.AreaBuckets
