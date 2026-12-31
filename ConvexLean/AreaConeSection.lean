import ConvexLean.AreaSupport
import Mathlib.Analysis.Convex.Combination

/-! A positive linear section reduces the feasible cone to a planar convex hull. -/
namespace ConvexLean.AreaEnvelope

open scoped BigOperators Classical

noncomputable section

def sectionPoint (axis : Lift →ₗ[ℝ] ℝ) (apex v : Lift) : Lift :=
  (axis (v - apex))⁻¹ • (v - apex)

theorem sectionPoint_in_plane (axis : Lift →ₗ[ℝ] ℝ) (apex v : Lift) (h : axis (v - apex) ≠ 0) :
    axis (sectionPoint axis apex v) = 1 := by
  simp only [sectionPoint, map_smul, smul_eq_mul, inv_mul_cancel₀ h]

theorem sectionPoint_injOn_of_orientation {S : Set Lift} {apex : Lift}
    (axis : Lift →ₗ[ℝ] ℝ) (hAxis : ∀ u ∈ S, axis (u - apex) ≠ 0)
    (hTurn : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → orient apex.1 u.1 v.1 ≠ 0) :
    Set.InjOn (sectionPoint axis apex) S := by
  intro u hu v hv he
  by_contra hne
  let a := axis (u - apex)
  let b := axis (v - apex)
  have ha : a ≠ 0 := hAxis u hu
  have hb : b ≠ 0 := hAxis v hv
  have hx := congrArg (fun z : Lift => z.1.1) he
  have hy := congrArg (fun z : Lift => z.1.2) he
  change a⁻¹ * (u.1.1 - apex.1.1) = b⁻¹ * (v.1.1 - apex.1.1) at hx
  change a⁻¹ * (u.1.2 - apex.1.2) = b⁻¹ * (v.1.2 - apex.1.2) at hy
  field_simp at hx hy
  apply hTurn u hu v hv hne
  have hzero : orient apex.1 u.1 v.1 * b = 0 := by
    unfold orient
    linear_combination (v.1.2 - apex.1.2) * hx - (v.1.1 - apex.1.1) * hy
  exact (mul_eq_zero.mp hzero).resolve_right hb

theorem coneGenerated_of_section {S : Set Lift} {apex : Lift} {neighbors : Finset Lift}
    (axis : Lift →ₗ[ℝ] ℝ) (hS : ∀ v ∈ S, v ≠ apex → 0 < axis (v - apex))
    (hNeighbors : ∀ v ∈ neighbors, 0 < axis (v - apex))
    (hInj : Set.InjOn (sectionPoint axis apex) (neighbors : Set Lift))
    (hCover : ∀ v ∈ S, v ≠ apex → sectionPoint axis apex v ∈
      convexHull ℝ ((neighbors.image (sectionPoint axis apex)) : Set Lift)) : ConeGenerated S apex neighbors := by
  intro v hv
  by_cases he : v = apex
  · subst v
    exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
  let d := axis (v - apex)
  have hd : 0 < d := hS v hv he
  obtain ⟨weight, hWeight, _, hSum⟩ := Finset.mem_convexHull'.mp (hCover v hv he)
  rw [Finset.sum_image hInj] at hSum
  let c (u : Lift) := d * weight (sectionPoint axis apex u) * (axis (u - apex))⁻¹
  refine ⟨c, fun u hu => mul_nonneg (mul_nonneg hd.le (hWeight _ (Finset.mem_image_of_mem _ hu)))
    (inv_nonneg.mpr (hNeighbors u hu).le), ?_⟩
  calc
    _ = d • (∑ u ∈ neighbors, weight (sectionPoint axis apex u) • sectionPoint axis apex u) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [c, sectionPoint, smul_smul, mul_assoc]
    _ = v - apex := by
      rw [hSum, sectionPoint, smul_smul]
      change (d * d⁻¹) • (v - apex) = _
      rw [mul_inv_cancel₀ hd.ne', one_smul]

end
end ConvexLean.AreaEnvelope
