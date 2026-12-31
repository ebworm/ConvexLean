import ConvexLean.AreaExtremeCone

/-! A vertex of a tied face that is above its minimum coordinate has an
exposed neighbor with a smaller coordinate. This gives the two-path order
constructor its descending certificate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped BigOperators Classical

private def projectionX : Lift →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ Point ℝ)

theorem exposedFace_lowerNeighbor {S : Set Lift} (hFinite : S.Finite)
    (hExtreme : S ⊆ (convexHull ℝ S).extremePoints ℝ) {u v : Lift} (hu : u ∈ S) (hv : v ∈ S)
    (hx : v.1.1 < u.1.1) : ∃ w ∈ S, w.1.1 < u.1.1 ∧ ExposedIncident S u w := by
  let row := hFinite.toFinset.filter (fun w => w ≠ u ∧ ExposedIncident S u w)
  have hExtEq : (convexHull ℝ S).extremePoints ℝ = S := extremePoints_convexHull_subset.antisymm hExtreme
  have hCone : ConeGenerated S u row := by
    apply coneGenerated_of_extreme_incident hFinite (hExtreme hu)
    · intro w hw
      obtain ⟨hwS, hNe, _⟩ := Finset.mem_filter.mp hw
      rw [hExtEq]
      exact ⟨hFinite.mem_toFinset.mp hwS, hNe⟩
    · intro w hw hNe hEdge
      rw [hExtEq] at hw hEdge
      exact Finset.mem_filter.mpr ⟨hFinite.mem_toFinset.mpr hw, hNe, hEdge⟩
  by_contra! hNone
  obtain ⟨weight, hNonneg, hSum⟩ := hCone v hv
  have hEv := congrArg projectionX hSum
  simp only [map_sum, map_smul, map_sub, smul_eq_mul] at hEv
  change ∑ w ∈ row, weight w * (w.1.1 - u.1.1) = v.1.1 - u.1.1 at hEv
  have hNonnegSum : 0 ≤ ∑ w ∈ row, weight w * (w.1.1 - u.1.1) := by
    apply Finset.sum_nonneg
    intro w hw
    obtain ⟨hwS, hNe, hEdge⟩ := Finset.mem_filter.mp hw
    have hLe := le_of_not_gt (fun h => hNone w (hFinite.mem_toFinset.mp hwS) h hEdge)
    exact mul_nonneg (hNonneg w hw) (sub_nonneg.mpr hLe)
  linarith only [hEv, hNonnegSum, hx]

end ConvexLean.AreaEnvelope
