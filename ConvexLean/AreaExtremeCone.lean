import ConvexLean.AreaHullIncidence

/-! Extreme sites suffice for incident-edge cone generation even when
arbitrary original sites lie on the same ray from a hull vertex. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped BigOperators Classical

private theorem scaleSection (axis : Lift →ₗ[ℝ] ℝ) (apex v : Lift) (h : axis (v - apex) ≠ 0) :
    axis (v - apex) • sectionPoint axis apex v = v - apex := by
  rw [sectionPoint, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem sectionPoint_injOn_extreme {S : Set Lift} {apex : Lift}
    (hApex : apex ∈ (convexHull ℝ S).extremePoints ℝ) (axis : Lift →ₗ[ℝ] ℝ)
    (hPositive : ∀ v ∈ S, v ≠ apex → 0 < axis (v - apex)) :
    Set.InjOn (sectionPoint axis apex) ((convexHull ℝ S).extremePoints ℝ \ {apex}) := by
  let extreme := (convexHull ℝ S).extremePoints ℝ
  have hSubset : extreme ⊆ S := extremePoints_convexHull_subset
  have order {u v : Lift} (hu : u ∈ extreme \ {apex}) (hv : v ∈ extreme \ {apex})
      (hEq : sectionPoint axis apex u = sectionPoint axis apex v)
      (hLe : axis (v - apex) ≤ axis (u - apex)) : v = u := by
    let a := axis (u - apex)
    let b := axis (v - apex)
    have ha : 0 < a := hPositive u (hSubset hu.1) hu.2
    have hb : 0 < b := hPositive v (hSubset hv.1) hv.2
    let d := b / a
    have hd : 0 ≤ d := div_nonneg hb.le ha.le
    have hdLe : d ≤ 1 := (div_le_one ha).mpr hLe
    have hScaled : d • (u - apex) = v - apex := by
      calc
        _ = d • (a • sectionPoint axis apex u) := by rw [scaleSection axis apex u ha.ne']
        _ = b • sectionPoint axis apex v := by
          rw [hEq, smul_smul]
          change (b / a * a) • sectionPoint axis apex v = _
          rw [div_mul_cancel₀ _ ha.ne']
        _ = _ := scaleSection axis apex v hb.ne'
    have hSegment : v ∈ segment ℝ apex u := by
      refine ⟨1 - d, d, sub_nonneg.mpr hdLe, hd, by ring, ?_⟩
      calc
        _ = apex + d • (u - apex) := by rw [sub_smul, one_smul, smul_sub]; abel
        _ = v := by rw [hScaled]; abel
    have hV := (mem_extremePoints_iff_forall_segment.mp hv.1).2 apex hApex.1 u hu.1.1 hSegment
    exact (hV.resolve_left (fun h => hv.2 h.symm)).symm
  intro u hu v hv hEq
  rcases le_total (axis (v - apex)) (axis (u - apex)) with h | h
  · exact (order hu hv hEq h).symm
  · exact order hv hu hEq.symm h

theorem coneGenerated_of_convexHull {T S : Set Lift} {apex : Lift} {neighbors : Finset Lift}
    (hSub : T ⊆ convexHull ℝ S) (hCone : ConeGenerated S apex neighbors) : ConeGenerated T apex neighbors := by
  let C : Set Lift := {v | ∃ c : Lift → ℝ, (∀ u ∈ neighbors, 0 ≤ c u) ∧
    ∑ u ∈ neighbors, c u • (u - apex) = v - apex}
  have hConvex : Convex ℝ C := by
    rintro x ⟨cx, hx, hX⟩ y ⟨cy, hy, hY⟩ a b ha hb hSum
    refine ⟨fun u => a * cx u + b * cy u,
      fun u hu => add_nonneg (mul_nonneg ha (hx u hu)) (mul_nonneg hb (hy u hu)), ?_⟩
    calc
      _ = a • (∑ u ∈ neighbors, cx u • (u - apex)) + b • (∑ u ∈ neighbors, cy u • (u - apex)) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      _ = a • (x - apex) + b • (y - apex) := by rw [hX, hY]
      _ = a • x + b • y - (a • apex + b • apex) := by rw [smul_sub, smul_sub]; abel
      _ = _ := by rw [← add_smul a b apex, hSum, one_smul]
  exact fun v hv => (convexHull_min hCone hConvex) (hSub hv)

theorem coneGenerated_of_extreme_incident {S : Set Lift} {apex : Lift} {neighbors : Finset Lift}
    (hFinite : S.Finite) (hVertex : apex ∈ (convexHull ℝ S).extremePoints ℝ)
    (hNeighbors : (neighbors : Set Lift) ⊆ (convexHull ℝ S).extremePoints ℝ \ {apex})
    (hComplete : ∀ v ∈ (convexHull ℝ S).extremePoints ℝ, v ≠ apex →
      ExposedIncident ((convexHull ℝ S).extremePoints ℝ) apex v → v ∈ neighbors) :
    ConeGenerated S apex neighbors := by
  let E := (convexHull ℝ S).extremePoints ℝ
  have hES : E ⊆ S := extremePoints_convexHull_subset
  have hE : E.Finite := hFinite.subset hES
  have hHull := closure_convexHull_extremePoints (hFinite.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ S)
  change closure (convexHull ℝ E) = convexHull ℝ S at hHull
  rw [(hE.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at hHull
  let other := S \ {apex}
  have hExcluded : apex ∉ convexHull ℝ other := by
    have hNot := ((convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hVertex).2
    have hSubset : other ⊆ convexHull ℝ S \ {apex} := fun _ hz => ⟨subset_convexHull ℝ S hz.1, hz.2⟩
    exact fun h => hNot (convexHull_mono hSubset h)
  have hOther : other.Finite := hFinite.subset Set.sdiff_subset
  obtain ⟨f, a, hBelow, hAbove⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ other)
    (hOther.isClosed_convexHull (𝕜 := ℝ)) hExcluded
  let axis : Lift →ₗ[ℝ] ℝ := -f.toLinearMap
  have hAxis (v : Lift) (hv : v ∈ S) (hvNe : v ≠ apex) : 0 < axis (v - apex) := by
    have hLt := (hBelow v (subset_convexHull ℝ other ⟨hv, hvNe⟩)).trans hAbove
    change 0 < -(f (v - apex))
    rw [map_sub]
    linarith
  have hCone : ConeGenerated E apex neighbors :=
    coneGenerated_of_exposed_incident axis hE (fun v hv => hAxis v (hES hv))
      (sectionPoint_injOn_extreme hVertex axis hAxis) hNeighbors hComplete
  exact coneGenerated_of_convexHull (hHull.symm ▸ subset_convexHull ℝ S) hCone

end ConvexLean.AreaEnvelope
