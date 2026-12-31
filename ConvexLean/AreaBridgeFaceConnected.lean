import ConvexLean.AreaBridgeFace
import ConvexLean.AreaExtremeCone

/-! The exact exposed-edge rows connect every vertex of a tied support
face. A local traversal can therefore collect a simultaneous event from
one starting contact. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

private theorem linear_neighbor_suffices {S : Set Lift} {u : Lift} {row : Finset Lift}
    (hCone : ConeGenerated S u row) (f : Lift →ₗ[ℝ] ℝ)
    (hLocal : ∀ z ∈ row, f z ≤ f u) {w : Lift} (hw : w ∈ S) : f w ≤ f u := by
  obtain ⟨coeff, hNonneg, hSum⟩ := hCone w hw
  have hEval := congrArg f hSum
  simp only [map_sum, map_smul, map_sub, smul_eq_mul] at hEval
  have hBound : ∑ z ∈ row, coeff z * (f z - f u) ≤ 0 :=
    Finset.sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (hNonneg z hz) (sub_nonpos.mpr (hLocal z hz))
  exact sub_nonpos.mp (hEval ▸ hBound)

theorem exposedHull_graph_connected {S : Set Lift} (hFinite : S.Finite)
    (hExt : S ⊆ (convexHull ℝ S).extremePoints ℝ) {u target : Lift} (hu : u ∈ S) (hTarget : target ∈ S) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ ExposedIncident S a b) u target := by
  let edge (a b : Lift) := a ∈ S ∧ b ∈ S ∧ ExposedIncident S a b
  let reachable := hFinite.toFinset.filter (Relation.ReflTransGen edge u)
  let other := S \ {target}
  have hExtAll : (convexHull ℝ S).extremePoints ℝ = S := extremePoints_convexHull_subset.antisymm hExt
  have hExcluded : target ∉ convexHull ℝ other := by
    have hNot := ((convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp (hExt hTarget)).2
    have hSubset : other ⊆ convexHull ℝ S \ {target} := fun _ hz => ⟨subset_convexHull ℝ S hz.1, hz.2⟩
    exact fun h => hNot (convexHull_mono hSubset h)
  obtain ⟨f, c, hBelow, hAbove⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ other)
    ((hFinite.subset (show other ⊆ S from Set.sdiff_subset)).isClosed_convexHull (𝕜 := ℝ)) hExcluded
  have hStrict (w : Lift) (hw : w ∈ S) (hNe : w ≠ target) : f w < f target :=
    (hBelow w (subset_convexHull ℝ other ⟨hw, hNe⟩)).trans hAbove
  have hStart : u ∈ reachable := Finset.mem_filter.mpr ⟨hFinite.mem_toFinset.mpr hu, Relation.ReflTransGen.refl⟩
  obtain ⟨w, hw, hBest⟩ := reachable.exists_max_image f ⟨u, hStart⟩
  have hwSite : w ∈ S := hFinite.mem_toFinset.mp (Finset.mem_filter.mp hw).1
  have hwPath : Relation.ReflTransGen edge u w := (Finset.mem_filter.mp hw).2
  change Relation.ReflTransGen edge u target
  by_cases hEq : w = target
  · simpa only [hEq] using hwPath
  let row := hFinite.toFinset.filter (fun z => z ≠ w ∧ ExposedIncident S w z)
  have hCone : ConeGenerated S w row := by
    apply coneGenerated_of_extreme_incident hFinite (hExt hwSite)
    · intro z hz
      obtain ⟨hzS, hzNot, _⟩ := Finset.mem_filter.mp hz
      rw [hExtAll]
      exact ⟨hFinite.mem_toFinset.mp hzS, hzNot⟩
    · intro z hz hNe hEdge
      rw [hExtAll] at hz hEdge
      exact Finset.mem_filter.mpr ⟨hFinite.mem_toFinset.mpr hz, hNe, hEdge⟩
  have hLocal : ∀ z ∈ row, f z ≤ f w := by
    intro z hz
    obtain ⟨hzS, hNe, hEdge⟩ := Finset.mem_filter.mp hz
    have hzPath := hwPath.tail (show edge w z from ⟨hwSite, hFinite.mem_toFinset.mp hzS, hEdge⟩)
    exact hBest z (Finset.mem_filter.mpr ⟨hzS, hzPath⟩)
  exact ((hStrict w hwSite hEq).not_ge (linear_neighbor_suffices hCone f.toLinearMap hLocal hTarget)).elim

theorem supportFace_graph_connected {S : Set Lift} (hFinite : S.Finite)
    (hExt : S ⊆ (convexHull ℝ S).extremePoints ℝ) (axis : Lift →ₗ[ℝ] ℝ) (u : Lift)
    (hSupport : ∀ w ∈ S, axis (w - u) ≤ 0) {a b : Lift}
    (ha : a ∈ S ∩ {w | axis (w - u) = 0}) (hb : b ∈ S ∩ {w | axis (w - u) = 0}) :
    let face := S ∩ {w | axis (w - u) = 0}
    Relation.ReflTransGen (fun x y => x ∈ face ∧ y ∈ face ∧ ExposedIncident S x y) a b := by
  let face := S ∩ {w | axis (w - u) = 0}
  have hSub : face ⊆ S := Set.inter_subset_left
  have hFace : face ⊆ (convexHull ℝ face).extremePoints ℝ := fun _ hz =>
    inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono hSub)
      ⟨subset_convexHull ℝ face hz, hExt hz.1⟩
  have hPath := exposedHull_graph_connected (hFinite.subset hSub) hFace ha hb
  change Relation.ReflTransGen (fun x y => x ∈ face ∧ y ∈ face ∧ ExposedIncident S x y) a b
  refine Relation.ReflTransGen.mono (fun x y hEdge => ?_) a b hPath
  obtain ⟨hx, hy, hFaceEdge⟩ := hEdge
  have hx0 : axis (x - u) = 0 := hx.2
  have hAt (z : Lift) : axis (z - x) = axis (z - u) := by
    rw [map_sub] at hx0 ⊢
    simp only [map_sub]
    rw [sub_eq_zero.mp hx0]
  have hCap : ∀ w ∈ S, axis (w - x) ≤ 0 := fun w hw => (hAt w).trans_le (hSupport w hw)
  have hEq : S ∩ {z | axis (z - x) = 0} = face := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hAt, face]
  refine ⟨hx, hy, (exposedIncident_support_face_iff hFinite axis x y ((hAt y).trans hy.2) hCap).mp ?_⟩
  rwa [hEq]

end ConvexLean.AreaEnvelope
