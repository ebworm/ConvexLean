import ConvexLean.AreaPerturbation

/-! Support spaces used by an area bucket. A feasible-cone certificate
reduces the cell to the incident-edge half-planes. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped BigOperators Classical

def objective (q : Point) : Lift →ₗ[ℝ] ℝ where
  toFun := value q
  map_add' := by
    intro x y
    change (x.2 + y.2) + (x.1.1 + y.1.1) * q.1 + (x.1.2 + y.1.2) * q.2 = value q x + value q y
    unfold value
    ring
  map_smul' := by
    intro a u
    change a * u.2 + (a * u.1.1) * q.1 + (a * u.1.2) * q.2 = a * value q u
    unfold value
    ring

@[simp] theorem objective_apply (q : Point) (u : Lift) : objective q u = value q u := rfl

def ConeGenerated (S : Set Lift) (w : Lift) (neighbors : Finset Lift) : Prop :=
  ∀ v ∈ S, ∃ coeff : Lift → ℝ, (∀ u ∈ neighbors, 0 ≤ coeff u) ∧
    ∑ u ∈ neighbors, coeff u • (u - w) = v - w

theorem neighbors_suffice {S : Set Lift} {w : Lift} {neighbors : Finset Lift}
    (hCone : ConeGenerated S w neighbors) (q : Point)
    (hLocal : ∀ u ∈ neighbors, value q u ≤ value q w) : ∀ v ∈ S, value q v ≤ value q w := by
  intro v hv
  obtain ⟨coeff, hNonneg, hSum⟩ := hCone v hv
  have he := congrArg (objective q) hSum
  simp only [map_sum, map_smul, map_sub, objective_apply, smul_eq_mul] at he
  have hBound : ∑ u ∈ neighbors, coeff u * (value q u - value q w) ≤ 0 :=
    Finset.sum_nonpos fun u hu => mul_nonpos_of_nonneg_of_nonpos (hNonneg u hu) (sub_nonpos.mpr (hLocal u hu))
  apply sub_nonpos.mp
  rw [← he]
  exact hBound

theorem cell_given_neighbors (R : Set Point) {S : Set Lift} {w : Lift} {neighbors : Finset Lift}
    (hSubset : (neighbors : Set Lift) ⊆ S) (hCone : ConeGenerated S w neighbors) :
    Cell R S w = {q | q ∈ R ∧ ∀ u ∈ neighbors, value q u ≤ value q w} := by
  ext q
  exact and_congr_right fun _ => ⟨fun h u hu => h u (hSubset hu), neighbors_suffice hCone q⟩

theorem tie_description (u v : Lift) :
    tie u v = {q | (u.1.1 - v.1.1) * q.1 + (u.1.2 - v.1.2) * q.2 = v.2 - u.2} := by
  ext q
  change value q u = value q v ↔ (u.1.1 - v.1.1) * q.1 + (u.1.2 - v.1.2) * q.2 = v.2 - u.2
  unfold value
  constructor <;> intro h <;> linear_combination h

theorem tie_not_entire_plane {u v : Lift} (hSlope : u.1 ≠ v.1) : tie u v ≠ Set.univ := by
  intro h
  have hx : value (1, 0) u = value (1, 0) v := by
    change ((1, 0) : Point) ∈ tie u v
    rw [h]
    exact Set.mem_univ _
  have hy : value (0, 1) u = value (0, 1) v := by
    change ((0, 1) : Point) ∈ tie u v
    rw [h]
    exact Set.mem_univ _
  have hz : value (0, 0) u = value (0, 0) v := by
    change ((0, 0) : Point) ∈ tie u v
    rw [h]
    exact Set.mem_univ _
  simp [value] at hx hy hz
  apply hSlope
  exact Prod.ext (by linarith only [hx, hz]) (by linarith only [hy, hz])

private theorem value_query_combo (w : Lift) (q z : Point) (r s : ℝ) (h : r + s = 1) :
    value (r • q + s • z) w = r * value q w + s * value z w := by
  unfold value
  change w.2 + w.1.1 * (r * q.1 + s * z.1) + w.1.2 * (r * q.2 + s * z.2) = _
  linear_combination -w.2 * h

theorem cell_convex {R : Set Point} (hR : Convex ℝ R) (S : Set Lift) (w : Lift) : Convex ℝ (Cell R S w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hR hx.1 hy.1 ha hb hab, ?_⟩
  intro u hu
  rw [value_query_combo u x y a b hab, value_query_combo w x y a b hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 u hu) ha) (mul_le_mul_of_nonneg_left (hy.2 u hu) hb)

private theorem value_continuous (w : Lift) : Continuous (fun q : Point => value q w) := by
  unfold value
  fun_prop

theorem cell_closed {R : Set Point} (hR : IsClosed R) (S : Set Lift) (w : Lift) : IsClosed (Cell R S w) := by
  have he : Cell R S w = R ∩ ⋂ u : S, {q | value q u.val ≤ value q w} := by
    ext q
    simp only [Cell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ => ⟨fun h u => h u.val u.property, fun h u hu => h ⟨u, hu⟩⟩
  rw [he]
  exact hR.inter (isClosed_iInter fun u => isClosed_le (value_continuous u.val) (value_continuous w))

theorem retained_cells_cover_closed_region {R : Set Point} (hClosed : IsClosed R)
    (hClosure : closure (interior R) = R) (S : Finset Lift) (hS : S.Nonempty)
    (hSlope : Set.InjOn Prod.fst (S : Set Lift)) :
    R = ⋃ w ∈ S.filter (fun w => (interior (Cell R S w)).Nonempty), Cell R S w := by
  classical
  let retained := S.filter fun w => (interior (Cell R S w)).Nonempty
  change R = ⋃ w ∈ retained, Cell R S w
  have hClosedUnion : IsClosed (⋃ w ∈ retained, Cell R S w) := by
    exact isClosed_biUnion_finset fun w _ => cell_closed hClosed S w
  have hInner : interior R ⊆ ⋃ w ∈ retained, Cell R S w := by
    intro q hq
    obtain ⟨w, hw, hCell, hInt⟩ := retained_cell_covers_query R S hS hSlope hq
    exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hInt⟩, hCell⟩
  apply Set.Subset.antisymm
  · calc
      R = closure (interior R) := hClosure.symm
      _ ⊆ ⋃ w ∈ retained, Cell R S w := closure_minimal hInner hClosedUnion
  · intro q hq
    obtain ⟨_, _, hCell⟩ := Set.mem_iUnion₂.mp hq
    exact hCell.1

end ConvexLean.AreaEnvelope
