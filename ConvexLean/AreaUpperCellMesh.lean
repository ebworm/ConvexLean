import ConvexLean.AreaUpperCellNeighbors
import ConvexLean.AreaSlabMesh

/-! Triangulate the upper optimizer cell with the existing counted slab
code. The upper neighbors give an exact local cone instance. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

def upperLocalSites (u : Lift) (neighbors : Finset Lift) : Set Lift := insert u (neighbors : Set Lift)

theorem coneGenerated_upperLocalSites (u : Lift) (neighbors : Finset Lift) :
    ConeGenerated (upperLocalSites u neighbors) u neighbors := by
  intro v hv
  by_cases he : v = u
  · subst v
    exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
  have hRow : v ∈ neighbors := ((Set.mem_insert_iff.mp hv).resolve_left he : v ∈ (neighbors : Set Lift))
  let coefficient (w : Lift) : ℝ := if w = v then 1 else 0
  refine ⟨coefficient, fun w _ => by by_cases hw : w = v <;> simp [coefficient, hw], ?_⟩
  rw [Finset.sum_eq_single v]
  · simp [coefficient]
  · intro w hw hNe
    simp [coefficient, hNe]
  · intro hNone
    exact (hNone hRow).elim

theorem upperLocalCell_eq (R : Set Point) (S neighbors : Finset Lift) (u : Lift) (base : Point)
    (hBase : ∀ v ∈ S, v ≠ u → value base v < value base u)
    (hTurn : ∀ a ∈ S, ∀ b ∈ S, a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0)
    (hSubset : ∀ v ∈ neighbors, v ∈ S ∧ v ≠ u)
    (hComplete : ∀ v ∈ S, v ≠ u → UpperHullEdge (S : Set Lift) u v → v ∈ neighbors) :
    Cell R (upperLocalSites u neighbors) u = Cell R (S : Set Lift) u := by
  have hLocal : (neighbors : Set Lift) ⊆ upperLocalSites u neighbors := fun _ hv => Set.mem_insert_of_mem _ hv
  exact (cell_given_neighbors R hLocal (coneGenerated_upperLocalSites u neighbors)).trans
    (cell_given_upper_neighbors R S neighbors u base hBase hTurn hSubset hComplete).symm

theorem prepareUpperCellSlabs_interior (r : ℝ) (S : Finset Lift) (u : Lift) (neighbors : List Lift) (base : Point)
    (hBase : ∀ v ∈ S, v ≠ u → value base v < value base u)
    (hTurn : ∀ a ∈ S, ∀ b ∈ S, a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0)
    (hSubset : ∀ v ∈ neighbors, v ∈ S ∧ v ≠ u)
    (hComplete : ∀ v ∈ S, v ≠ u → UpperHullEdge (S : Set Lift) u v → v ∈ neighbors) :
    interior (⋃ vertices ∈ (prepareHullCellSlabs r u neighbors).out, convexHull ℝ {q | q ∈ vertices}) =
      interior (Cell (queryRectangle r) (S : Set Lift) u) := by
  have hCell := upperLocalCell_eq (queryRectangle r) S neighbors.toFinset u base hBase hTurn
    (fun v hv => hSubset v (List.mem_toFinset.mp hv)) (fun v hv hu he => List.mem_toFinset.mpr (hComplete v hv hu he))
  have hFrom : ∀ v ∈ neighbors, v ∈ upperLocalSites u neighbors.toFinset :=
    fun _ hv => Set.mem_insert_of_mem _ (List.mem_toFinset.mpr hv)
  exact (prepareHullCellSlabs_interior r neighbors hFrom (coneGenerated_upperLocalSites u neighbors.toFinset)).trans
    (congrArg interior hCell)

theorem prepareUpperCellTriangles_cover (r : ℝ) (S : Finset Lift) (u : Lift) (neighbors : List Lift) (base : Point)
    (hBase : ∀ v ∈ S, v ≠ u → value base v < value base u)
    (hTurn : ∀ a ∈ S, ∀ b ∈ S, a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0)
    (hSubset : ∀ v ∈ neighbors, v ∈ S ∧ v ≠ u)
    (hComplete : ∀ v ∈ S, v ≠ u → UpperHullEdge (S : Set Lift) u v → v ∈ neighbors)
    (hPositive : (interior (Cell (queryRectangle r) (S : Set Lift) u)).Nonempty) :
    triangleUnion (prepareHullCellTriangles r u neighbors).out = Cell (queryRectangle r) (S : Set Lift) u := by
  have hCell := upperLocalCell_eq (queryRectangle r) S neighbors.toFinset u base hBase hTurn
    (fun v hv => hSubset v (List.mem_toFinset.mp hv)) (fun v hv hu he => List.mem_toFinset.mpr (hComplete v hv hu he))
  have hFrom : ∀ v ∈ neighbors, v ∈ upperLocalSites u neighbors.toFinset :=
    fun _ hv => Set.mem_insert_of_mem _ (List.mem_toFinset.mpr hv)
  have hLocalPos : (interior (Cell (queryRectangle r) (upperLocalSites u neighbors.toFinset) u)).Nonempty := by rwa [hCell]
  exact (prepareHullCellTriangles_cover r neighbors hFrom (coneGenerated_upperLocalSites u neighbors.toFinset) hLocalPos).trans hCell

end ConvexLean.AreaEnvelope
