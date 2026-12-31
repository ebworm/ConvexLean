import ConvexLean.ProjectionTriangle
import Mathlib.Topology.Connected.Basic

/-! Triangle containment from the visibility of all three sides. -/

namespace ConvexLean.PolygonVisibility

open Projection (triangle triangle_coordinates triangle_rotate mem_triangle_iff mem_interior_triangle_iff)

theorem closed_triangle (a b c : Point) : IsClosed (triangle a b c) := by
  unfold triangle
  have hf : ({a, b, c} : Set Point).Finite := by simp
  exact hf.isClosed_convexHull ℝ

theorem on_edge_of_zero {a b c z : Point} (hPos : 0 < orient a b c)
    (hz : z ∈ triangle a b c) (hOn : orient a b z = 0) : z ∈ segment ℝ a b := by
  obtain ⟨_, hBC, hCA⟩ := (mem_triangle_iff hPos).mp hz
  obtain ⟨hSum, hComb⟩ := triangle_coordinates (z := z) hPos
  rw [hOn, zero_div, add_zero] at hSum
  rw [hOn, zero_div, zero_smul, add_zero] at hComb
  exact ⟨_, _, div_nonneg hBC hPos.le, div_nonneg hCA hPos.le, hSum, hComb⟩

theorem frontier_triangle {a b c : Point} (hPos : 0 < orient a b c) :
    frontier (triangle a b c) ⊆ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  intro z hz
  have hc : z ∈ triangle a b c := by
    simpa [(closed_triangle a b c).closure_eq] using (frontier_subset_closure hz)
  have hNot : z ∉ interior (triangle a b c) := (mem_frontier_iff_notMem_interior hc).mp hz
  obtain ⟨hab, hbc, hca⟩ := (mem_triangle_iff hPos).mp hc
  rcases hab.eq_or_lt with h | hab
  · exact Or.inl (Or.inl (on_edge_of_zero hPos hc h.symm))
  rcases hbc.eq_or_lt with h | hbc
  · have hTurn : 0 < orient b c a := by rwa [← orient_cycle a b c]
    rw [triangle_rotate a b c] at hc
    exact Or.inl (Or.inr (on_edge_of_zero hTurn hc h.symm))
  rcases hca.eq_or_lt with h | hca
  · have hTurn : 0 < orient c a b := by rwa [← orient_cycle b c a, ← orient_cycle a b c]
    rw [triangle_rotate a b c, triangle_rotate b c a] at hc
    exact Or.inr (on_edge_of_zero hTurn hc h.symm)
  · exact (hNot ((mem_interior_triangle_iff hPos).mpr ⟨hab, hbc, hca⟩)).elim

theorem fill_closed_region {R T : Set Point} (hT : IsClosed T) (hConnected : IsPreconnected Rᶜ)
    (hBoundary : frontier T ⊆ R) (outside : ∃ w, w ∉ R ∧ w ∉ T) : T ⊆ R := by
  have hSplit : Rᶜ ⊆ interior T ∪ Tᶜ := by
    intro z hz
    by_cases ht : z ∈ T
    · exact Or.inl ((mem_interior_iff_notMem_frontier ht).mpr (fun h => hz (hBoundary h)))
    · exact Or.inr ht
  have hDisj : Disjoint (interior T) Tᶜ := Set.disjoint_left.mpr fun _ hx ht => ht (interior_subset hx)
  obtain ⟨w, hwR, hwT⟩ := outside
  have hSub := IsPreconnected.subset_right_of_subset_union isOpen_interior hT.isOpen_compl hDisj
    hSplit ⟨w, hwR, hwT⟩ hConnected
  intro z hz
  by_contra hn
  exact hSub hn hz

def Sees (R : Set Point) (a b : Point) : Prop := segment ℝ a b ⊆ R

theorem visible_triangle {R : Set Point} {a b c : Point} (hPos : 0 < orient a b c)
    (hConnected : IsPreconnected Rᶜ) (hOutside : ∃ w, w ∉ R ∧ w ∉ triangle a b c)
    (hab : Sees R a b) (hbc : Sees R b c) (hca : Sees R c a) : triangle a b c ⊆ R := by
  apply fill_closed_region (closed_triangle a b c) hConnected _ hOutside
  intro z hz
  rcases frontier_triangle hPos hz with (hz | hz) | hz
  · exact hab hz
  · exact hbc hz
  · exact hca hz

theorem boundary_vertex_not_in_triangle {R : Set Point} {a b c v : Point}
    (hTri : triangle a b c ⊆ R) (hv : v ∈ frontier R) :
    v ∉ interior (triangle a b c) := by
  intro hInt
  have hIntR := interior_mono hTri hInt
  exact ((mem_interior_iff_notMem_frontier (interior_subset hIntR)).mp hIntR) hv

end ConvexLean.PolygonVisibility
