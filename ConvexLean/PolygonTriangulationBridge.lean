import ConvexLean.PolygonFunnelMeshPortal
import ConvexLean.PolygonFunnelConformingLinks

/-! Triangles incident to a mesh diagonal identify both sides of the
polygonal split and exclude face interiors from its portal. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Projection (triangle)
open scoped Topology

noncomputable section

private theorem triangle_swap_first (a b c : Point) : triangle b a c = triangle a b c := by
  unfold triangle
  rw [Set.insert_comm]

theorem opposite_triangles_cover_ball {p q a b z : Point} (hz : z ∈ openSegment ℝ p q)
    (ha : 0 < orient p q a) (hb : orient p q b < 0) :
    ∃ r > 0, Metric.ball z r ⊆ triangle p q a ∪ triangle p q b := by
  obtain ⟨r, hr, hA⟩ := triangle_near_base ha hz
  have hb' : 0 < orient q p b := by rw [orient_swap]; exact neg_pos.mpr hb
  obtain ⟨s, hs, hB⟩ := triangle_near_base hb' (by rwa [openSegment_symm])
  refine ⟨min r s, lt_min hr hs, fun w hw => ?_⟩
  rcases le_total 0 (orient p q w) with h | h
  · exact Or.inl (hA w (Metric.ball_subset_ball (min_le_left _ _) hw) h)
  · have hOpp : 0 ≤ orient q p w := by rw [orient_swap]; exact neg_nonneg.mpr h
    exact Or.inr (triangle_swap_first p q b ▸ hB w (Metric.ball_subset_ball (min_le_right _ _) hw) hOpp)

theorem face_interior_avoids_open_portal {p q a b : Point} {U : Set Point}
    (ha : 0 < orient p q a) (hb : orient p q b < 0)
    (hDis : Disjoint (interior U) (interior (triangle p q a)) ∨ Disjoint (interior U) (interior (triangle p q b))) :
    Disjoint (interior U) (openSegment ℝ p q) := by
  refine Set.disjoint_left.mpr fun z hz hPortal => ?_
  have hOn : orient p q z = 0 := segment_collinear (openSegment_subset_segment ℝ _ _ hPortal)
  obtain ⟨δ, hδ, hNeighborhood⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  rcases hDis with hLeft | hRight
  · obtain ⟨r, hr, hA⟩ := FunnelTraversal.triangle_interior_near_open_base ha hPortal
    obtain ⟨w, hwNear, hwPos⟩ := PolygonWinding.left_halfball_reaches hOn ha (Metric.ball_mem_nhds z (lt_min hr hδ))
    exact Set.disjoint_left.mp hLeft (hNeighborhood (Metric.ball_subset_ball (min_le_right _ _) hwNear))
      (hA w (Metric.ball_subset_ball (min_le_left _ _) hwNear) hwPos)
  · have hb' : 0 < orient q p b := by rw [orient_swap]; exact neg_pos.mpr hb
    have hOn' : orient q p z = 0 := by rw [orient_swap, hOn, neg_zero]
    obtain ⟨r, hr, hB⟩ := FunnelTraversal.triangle_interior_near_open_base hb' (by rwa [openSegment_symm])
    obtain ⟨w, hwNear, hwPos⟩ := PolygonWinding.left_halfball_reaches hOn' hb' (Metric.ball_mem_nhds z (lt_min hr hδ))
    have hwB := hB w (Metric.ball_subset_ball (min_le_left _ _) hwNear) hwPos
    rw [triangle_swap_first] at hwB
    exact Set.disjoint_left.mp hRight (hNeighborhood (Metric.ball_subset_ball (min_le_right _ _) hwNear)) hwB

theorem face_lies_on_one_side {U R A B : Set Point} {p q : Point}
    (hConv : Convex ℝ U) (hNonempty : (interior U).Nonempty) (hClosed : IsClosed U) (hSubset : U ⊆ R)
    (hA : IsClosed A) (hB : IsClosed B) (hCover : A ∪ B = R) (hDisjoint : Disjoint (interior A) (interior B))
    (hFrontier : frontier A ∪ frontier B ⊆ frontier R ∪ segment ℝ p q)
    (hClear : Disjoint (interior U) (segment ℝ p q)) : U ⊆ A ∨ U ⊆ B := by
  have hLoc : interior U ⊆ interior A ∪ interior B := by
    intro z hz
    have hR : z ∈ interior R := interior_mono hSubset hz
    have hIn : z ∈ A ∪ B := hCover.symm ▸ interior_subset hR
    have hAvoid (hz' : z ∈ frontier A ∪ frontier B) : False := by
      rcases hFrontier hz' with hRim | hPortal
      · exact Set.disjoint_left.mp disjoint_interior_frontier hR hRim
      · exact Set.disjoint_left.mp hClear hz hPortal
    exact hIn.elim (fun h => Or.inl ((mem_interior_iff_notMem_frontier h).mpr (fun hf => hAvoid (Or.inl hf))))
      (fun h => Or.inr ((mem_interior_iff_notMem_frontier h).mpr (fun hf => hAvoid (Or.inr hf))))
  have hConnected := hConv.interior.isPreconnected
  have hClosure : closure (interior U) = U :=
    (hConv.closure_interior_eq_closure_of_nonempty_interior hNonempty).trans hClosed.closure_eq
  rcases hConnected.subset_or_subset isOpen_interior isOpen_interior hDisjoint hLoc with h | h
  · exact Or.inl (hClosure ▸ closure_minimal (h.trans interior_subset) hA)
  · exact Or.inr (hClosure ▸ closure_minimal (h.trans interior_subset) hB)

theorem incident_triangles_separated {p q a b z : Point} {A B : Set Point} (hz : z ∈ openSegment ℝ p q)
    (ha : 0 < orient p q a) (hb : orient p q b < 0)
    (hFrontA : z ∈ frontier A) (hFrontB : z ∈ frontier B)
    (hA : triangle p q a ⊆ A ∨ triangle p q a ⊆ B) (hB : triangle p q b ⊆ A ∨ triangle p q b ⊆ B) :
    (triangle p q a ⊆ A ∧ triangle p q b ⊆ B) ∨ (triangle p q a ⊆ B ∧ triangle p q b ⊆ A) := by
  obtain ⟨r, hr, hBall⟩ := opposite_triangles_cover_ball hz ha hb
  have hNo {S : Set Point} (hf : z ∈ frontier S) (hSubset : triangle p q a ∪ triangle p q b ⊆ S) : False := by
    have hInterior := mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds z hr) (hBall.trans hSubset))
    exact Set.disjoint_left.mp disjoint_interior_frontier hInterior hf
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact (hNo hFrontA (Set.union_subset hA hB)).elim
  · exact Or.inl ⟨hA, hB⟩
  · exact Or.inr ⟨hA, hB⟩
  · exact (hNo hFrontB (Set.union_subset hA hB)).elim

end
end ConvexLean.PolygonVisibility.ParentJournal
