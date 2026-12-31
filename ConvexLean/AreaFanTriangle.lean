import ConvexLean.AreaFanEar

/-! Terminate a radial ear clipping once there are three boundary vertices. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle mem_triangle_iff mem_interior_triangle_iff)

private theorem radial_turn_sum (p a b c : Point) :
    orient a b c = orient p a b + orient p b c + orient p c a := by
  unfold orient
  ring

private theorem radial_balance (p a b c q : Point) :
    orient p b c * orient p a q + orient p c a * orient p b q + orient p a b * orient p c q = 0 := by
  unfold orient
  ring

theorem triangle_radial_coverage {p a b c : Point}
    (hAB : 0 < orient p a b) (hBC : 0 < orient p b c) (hCA : 0 < orient p c a) :
    triangle p a b ∪ triangle p b c ∪ triangle p c a = triangle a b c := by
  have hABC : 0 < orient a b c := by rw [radial_turn_sum p]; positivity
  have hp : p ∈ triangle a b c := by
    refine (mem_triangle_iff hABC).mpr ⟨?_, ?_, ?_⟩
    · rw [← orient_cycle p a b]; exact hAB.le
    · rw [← orient_cycle p b c]; exact hBC.le
    · rw [← orient_cycle p c a]; exact hCA.le
  have ha : a ∈ triangle a b c := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ triangle a b c := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ triangle a b c := subset_convexHull ℝ _ (by simp)
  have hSubset {u v : Point} (hu : u ∈ triangle a b c) (hv : v ∈ triangle a b c) :
      triangle p u v ⊆ triangle a b c := by
    apply convexHull_min _ (convex_convexHull _ _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact hu
    · exact hv
  refine Set.Subset.antisymm (Set.union_subset (Set.union_subset (hSubset ha hb) (hSubset hb hc)) (hSubset hc ha)) ?_
  intro q hq
  obtain ⟨hABq, hBCq, hCAq⟩ := (mem_triangle_iff hABC).mp hq
  have hFlip (u : Point) (h : orient p u q ≤ 0) : 0 ≤ orient u p q := by
    rw [orient_swap]
    exact neg_nonneg.mpr h
  by_cases hA : 0 ≤ orient p a q
  · by_cases hB : orient p b q ≤ 0
    · exact Or.inl (Or.inl ((mem_triangle_iff hAB).mpr ⟨hA, hABq, hFlip b hB⟩))
    · by_cases hC : orient p c q ≤ 0
      · exact Or.inl (Or.inr ((mem_triangle_iff hBC).mpr ⟨le_of_lt (lt_of_not_ge hB), hBCq, hFlip c hC⟩))
      · have hP := mul_nonneg hBC.le hA
        have hQ := mul_pos hCA (lt_of_not_ge hB)
        have hR := mul_pos hAB (lt_of_not_ge hC)
        linarith [radial_balance p a b c q]
  · by_cases hC : 0 ≤ orient p c q
    · exact Or.inr ((mem_triangle_iff hCA).mpr ⟨hC, hCAq, hFlip a (le_of_lt (lt_of_not_ge hA))⟩)
    · by_cases hB : 0 ≤ orient p b q
      · exact Or.inl (Or.inr ((mem_triangle_iff hBC).mpr ⟨hB, hBCq, hFlip c (le_of_lt (lt_of_not_ge hC))⟩))
      · have hP := mul_neg_of_pos_of_neg hBC (lt_of_not_ge hA)
        have hQ := mul_neg_of_pos_of_neg hCA (lt_of_not_ge hB)
        have hR := mul_neg_of_pos_of_neg hAB (lt_of_not_ge hC)
        linarith [radial_balance p a b c q]

theorem radial_triangle_separated {p a b c : Point}
    (hAB : 0 < orient p a b) (hBC : 0 < orient p b c) :
    Disjoint (interior (triangle p a b)) (interior (triangle p b c)) := by
  rw [Set.disjoint_left]
  intro q hLeft hRight
  have hFirst := ((mem_interior_triangle_iff hAB).mp hLeft).2.2
  have hSecond := ((mem_interior_triangle_iff hBC).mp hRight).1
  rw [orient_swap] at hFirst
  linarith

theorem ear_triangles_separated {p a b c : Point}
    (hFan : 0 < orient p a c) (hCorner : 0 < orient a b c) :
    Disjoint (interior (triangle a b c)) (interior (triangle a c p)) := by
  have hACP : 0 < orient a c p := by rwa [← orient_cycle p a c]
  rw [Set.disjoint_left]
  intro q hLeft hRight
  have hFirst := ((mem_interior_triangle_iff hCorner).mp hLeft).2.2
  have hSecond := ((mem_interior_triangle_iff hACP).mp hRight).1
  rw [orient_swap] at hFirst
  linarith

theorem Triangle.interior_disjoint_closed {T U : Triangle}
    (h : Disjoint (interior T.closed) (interior U.closed)) : Disjoint (interior T.closed) U.closed := by
  rw [Set.disjoint_left]
  intro x hx hxU
  obtain ⟨q, hqT, hqU⟩ := mem_closure_iff_nhds.mp (Triangle.mem_closure_interior hxU) _
    (isOpen_interior.mem_nhds hx)
  exact Set.disjoint_left.mp h hqT hqU

/-- Every new triangle in a flipped pair remains separated from all untouched triangles. -/
theorem Triangle.replacement_separated {T U oldFirst oldSecond : Triangle}
    (hOldFirst : Disjoint (interior U.closed) (interior oldFirst.closed))
    (hOldSecond : Disjoint (interior U.closed) (interior oldSecond.closed))
    (hReplace : T.closed ⊆ oldFirst.closed ∪ oldSecond.closed) :
    Disjoint (interior U.closed) (interior T.closed) := by
  rw [Set.disjoint_left]
  intro q hU hT
  rcases hReplace (interior_subset hT) with hFirst | hSecond
  · exact Set.disjoint_left.mp (Triangle.interior_disjoint_closed hOldFirst) hU hFirst
  · exact Set.disjoint_left.mp (Triangle.interior_disjoint_closed hOldSecond) hU hSecond

end ConvexLean.AreaPointLocation
