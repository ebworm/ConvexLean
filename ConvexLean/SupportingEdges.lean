import ConvexLean.Boundary

/-! A consecutive pair in a counterclockwise list cuts out its full segment
from the convex hull, including for the pair across the closing edge. -/

namespace ConvexLean

private theorem orient_combo (a b x y : Point) {r s : ℝ} (hsum : r + s = 1) :
    orient a b (r • x + s • y) = r * orient a b x + s * orient a b y := by
  unfold orient
  change (b.1 - a.1) * (r * x.2 + s * y.2 - a.2) -
      (b.2 - a.2) * (r * x.1 + s * y.1 - a.1) = _
  linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * hsum

private theorem orient_segment_zero {a b z : Point} (hz : z ∈ segment ℝ a b) :
    orient a b z = 0 := by
  obtain ⟨r, s, _, _, hsum, rfl⟩ := hz
  rw [orient_combo _ _ _ _ hsum]
  simp [orient, mul_comm]

private theorem convex_segment_union_strict_left (a b : Point) :
    Convex ℝ (segment ℝ a b ∪ {z | 0 < orient a b z}) := by
  intro x hx y hy r s hr hs hsum
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hseg : Convex ℝ (segment ℝ a b) := convex_segment a b
    exact Or.inl (hseg hx hy hr hs hsum)
  · by_cases hz : s = 0
    · have hone : r = 1 := by simpa [hz] using hsum
      exact Or.inl (by simpa [hz, hone] using hx)
    · right
      change 0 < orient a b (r • x + s • y)
      rw [orient_combo _ _ _ _ hsum, orient_segment_zero hx, mul_zero, zero_add]
      exact mul_pos (lt_of_le_of_ne hs (fun h => hz h.symm)) hy
  · by_cases hz : r = 0
    · have hone : s = 1 := by simpa [hz] using hsum
      exact Or.inl (by simpa [hz, hone] using hy)
    · right
      change 0 < orient a b (r • x + s • y)
      rw [orient_combo _ _ _ _ hsum, orient_segment_zero hy, mul_zero, add_zero]
      exact mul_pos (lt_of_le_of_ne hr (fun h => hz h.symm)) hx
  · right
    change 0 < orient a b (r • x + s • y)
    rw [orient_combo _ _ _ _ hsum]
    by_cases hz : r = 0
    · have hone : s = 1 := by simpa [hz] using hsum
      simpa [hz, hone] using hy
    · change 0 < orient a b x at hx
      change 0 < orient a b y at hy
      exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hr (fun h => hz h.symm)) hx)
        (mul_nonneg hs hy.le)

/-- If the endpoints belong to the input and every other point lies strictly
    to the left, the zero set of the orientation cuts out the entire segment. -/
theorem convexHull_supporting_segment {S : Set Point} {a b : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hleft : ∀ z ∈ S, z = a ∨ z = b ∨ 0 < orient a b z) :
    convexHull ℝ S ⊆ {z | 0 ≤ orient a b z} ∧
      convexHull ℝ S ∩ {z | orient a b z = 0} = segment ℝ a b := by
  have hsub : S ⊆ segment ℝ a b ∪ {z | 0 < orient a b z} := by
    intro z hz
    rcases hleft z hz with h | h | h
    · subst z
      exact Or.inl (left_mem_segment ℝ a b)
    · subst z
      exact Or.inl (right_mem_segment ℝ a b)
    · exact Or.inr h
  have hhull := convexHull_min hsub (convex_segment_union_strict_left a b)
  constructor
  · intro z hz
    rcases hhull hz with hseg | hpos
    · exact (orient_segment_zero hseg).ge
    · change 0 < orient a b z at hpos
      exact hpos.le
  · apply Set.Subset.antisymm
    · intro z hz
      rcases hhull hz.1 with hseg | hpos
      · exact hseg
      · change 0 < orient a b z at hpos
        exact (hpos.ne' hz.2).elim
    · intro z hz
      exact ⟨segment_subset_convexHull ha hb hz, orient_segment_zero hz⟩

variable {n : ℕ} {P : Input n}

theorem ccw_first_edge_supports_hull {a b : Fin n} {rs : List (Fin n)}
    (h : CCW P (a :: b :: rs)) :
    convexHull ℝ (pts P (a :: b :: rs).toFinset) ⊆ {z | 0 ≤ orient (P.pt a) (P.pt b) z} ∧
      convexHull ℝ (pts P (a :: b :: rs).toFinset) ∩ {z | orient (P.pt a) (P.pt b) z = 0} =
        segment ℝ (P.pt a) (P.pt b) := by
  apply convexHull_supporting_segment
  · exact ⟨a, by simp, rfl⟩
  · exact ⟨b, by simp, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    change z ∈ (a :: b :: rs).toFinset at hz
    rw [List.mem_toFinset] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ccw_first_edge_support h hz))

/-- Rotate any consecutive pair to the front. This also covers the pair
    consisting of the last vertex and the first vertex. -/
theorem ccw_edge_supports_hull {l r : List (Fin n)} (h : CCW P (l ++ r))
    {a b : Fin n} {rs : List (Fin n)} (hedge : r ++ l = a :: b :: rs) :
    convexHull ℝ (pts P (l ++ r).toFinset) ⊆ {z | 0 ≤ orient (P.pt a) (P.pt b) z} ∧
      convexHull ℝ (pts P (l ++ r).toFinset) ∩ {z | orient (P.pt a) (P.pt b) z = 0} =
        segment ℝ (P.pt a) (P.pt b) := by
  have hset : (l ++ r).toFinset = (r ++ l).toFinset := by
    ext z
    simp [or_comm]
  rw [hset, hedge]
  exact ccw_first_edge_supports_hull (hedge ▸ ccw_append_comm h)

end ConvexLean
