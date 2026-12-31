import ConvexLean.AreaConformGeometry

/-! A proper crossing of two edges forces their incident triangles to overlap. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle mem_interior_triangle_iff)

private theorem orient_shift (a b q w : Point) (t : ℝ) :
    orient a b (q + t • w) = orient a b q + t * ((b.1 - a.1) * w.2 - (b.2 - a.2) * w.1) := by
  unfold orient
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem open_side_inward {a b c q w : Point} (ht : 0 < orient a b c) (hq : q ∈ openSegment ℝ a b)
    (hw : 0 < (b.1 - a.1) * w.2 - (b.2 - a.2) * w.1) :
    ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧
      ∀ t ∈ U, 0 < t → q + t • w ∈ interior (triangle a b c) := by
  obtain ⟨hAB, hBC, hCA⟩ := open_side_signs ht hq
  let side (u v : Point) (t : ℝ) := orient u v (q + t • w)
  have hCont (u v : Point) : Continuous (side u v) := by unfold side orient; fun_prop
  let U := {t : ℝ | 0 < side b c t} ∩ {t : ℝ | 0 < side c a t}
  have hU : IsOpen U := (isOpen_lt continuous_const (hCont b c)).inter (isOpen_lt continuous_const (hCont c a))
  have h0 : (0 : ℝ) ∈ U := by
    change 0 < orient b c (q + (0 : ℝ) • w) ∧ 0 < orient c a (q + (0 : ℝ) • w)
    simpa only [zero_smul, add_zero] using And.intro hBC hCA
  refine ⟨U, hU, h0, fun t htU hp => (mem_interior_triangle_iff ht).mpr ⟨?_, htU.1, htU.2⟩⟩
  rw [orient_shift, hAB, zero_add]
  exact mul_pos hp hw

theorem nonparallel_sides_overlap {a b c d e f q : Point} (hABC : 0 < orient a b c) (hDEF : 0 < orient d e f)
    (hAB : q ∈ openSegment ℝ a b) (hDE : q ∈ openSegment ℝ d e)
    (hCross : (b.1 - a.1) * (e.2 - d.2) - (b.2 - a.2) * (e.1 - d.1) ≠ 0) :
    ∃ x, x ∈ interior (triangle a b c) ∧ x ∈ interior (triangle d e f) := by
  let determinant := (b.1 - a.1) * (e.2 - d.2) - (b.2 - a.2) * (e.1 - d.1)
  let inward : Point := (determinant * ((e.1 - d.1) - (b.1 - a.1)),
    determinant * ((e.2 - d.2) - (b.2 - a.2)))
  have hSquare : 0 < determinant ^ 2 := sq_pos_of_ne_zero hCross
  have hLeft : (b.1 - a.1) * inward.2 - (b.2 - a.2) * inward.1 = determinant ^ 2 := by
    dsimp [inward, determinant]
    ring
  have hRight : (e.1 - d.1) * inward.2 - (e.2 - d.2) * inward.1 = determinant ^ 2 := by
    dsimp [inward, determinant]
    ring
  obtain ⟨U, hU, h0U, hA⟩ := open_side_inward hABC hAB (w := inward) (hLeft.symm ▸ hSquare)
  obtain ⟨V, hV, h0V, hD⟩ := open_side_inward hDEF hDE (w := inward) (hRight.symm ▸ hSquare)
  have hLim : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨t, ht, htPos⟩ := mem_closure_iff_nhds.mp hLim _ ((hU.inter hV).mem_nhds ⟨h0U, h0V⟩)
  exact ⟨q + t • inward, hA t ht.1 htPos, hD t ht.2 htPos⟩

theorem separated_open_sides_parallel {a b c d e f q : Point} (hABC : 0 < orient a b c) (hDEF : 0 < orient d e f)
    (hSep : Disjoint (interior (triangle a b c)) (interior (triangle d e f)))
    (hAB : q ∈ openSegment ℝ a b) (hDE : q ∈ openSegment ℝ d e) :
    (b.1 - a.1) * (e.2 - d.2) - (b.2 - a.2) * (e.1 - d.1) = 0 := by
  by_contra hCross
  obtain ⟨x, hA, hD⟩ := nonparallel_sides_overlap hABC hDEF hAB hDE hCross
  exact Set.disjoint_left.mp hSep hA hD

end ConvexLean.AreaPointLocation
