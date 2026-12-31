import ConvexLean.AreaFanTriangle

/-! Two different mesh triangles cannot overlap along equally directed side interiors. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle mem_interior_triangle_iff)

theorem open_side_signs {a b c q : Point} (ht : 0 < orient a b c) (hq : q ∈ openSegment ℝ a b) :
    orient a b q = 0 ∧ 0 < orient b c q ∧ 0 < orient c a q := by
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hq
  have hS : s = 1 - r := by linarith
  have hAB : orient a b (r • a + s • b) = 0 := by
    rw [hS]
    unfold orient
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hBC : orient b c (r • a + s • b) = r * orient a b c := by
    rw [hS]
    unfold orient
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hCA : orient c a (r • a + s • b) = s * orient a b c := by
    rw [hS]
    unfold orient
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hAB, hBC, hCA]
  exact ⟨rfl, mul_pos hr ht, mul_pos hs ht⟩

theorem same_direction_sides_overlap {a b c d e f q : Point} {factor : ℝ}
    (hABC : 0 < orient a b c) (hDEF : 0 < orient d e f) (hPos : 0 < factor)
    (hSame : e - d = factor • (b - a)) (hAB : q ∈ openSegment ℝ a b) (hDE : q ∈ openSegment ℝ d e) :
    ∃ x, x ∈ interior (triangle a b c) ∧ x ∈ interior (triangle d e f) := by
  obtain ⟨hA, hB, hC⟩ := open_side_signs hABC hAB
  obtain ⟨hD, hE, hF⟩ := open_side_signs hDEF hDE
  let normal : Point := (a.2 - b.2, b.1 - a.1)
  let enter (t : ℝ) := q + t • normal
  let side (u v : Point) (t : ℝ) := orient u v (enter t)
  have hCont (u v : Point) : Continuous (side u v) := by unfold side orient enter; fun_prop
  have hAt0 (u v : Point) : side u v 0 = orient u v q := by simp [side, enter]
  let good := ({t : ℝ | 0 < side b c t} ∩ {t : ℝ | 0 < side c a t}) ∩
    ({t : ℝ | 0 < side e f t} ∩ {t : ℝ | 0 < side f d t})
  have hOpen : IsOpen good := by
    exact ((isOpen_lt continuous_const (hCont b c)).inter (isOpen_lt continuous_const (hCont c a))).inter
      ((isOpen_lt continuous_const (hCont e f)).inter (isOpen_lt continuous_const (hCont f d)))
  have hAt : (0 : ℝ) ∈ good := by
    change (0 < side b c 0 ∧ 0 < side c a 0) ∧ (0 < side e f 0 ∧ 0 < side f d 0)
    simpa only [hAt0] using And.intro (And.intro hB hC) (And.intro hE hF)
  have hLim : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨t, ht, htPos⟩ := mem_closure_iff_nhds.mp hLim _ (hOpen.mem_nhds hAt)
  change (0 < side b c t ∧ 0 < side c a t) ∧ (0 < side e f t ∧ 0 < side f d t) at ht
  change 0 < t at htPos
  let square := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
  have hSquare : 0 < square := by
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := by
        intro he
        unfold orient at hABC
        rw [hx, he, zero_mul, zero_mul, sub_self] at hABC
        exact (lt_irrefl 0 hABC)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hShift (u v : Point) : side u v t = orient u v q +
      t * ((v.1 - u.1) * (b.1 - a.1) + (v.2 - u.2) * (b.2 - a.2)) := by
    unfold side enter orient normal
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hFirst : side a b t = t * square := by rw [hShift, hA, zero_add]; unfold square; ring
  have hX : e.1 - d.1 = factor * (b.1 - a.1) := congrArg Prod.fst hSame
  have hY : e.2 - d.2 = factor * (b.2 - a.2) := congrArg Prod.snd hSame
  have hSecond : side d e t = t * (factor * square) := by
    rw [hShift, hD, zero_add, hX, hY]
    unfold square
    ring
  refine ⟨enter t, (mem_interior_triangle_iff hABC).mpr ⟨?_, ht.1.1, ht.1.2⟩,
    (mem_interior_triangle_iff hDEF).mpr ⟨?_, ht.2.1, ht.2.2⟩⟩
  · change 0 < side a b t
    rw [hFirst]
    exact mul_pos htPos hSquare
  · change 0 < side d e t
    rw [hSecond]
    exact mul_pos htPos (mul_pos hPos hSquare)

end ConvexLean.AreaPointLocation
