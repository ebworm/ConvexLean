import ConvexLean.AreaConformMeeting
import ConvexLean.AreaMeshInterior
import ConvexLean.PolygonVisibility

/-! An interior point of a mesh side has an incident triangle on its other side. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle mem_triangle_iff mem_interior_triangle_iff)

theorem triangle_across_interior_side {R : Set Point} (triangles : List Triangle) (T : Triangle)
    (hCover : R ⊆ ⋃ U ∈ triangles, U.closed) {q : Point} (hq : q ∈ interior R)
    (hSide : q ∈ openSegment ℝ T.a T.b) :
    ∃ U ∈ triangles, U ≠ T ∧ q ∈ U.closed ∧ ∃ z ∈ U.closed, orient T.a T.b z < 0 := by
  classical
  let absent := triangles.filter fun U => decide (q ∉ U.closed)
  let away := ⋃ U ∈ absent, U.closed
  have hClosed : IsClosed away := isClosed_union_list absent Triangle.closed
    (fun U _ => PolygonVisibility.closed_triangle U.a U.b U.c)
  have hOutside : q ∉ away := by
    intro hIn
    obtain ⟨U, hU, hqU⟩ := Set.mem_iUnion₂.mp hIn
    exact (of_decide_eq_true (List.mem_filter.mp hU).2 : q ∉ U.closed) hqU
  let near := interior R ∩ awayᶜ
  have hNear : IsOpen near := isOpen_interior.inter hClosed.isOpen_compl
  have hqNear : q ∈ near := ⟨hq, hOutside⟩
  let normal : Point := (T.b.2 - T.a.2, T.a.1 - T.b.1)
  let step (t : ℝ) := q + t • normal
  have hCont : Continuous step := by unfold step; fun_prop
  have hZero : (0 : ℝ) ∈ step ⁻¹' near := by simpa [step] using hqNear
  have hLim : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨t, ht, hp⟩ := mem_closure_iff_nhds.mp hLim _ ((hNear.preimage hCont).mem_nhds hZero)
  change step t ∈ near at ht
  change 0 < t at hp
  have hOrient := (open_side_signs T.positive hSide).1
  have hStep : orient T.a T.b (step t) = -t * ((T.b.1 - T.a.1) ^ 2 + (T.b.2 - T.a.2) ^ 2) := by
    have hLinear : orient T.a T.b (step t) = orient T.a T.b q -
        t * ((T.b.1 - T.a.1) ^ 2 + (T.b.2 - T.a.2) ^ 2) := by
      unfold orient step normal
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hLinear, hOrient]
    ring
  have hSquare : 0 < (T.b.1 - T.a.1) ^ 2 + (T.b.2 - T.a.2) ^ 2 := by
    rcases eq_or_ne (T.b.1 - T.a.1) 0 with hx | hx
    · have hy : T.b.2 - T.a.2 ≠ 0 := fun h =>
        T.ne_ab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp h).symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hz : orient T.a T.b (step t) < 0 := by rw [hStep]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hSquare
  have hCovered := hCover (interior_subset ht.1)
  obtain ⟨U, hU, hZ⟩ := Set.mem_iUnion₂.mp hCovered
  have hNe : U ≠ T := fun h => hz.not_ge ((mem_triangle_iff T.positive).mp (h ▸ hZ)).1
  have hPresent : q ∈ U.closed := by
    by_contra hqU
    exact ht.2 (Set.mem_iUnion₂.mpr ⟨U, List.mem_filter.mpr ⟨hU, decide_eq_true hqU⟩, hZ⟩)
  exact ⟨U, hU, hNe, hPresent, step t, hZ, hz⟩

private theorem segment_to_open {a b q : Point} (h : q ∈ segment ℝ a b) (ha : q ≠ a) (hb : q ≠ b) :
    q ∈ openSegment ℝ a b := by
  obtain ⟨r, s, hr, hs, hSum, hq⟩ := h
  refine ⟨r, s, lt_of_le_of_ne hr ?_, lt_of_le_of_ne hs ?_, hSum, hq⟩
  · intro hZero
    have hOne : s = 1 := by linarith
    rw [← hZero, hOne, zero_smul, one_smul, zero_add] at hq
    exact hb hq.symm
  · intro hZero
    have hOne : r = 1 := by linarith
    rw [hOne, ← hZero, zero_smul, one_smul, add_zero] at hq
    exact ha hq.symm

theorem neighboring_open_side {T U : Triangle} {q : Point}
    (hSep : Disjoint (interior T.closed) (interior U.closed)) (hT : q ∈ openSegment ℝ T.a T.b)
    (hU : q ∈ U.closed) (hA : q ≠ U.a) (hB : q ≠ U.b) (hC : q ≠ U.c) :
    ∃ x y z : Point, (x = U.a ∧ y = U.b ∧ z = U.c ∨ x = U.b ∧ y = U.c ∧ z = U.a ∨
      x = U.c ∧ y = U.a ∧ z = U.b) ∧ q ∈ openSegment ℝ x y ∧
      (T.b.1 - T.a.1) * (y.2 - x.2) - (T.b.2 - T.a.2) * (y.1 - x.1) = 0 := by
  have hQT : q ∈ T.closed := by
    have hTA : T.a ∈ T.closed := subset_convexHull ℝ _ (by simp)
    have hTB : T.b ∈ T.closed := subset_convexHull ℝ _ (by simp)
    exact (convex_convexHull ℝ _).segment_subset hTA hTB (openSegment_subset_segment ℝ _ _ hT)
  have hFrontier : q ∈ frontier U.closed := (mem_frontier_iff_notMem_interior hU).mpr fun hInt =>
    Set.disjoint_left.mp (Triangle.interior_disjoint_closed hSep.symm) hInt hQT
  have hBC : 0 < orient U.b U.c U.a := by rw [← orient_cycle]; exact U.positive
  have hCA : 0 < orient U.c U.a U.b := by rw [← orient_cycle]; exact hBC
  have hSepBC : Disjoint (interior T.closed) (interior (triangle U.b U.c U.a)) := by
    rw [← Projection.triangle_rotate U.a U.b U.c]
    exact hSep
  have hSepCA : Disjoint (interior T.closed) (interior (triangle U.c U.a U.b)) := by
    rw [← Projection.triangle_rotate U.b U.c U.a]
    exact hSepBC
  rcases PolygonVisibility.frontier_triangle U.positive hFrontier with (hAB | hBC') | hCA'
  · have hOpen := segment_to_open hAB hA hB
    exact ⟨U.a, U.b, U.c, Or.inl ⟨rfl, rfl, rfl⟩, hOpen,
      separated_open_sides_parallel T.positive U.positive hSep hT hOpen⟩
  · have hOpen := segment_to_open hBC' hB hC
    exact ⟨U.b, U.c, U.a, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), hOpen,
      separated_open_sides_parallel T.positive hBC hSepBC hT hOpen⟩
  · have hOpen := segment_to_open hCA' hC hA
    exact ⟨U.c, U.a, U.b, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), hOpen,
      separated_open_sides_parallel T.positive hCA hSepCA hT hOpen⟩

end ConvexLean.AreaPointLocation
