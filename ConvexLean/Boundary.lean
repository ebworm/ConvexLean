import ConvexLean.Geometry
import Mathlib.Data.List.Rotate

noncomputable section
namespace ConvexLean

open scoped List

variable {n : ℕ} {P : Input n}

theorem ccw_append_comm {l r : List (Fin n)} (h : CCW P (l ++ r)) : CCW P (r ++ l) := by
  intro a b c ht
  obtain ⟨xs, ys, he, hx, hy⟩ := List.sublist_append_iff.mp ht
  cases xs with
  | nil =>
    have hys : [a, b, c] = ys := by simpa using he
    subst ys
    exact h a b c (by simpa using hy.append (List.nil_sublist r))
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [orient_cycle]
      exact h b c a (hy.append hx)
    | cons y xs =>
      cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        rw [← orient_cycle (P.pt c) (P.pt a) (P.pt b)]
        exact h c a b (hy.append hx)
      | cons z xs =>
        simp only [List.cons_append, List.cons.injEq, List.nil_eq] at he
        obtain ⟨rfl, rfl, rfl, he⟩ := he
        have hnil := List.append_eq_nil_iff.mp he
        obtain ⟨rfl, rfl⟩ := hnil
        exact h a b c (by simpa using (List.nil_sublist l).append hx)

theorem convex_orient_halfplane (a b : Point) : Convex ℝ {z | 0 ≤ orient a b z} := by
  intro x hx y hy r s hr hs hsum
  change 0 ≤ orient a b x at hx
  change 0 ≤ orient a b y at hy
  change 0 ≤ orient a b (r • x + s • y)
  have he : orient a b (r • x + s • y) = r * orient a b x + s * orient a b y := by
    unfold orient
    change (b.1 - a.1) * (r * x.2 + s * y.2 - a.2) -
        (b.2 - a.2) * (r * x.1 + s * y.1 - a.1) = _
    linear_combination ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1) * hsum
  rw [he]
  exact add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hy)

theorem ccw_first_edge_support {a b : Fin n} {rs : List (Fin n)}
    (h : CCW P (a :: b :: rs)) {z : Fin n} (hz : z ∈ rs) :
    0 < orient (P.pt a) (P.pt b) (P.pt z) :=
  h a b z ((List.singleton_sublist.mpr hz).cons_cons b |>.cons_cons a)

/-- Every successive edge, including the closing edge, lies on a supporting line
    with all other vertices strictly to its left. -/
theorem ccw_edge_support {l r : List (Fin n)} (h : CCW P (l ++ r))
    {a b : Fin n} {rs : List (Fin n)} (he : r ++ l = a :: b :: rs) {z : Fin n}
    (hz : z ∈ rs) : 0 < orient (P.pt a) (P.pt b) (P.pt z) :=
  ccw_first_edge_support (he ▸ ccw_append_comm h) hz

private theorem orientation_first_third {a b c : Fin n} {rs : List (Fin n)}
    (h : CCW P (a :: b :: c :: rs)) : orient (P.pt a) (P.pt c) (P.pt b) < 0 := by
  rw [orient_swap_last (P.pt a) (P.pt c) (P.pt b)]
  exact neg_neg_of_pos (h a b c ((List.nil_sublist rs).cons_cons c |>.cons_cons b |>.cons_cons a))

private theorem second_excluded {a b c : Fin n} {rs : List (Fin n)}
    (h : CCW P (a :: b :: c :: rs)) :
    P.pt b ∉ convexHull ℝ (pts P (a :: b :: c :: rs).toFinset \ {P.pt b}) := by
  have hsub : pts P (a :: b :: c :: rs).toFinset \ {P.pt b} ⊆
      {z | 0 ≤ orient (P.pt a) (P.pt c) z} := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzb⟩
    change z ∈ (a :: b :: c :: rs).toFinset at hz
    rw [List.mem_toFinset] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [orient, mul_comm]
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (hzb rfl).elim
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [orient, mul_comm]
    · have ht : [a, c, z] <+ a :: b :: c :: rs :=
        ((List.singleton_sublist.mpr hz).cons_cons c |>.cons b |>.cons_cons a)
      exact (h a c z ht).le
  intro hb
  have hw := convexHull_min hsub (convex_orient_halfplane (P.pt a) (P.pt c)) hb
  exact (not_le.mpr (orientation_first_third h)) hw

private theorem pts_append_comm (P : Input n) (xs ys : List (Fin n)) :
    pts P (xs ++ ys).toFinset = pts P (ys ++ xs).toFinset := by
  congr 1
  ext x
  simp [or_comm]

private theorem exclude_head {b : Fin n} {rs : List (Fin n)}
    (h : CCW P (b :: rs)) (hl : 3 ≤ (b :: rs).length) :
    P.pt b ∉ convexHull ℝ (pts P (b :: rs).toFinset \ {P.pt b}) := by
  cases rs using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton init a =>
    rw [← List.cons_append] at h hl ⊢
    rw [pts_append_comm]
    have hc := ccw_append_comm h
    cases init with
    | nil => simp at hl
    | cons c rest => exact second_excluded hc

/-- A strictly counterclockwise list of at least three vertices is in convex position. -/
theorem position_of_ccw {vs : List (Fin n)} (h : CCW P vs) (hl : 3 ≤ vs.length) :
    InConvexPosition (pts P vs.toFinset) := by
  apply (position_iff _).mpr
  rintro _ ⟨b, hb, rfl⟩
  change b ∈ vs.toFinset at hb
  rw [List.mem_toFinset] at hb
  obtain ⟨ls, rs, rfl⟩ := List.mem_iff_append.mp hb
  rw [pts_append_comm]
  have hPerm : ls ++ (b :: rs) ~ (b :: rs) ++ ls := List.perm_append_comm
  exact exclude_head (ccw_append_comm h) (hPerm.length_eq ▸ hl)

end ConvexLean
