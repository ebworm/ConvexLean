import ConvexLean.PolygonDenseTiling
import ConvexLean.AreaPointLocation

/-! Exact ear tests and a local retriangulation of a star cavity. -/
namespace ConvexLean.AreaPointLocation

open Projection (triangle)
open Cost (Counted)
open scoped BigOperators Classical

noncomputable section

def dot (d q : Point) : ℝ := d.1 * q.1 + d.2 * q.2

theorem exposed_corner_turn {p a b c : Point} (d : Point)
    (hp : dot d p < dot d b) (ha : dot d a < dot d b) (hc : dot d c < dot d b)
    (hAB : 0 < orient p a b) (hBC : 0 < orient p b c) : 0 < orient a b c := by
  let s (x : Point) := dot d x - dot d b
  have hP : s p < 0 := sub_neg.mpr hp
  have hA : s a < 0 := sub_neg.mpr ha
  have hC : s c < 0 := sub_neg.mpr hc
  have hCPA : 0 < orient b c p := by rwa [← orient_cycle p b c]
  have hBPA : 0 < orient b p a := by rwa [orient_cycle p a b, orient_cycle a b p] at hAB
  have he : s p * orient b c a = s a * orient b c p + s c * orient b p a := by
    unfold s dot orient
    ring
  have hNeg : s p * orient b c a < 0 := by
    rw [he]
    exact add_neg (mul_neg_of_neg_of_pos hA hCPA) (mul_neg_of_neg_of_pos hC hBPA)
  rw [orient_cycle]
  exact pos_of_mul_neg_right hNeg hP.le

theorem replace_radial_ear {p a b c : Point} (hAB : 0 < orient p a b) (hBC : 0 < orient p b c)
    (hFan : 0 < orient p a c) (hCorner : 0 < orient a b c) :
    triangle p a b ∪ triangle p b c = triangle a b c ∪ triangle a c p :=
  PolygonDenseLower.quadrilateral_flip hAB hFan hBC hCorner

def FanEar (p a b c : Point) : Prop := 0 < orient p a c ∧ 0 < orient a b c

structure Corner (V : Type*) where
  vertex : V
  before : Point
  point : Point
  after : Point

def firstEar {V : Type*} (p : Point) : List (Corner V) → Counted (Option (Corner V))
  | [] => ⟨none, 2⟩
  | x :: xs =>
    if FanEar p x.before x.point x.after then ⟨some x, 24⟩ else
      let tail := firstEar p xs
      ⟨tail.out, tail.steps + 24⟩

theorem firstEar_verified {V : Type*} (p : Point) (xs : List (Corner V)) :
    (match (firstEar p xs).out with
     | none => ∀ x ∈ xs, ¬ FanEar p x.before x.point x.after
     | some x => x ∈ xs ∧ FanEar p x.before x.point x.after) ∧
    (firstEar p xs).steps ≤ 24 * xs.length + 2 := by
  induction xs with
  | nil => simp [firstEar]
  | cons x xs ih =>
    by_cases h : FanEar p x.before x.point x.after
    · simp [firstEar, h, Nat.mul_add]
    · simp only [firstEar, ite_eq_right h, List.length_cons, Nat.mul_add, Nat.mul_one]
      refine ⟨?_, by omega⟩
      cases ht : (firstEar p xs).out with
      | none =>
        rw [ht] at ih
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h
        · exact ih.1 v hv
      | some y =>
        rw [ht] at ih
        exact ⟨List.mem_cons_of_mem _ ih.1.1, ih.1.2⟩

theorem large_windows_meet {V : Type*} [Fintype V] (angle : V → ℝ) (half : ℝ)
    (hPos : ∀ u, 0 ≤ angle u) (hSum : ∑ u, angle u = 2 * half) {s t : Finset V}
    (hs : half < ∑ u ∈ s, angle u) (ht : half < ∑ u ∈ t, angle u) : ¬ Disjoint s t := by
  intro hApart
  have hBound : (∑ u ∈ s ∪ t, angle u) ≤ ∑ u, angle u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hPos u)
  rw [Finset.sum_union hApart, hSum] at hBound
  linarith

def turnWindow {V : Type*} [DecidableEq V] (next : Equiv.Perm V) (u : V) : Finset V := {u, next u}

private theorem windows_adjacent {V : Type*} [DecidableEq V] (next : Equiv.Perm V) {u v : V}
    (hNe : u ≠ v) (hTouch : ¬ Disjoint (turnWindow next u) (turnWindow next v)) :
    next u = v ∨ next v = u := by
  by_contra hNot
  apply hTouch
  rw [Finset.disjoint_left]
  intro z hz hZ
  simp only [turnWindow, Finset.mem_insert, Finset.mem_singleton] at hz hZ
  rcases hz with hx | hx <;> rcases hZ with hy | hy
  · exact hNe (hx.symm.trans hy)
  · exact hNot (Or.inr (hy.symm.trans hx))
  · exact hNot (Or.inl (hx.symm.trans hy))
  · exact hNe (next.injective (hx.symm.trans hy))

theorem some_small_window {V : Type*} [Fintype V] [DecidableEq V] (next : Equiv.Perm V)
    (hCycle : ∀ u, next (next (next u)) ≠ u) (angle : V → ℝ) (half : ℝ)
    (hPos : ∀ u, 0 ≤ angle u) (hSum : ∑ u, angle u = 2 * half) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ u ∈ ({a, b, c} : Finset V), (∑ v ∈ turnWindow next u, angle v) ≤ half := by
  by_contra hNone
  have hBad (u : V) (hu : u ∈ ({a, b, c} : Finset V)) : half < (∑ v ∈ turnWindow next u, angle v) :=
    lt_of_not_ge (fun he => hNone ⟨u, hu, he⟩)
  have hA := hBad a (by simp)
  have hB := hBad b (by simp)
  have hC := hBad c (by simp)
  have hAB := windows_adjacent next hab (large_windows_meet angle half hPos hSum hA hB)
  have hAC := windows_adjacent next hac (large_windows_meet angle half hPos hSum hA hC)
  have hBC := windows_adjacent next hbc (large_windows_meet angle half hPos hSum hB hC)
  have forward {u v w : V} (hu : u ≠ w) (hv : v ≠ w) (hUV : next u = v)
      (hVW : next v = w ∨ next w = v) (hUW : next u = w ∨ next w = u) : False := by
    have hNext := hVW.resolve_right (fun he => hu (next.injective (hUV.trans he.symm)))
    have hLast := hUW.resolve_left (fun he => hv (hUV.symm.trans he))
    exact hCycle u (by rw [hUV, hNext, hLast])
  rcases hAB with h | h
  · exact forward hac hbc h hBC hAC
  · exact forward hbc hac h hAC hBC

theorem three_exposed_corners_have_ear {V : Type*} [Fintype V] [DecidableEq V]
    (next : Equiv.Perm V) (hCycle : ∀ u, next (next (next u)) ≠ u)
    (P : V → Point) (center : Point) (angle : V → ℝ) (half : ℝ)
    (hPos : ∀ u, 0 ≤ angle u) (hSum : ∑ u, angle u = 2 * half)
    (hTriangles : ∀ u, 0 < orient center (P u) (P (next u)))
    (hAngles : ∀ u, (∑ v ∈ turnWindow next u, angle v) ≤ half →
      0 < orient center (P (next.symm u)) (P (next u))) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hSupport : ∀ u ∈ ({a, b, c} : Finset V), ∃ d,
      dot d center < dot d (P u) ∧ dot d (P (next.symm u)) < dot d (P u) ∧ dot d (P (next u)) < dot d (P u)) :
    ∃ u ∈ ({a, b, c} : Finset V), FanEar center (P (next.symm u)) (P u) (P (next u)) := by
  obtain ⟨u, hu, hSmall⟩ := some_small_window next hCycle angle half hPos hSum hab hac hbc
  obtain ⟨d, hc, ha, hb⟩ := hSupport u hu
  have hLeft := hTriangles (next.symm u)
  rw [next.apply_symm_apply] at hLeft
  exact ⟨u, hu, hAngles u hSmall, exposed_corner_turn d hc ha hb hLeft (hTriangles u)⟩

end
end ConvexLean.AreaPointLocation
