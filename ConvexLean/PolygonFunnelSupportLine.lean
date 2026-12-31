import ConvexLean.PolygonFunnelOrientationPivot

/-! Supporting lines certified by the adjacent turns of a projected arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open MeetingTree (neighbors)

noncomputable section

variable {n : ℕ}

private def interceptAt (m : ℝ) (a : Point) : ℝ := a.2 - m*a.1

private theorem intercept_le_of_slope_le {a b : Point} {m : ℝ}
    (hOrder : a.1 < b.1) (hSlope : m ≤ slope a b) : interceptAt m a ≤ interceptAt m b := by
  have hDifference := mul_le_mul_of_nonneg_right hSlope (sub_nonneg.mpr hOrder.le)
  have hCoord := slope_mul_dx (a := a) (b := b) hOrder.ne'
  unfold interceptAt
  linarith only [hDifference,hCoord]

private theorem intercept_ge_of_slope_ge {a b : Point} {m : ℝ}
    (hOrder : a.1 < b.1) (hSlope : slope a b ≤ m) : interceptAt m b ≤ interceptAt m a := by
  have hDifference := mul_le_mul_of_nonneg_right hSlope (sub_nonneg.mpr hOrder.le)
  have hCoord := slope_mul_dx (a := a) (b := b) hOrder.ne'
  unfold interceptAt
  linarith only [hDifference,hCoord]

private theorem intercepts_monotone (P : Input n) (m : ℝ) {vertices : List (Fin n)}
    (hOrder : vertices.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hSlopes : ∀ e ∈ neighbors vertices, m ≤ slope (P.pt e.1) (P.pt e.2)) :
    vertices.Pairwise (fun a b => interceptAt m (P.pt a) ≤ interceptAt m (P.pt b)) := by
  let rel : Fin n → Fin n → Prop := fun a b => interceptAt m (P.pt a) ≤ interceptAt m (P.pt b)
  letI : IsTrans (Fin n) rel := ⟨fun _ _ _ ha hb => ha.trans hb⟩
  apply List.isChain_iff_pairwise.mp
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b pre post he
  have hSlope := hSlopes (a,b) (MeetingTree.neighbors_mem.mpr ⟨pre,post,he⟩)
  rw [he] at hOrder
  have hAB := (List.pairwise_cons.mp (List.pairwise_append.mp hOrder).2.1).1 b List.mem_cons_self
  exact intercept_le_of_slope_le hAB hSlope

private theorem intercepts_antitone (P : Input n) (m : ℝ) {vertices : List (Fin n)}
    (hOrder : vertices.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hSlopes : ∀ e ∈ neighbors vertices, slope (P.pt e.1) (P.pt e.2) ≤ m) :
    vertices.Pairwise (fun a b => interceptAt m (P.pt b) ≤ interceptAt m (P.pt a)) := by
  let rel : Fin n → Fin n → Prop := fun a b => interceptAt m (P.pt b) ≤ interceptAt m (P.pt a)
  letI : IsTrans (Fin n) rel := ⟨fun _ _ _ ha hb => hb.trans ha⟩
  apply List.isChain_iff_pairwise.mp
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b pre post he
  have hSlope := hSlopes (a,b) (MeetingTree.neighbors_mem.mpr ⟨pre,post,he⟩)
  rw [he] at hOrder
  have hAB := (List.pairwise_cons.mp (List.pairwise_append.mp hOrder).2.1).1 b List.mem_cons_self
  exact intercept_ge_of_slope_ge hAB hSlope

/-- A slope between the incoming and outgoing slope ranges supports the whole arm. -/
theorem projected_arm_support_line (P : Input n) (m : ℝ) (pivot : Fin n) (left right : List (Fin n))
    (hOrder : (left ++ pivot :: right).Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hLeft : ∀ e ∈ neighbors (left ++ [pivot]), m ≤ slope (P.pt e.1) (P.pt e.2))
    (hRight : ∀ e ∈ neighbors (pivot :: right), slope (P.pt e.1) (P.pt e.2) ≤ m) :
    ∀ x ∈ left ++ pivot :: right, (P.pt x).2 ≤ (P.pt pivot).2 + m*((P.pt x).1-(P.pt pivot).1) := by
  have hOrderLeft : (left ++ [pivot]).Pairwise fun a b => (P.pt a).1 < (P.pt b).1 := by
    exact List.Pairwise.sublist
      (List.Sublist.append (List.Sublist.refl _) (List.singleton_sublist.mpr List.mem_cons_self)) hOrder
  have hOrderRight := (List.pairwise_append.mp hOrder).2.1
  have hSupportLeft := intercepts_monotone P m hOrderLeft hLeft
  have hSupportRight := intercepts_antitone P m hOrderRight hRight
  intro x hx
  have hLine : interceptAt m (P.pt x) ≤ interceptAt m (P.pt pivot) := by
    rcases List.mem_append.mp hx with h | h
    · exact (List.pairwise_append.mp hSupportLeft).2.2 x h pivot List.mem_cons_self
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_rfl
      · exact (List.pairwise_cons.mp hSupportRight).1 x h
  unfold interceptAt at hLine
  linarith

/-- A negative incoming orientation puts the incoming edge slope above the ray
from the pivot to the query. -/
theorem incoming_orientation_slope {a b target : Point}
    (hAB : a.1 < b.1) (hAhead : b.1 < target.1) (hTest : orient a b target < 0) :
    slope b target < slope a b := by
  rw [orient_eq_height hAB.ne'] at hTest
  have hGap : target.2 < height a b target.1 := by
    by_contra! hNonneg
    exact hTest.not_ge (mul_nonneg (sub_pos.mpr hAB).le (sub_nonneg.mpr hNonneg))
  have hAnchor := height_right (a := a) (b := b) hAB.ne'
  change (target.2-b.2)/(target.1-b.1) < slope a b
  apply (div_lt_iff₀ (sub_pos.mpr hAhead)).mpr
  unfold height at hAnchor hGap
  nlinarith only [hGap,hAnchor]

/-- A nonnegative outgoing orientation puts the outgoing edge slope below the
ray from the pivot to the query. -/
theorem outgoing_orientation_slope {b c target : Point}
    (hBC : b.1 < c.1) (hAhead : b.1 < target.1) (hTest : 0 ≤ orient b c target) :
    slope b c ≤ slope b target := by
  rw [orient_eq_height hBC.ne'] at hTest
  have hGap := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hBC)).mp hTest)
  unfold height at hGap
  change slope b c ≤ (target.2-b.2)/(target.1-b.1)
  apply (le_div_iff₀ (sub_pos.mpr hAhead)).mpr
  linarith only [hGap]

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
