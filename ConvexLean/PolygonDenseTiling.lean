import ConvexLean.PolygonDenseLower

/-! Triangulation changes between consecutive near anchors by local diagonal flips. -/

namespace ConvexLean.PolygonDenseLower

open Projection (triangle mem_triangle_iff)
open PolygonVisibility (Sees)

private theorem triangle_left {a b c u v : Point}
    (ha : 0 ≤ orient u v a) (hb : 0 ≤ orient u v b) (hc : 0 ≤ orient u v c) :
    triangle a b c ⊆ {z | 0 ≤ orient u v z} := by
  refine convexHull_min ?_ (convex_orient_halfplane _ _)
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

private theorem oriented_quadrilateral {a b c d : Point}
    (habc : 0 < orient a b c) (habd : 0 < orient a b d)
    (hacd : 0 < orient a c d) (hbcd : 0 < orient b c d) :
    triangle a b c ∪ triangle a c d =
      {z | 0 ≤ orient a b z ∧ 0 ≤ orient b c z ∧ 0 ≤ orient c d z ∧ 0 ≤ orient d a z} := by
  have supportAB : triangle a b c ∪ triangle a c d ⊆ {z | 0 ≤ orient a b z} := by
    apply Set.union_subset
    · exact triangle_left (by simp [orient]) (by unfold orient; ring_nf; exact le_rfl) habc.le
    · exact triangle_left (by simp [orient]) habc.le habd.le
  have supportBC : triangle a b c ∪ triangle a c d ⊆ {z | 0 ≤ orient b c z} := by
    have h : 0 ≤ orient b c a := by rw [← orient_cycle a b c]; exact habc.le
    apply Set.union_subset
    · exact triangle_left h (by simp [orient]) (by unfold orient; ring_nf; exact le_rfl)
    · exact triangle_left h (by unfold orient; ring_nf; exact le_rfl) hbcd.le
  have supportCD : triangle a b c ∪ triangle a c d ⊆ {z | 0 ≤ orient c d z} := by
    have ha : 0 ≤ orient c d a := by rw [← orient_cycle a c d]; exact hacd.le
    have hb : 0 ≤ orient c d b := by rw [← orient_cycle b c d]; exact hbcd.le
    apply Set.union_subset
    · exact triangle_left ha hb (by simp [orient])
    · exact triangle_left ha (by simp [orient]) (by unfold orient; ring_nf; exact le_rfl)
  have supportDA : triangle a b c ∪ triangle a c d ⊆ {z | 0 ≤ orient d a z} := by
    have hb : 0 ≤ orient d a b := by rw [orient_cycle d a b]; exact habd.le
    have hc : 0 ≤ orient d a c := by rw [orient_cycle d a c]; exact hacd.le
    apply Set.union_subset
    · exact triangle_left (by unfold orient; ring_nf; exact le_rfl) hb hc
    · exact triangle_left (by unfold orient; ring_nf; exact le_rfl) hc (by simp [orient])
  ext z
  constructor
  · intro hz
    exact ⟨supportAB hz,supportBC hz,supportCD hz,supportDA hz⟩
  · rintro ⟨hab,hbc,hcd,hda⟩
    rcases le_total 0 (orient a c z) with h | h
    · exact Or.inr ((mem_triangle_iff hacd).mpr ⟨h,hcd,hda⟩)
    · have hRev : 0 ≤ orient c a z := by rw [orient_swap]; exact neg_nonneg.mpr h
      exact Or.inl ((mem_triangle_iff habc).mpr ⟨hab,hbc,hRev⟩)

theorem quadrilateral_flip {a b c d : Point}
    (habc : 0 < orient a b c) (habd : 0 < orient a b d)
    (hacd : 0 < orient a c d) (hbcd : 0 < orient b c d) :
    triangle a b c ∪ triangle a c d = triangle b c d ∪ triangle b d a := by
  have hBDA : 0 < orient b d a := by rw [← orient_cycle a b d]; exact habd
  have hBCA : 0 < orient b c a := by rw [← orient_cycle a b c]; exact habc
  have hCDA : 0 < orient c d a := by rw [← orient_cycle a c d]; exact hacd
  rw [oriented_quadrilateral habc habd hacd hbcd,oriented_quadrilateral hbcd hBCA hBDA hCDA]
  ext z
  simp only [Set.mem_setOf_eq]
  tauto

private theorem flip_region {R : Set Point} {a b c d : Point}
    (habc : 0 < orient a b c) (habd : 0 < orient a b d) (hacd : 0 < orient a c d)
    (hbcd : 0 < orient b c d) (hOld₁ : triangle a b c ⊆ R) (hOld₂ : triangle a c d ⊆ R) :
    triangle d b c ⊆ R ∧ triangle b d a ⊆ R := by
  have h : triangle b c d ∪ triangle b d a ⊆ R := by
    rw [← quadrilateral_flip habc habd hacd hbcd]
    exact Set.union_subset hOld₁ hOld₂
  rw [Projection.triangle_rotate d b c]
  exact ⟨Set.subset_union_left.trans h,Set.subset_union_right.trans h⟩

private theorem slope_left {a b c : Point} (hab : a.1 < b.1) (hac : a.1 < c.1)
    (h : slope a b < slope a c) : 0 < orient a b c := by
  rw [CrossingBound.orient_eq_slope_difference hab.ne' hac.ne']
  exact mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hac)) (sub_pos.mpr h)

theorem separated_cell_turns {a d b c : Point} (ha : a.1 < d.1) (hb : d.1 < b.1)
    (hc : d.1 < c.1) (hAB : slope a b < slope a d) (hAC : slope a c < slope a d)
    (hRemoteA : 0 < orient a b c) (hRemoteD : 0 < orient d b c) :
    0 < orient a b c ∧ 0 < orient a b d ∧ 0 < orient a c d ∧ 0 < orient b c d :=
  ⟨hRemoteA,slope_left (ha.trans hb) ha hAB,slope_left (ha.trans hc) ha hAC,
    by rw [← orient_cycle d b c]; exact hRemoteD⟩

section Sweep

variable {R : Set Point} (A Y : ℕ → Point)

theorem flip_row (i r : ℕ)
    (hTurns : ∀ j < r, 0 < orient (A i) (Y j) (Y (j+1)) ∧
      0 < orient (A i) (Y j) (A (i+1)) ∧ 0 < orient (A i) (Y (j+1)) (A (i+1)) ∧
      0 < orient (Y j) (Y (j+1)) (A (i+1)))
    (hOld : ∀ j < r, triangle (A i) (Y j) (Y (j+1)) ⊆ R)
    (hEnd : triangle (Y r) (A (i+1)) (A i) ⊆ R) :
    (∀ j < r, triangle (A (i+1)) (Y j) (Y (j+1)) ⊆ R) ∧
      ∀ j ≤ r, triangle (Y j) (A (i+1)) (A i) ⊆ R := by
  induction r with
  | zero =>
    refine ⟨fun j hj => (Nat.not_lt_zero j hj).elim,?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hEnd
  | succ r ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hTurns r (Nat.lt_succ_self _)
    have hPrev : triangle (A i) (Y (r+1)) (A (i+1)) ⊆ R := by
      rw [Projection.triangle_rotate]
      exact hEnd
    obtain ⟨hNew,hStrip⟩ := flip_region h₁ h₂ h₃ h₄ (hOld r (Nat.lt_succ_self _)) hPrev
    obtain ⟨hRows,hStrips⟩ := ih (fun j hj => hTurns j (hj.trans (Nat.lt_succ_self _)))
      (fun j hj => hOld j (hj.trans (Nat.lt_succ_self _))) hStrip
    refine ⟨?_,?_⟩
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hRows j h
      · exact hNew
    · intro j hj
      rcases lt_or_eq_of_le hj with h | rfl
      · exact hStrips j (Nat.le_of_lt_succ h)
      · exact hEnd

theorem all_rows_of_first (a r : ℕ)
    (hTurns : ∀ i < a, ∀ j < r, 0 < orient (A i) (Y j) (Y (j+1)) ∧
      0 < orient (A i) (Y j) (A (i+1)) ∧ 0 < orient (A i) (Y (j+1)) (A (i+1)) ∧
      0 < orient (Y j) (Y (j+1)) (A (i+1)))
    (hFirst : ∀ j < r, triangle (A 0) (Y j) (Y (j+1)) ⊆ R)
    (hEnd : ∀ i < a, triangle (Y r) (A (i+1)) (A i) ⊆ R) :
    (∀ i ≤ a, ∀ j < r, triangle (A i) (Y j) (Y (j+1)) ⊆ R) ∧
      ∀ i < a, ∀ j ≤ r, triangle (Y j) (A (i+1)) (A i) ⊆ R := by
  induction a with
  | zero =>
    refine ⟨?_,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hFirst
  | succ a ih =>
    obtain ⟨hRows,hStrips⟩ := ih (fun i hi => hTurns i (hi.trans (Nat.lt_succ_self _)))
      (fun i hi => hEnd i (hi.trans (Nat.lt_succ_self _)))
    obtain ⟨hNew,hStrip⟩ := flip_row A Y a r (hTurns a (Nat.lt_succ_self _))
      (hRows a le_rfl) (hEnd a (Nat.lt_succ_self _))
    refine ⟨?_,?_⟩
    · intro i hi
      rcases lt_or_eq_of_le hi with h | rfl
      · exact hRows i (Nat.le_of_lt_succ h)
      · exact hNew
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hStrips i h
      · exact hStrip

end Sweep

end ConvexLean.PolygonDenseLower
