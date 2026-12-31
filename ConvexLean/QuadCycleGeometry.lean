import ConvexLean.EmptyQuadIncidence
import ConvexLean.SupportingEdges

/-! The two possible diagonals of an oppositely glued quadrilateral.
The second is available precisely when the four vertices are convex. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Projection (EmptyTriangle GeneralPosition triangle mem_triangle_iff mem_interior_triangle_iff)
open scoped List

variable {n : Nat} {P : Input n} {a b c d : Fin n}

private abbrev turn (P : Input n) (u v w : Fin n) : ℝ := orient (P.pt u) (P.pt v) (P.pt w)

structure FourDistinct (a b c d : Fin n) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

theorem glued_distinct (hc : Partner P true a b c) (hd : Partner P false a b d) :
    FourDistinct a b c d := by
  have hC : 0 < turn P a b c := hc.1
  have hD : turn P a b d < 0 := hd.1
  constructor
  · rintro rfl; simp [turn, orient] at hC
  · rintro rfl; simp [turn, orient] at hC
  · rintro rfl; simp [turn, orient] at hD
  · rintro rfl; simp [turn, orient, mul_comm] at hC
  · rintro rfl; simp [turn, orient, mul_comm] at hD
  · rintro rfl; exact hD.not_ge hC.le

theorem glued_triangles_intersect_segment (hc : Partner P true a b c) (hd : Partner P false a b d) :
    triangle (P.pt a) (P.pt b) (P.pt c) ∩ triangle (P.pt a) (P.pt b) (P.pt d) =
      segment ℝ (P.pt a) (P.pt b) := by
  have hAB : P.pt a ∈ ({P.pt a, P.pt b, P.pt c} : Set Point) := by simp
  have hBB : P.pt b ∈ ({P.pt a, P.pt b, P.pt c} : Set Point) := by simp
  have hOn := (convexHull_supporting_segment hAB hBB (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hc.1))).2
  apply Set.Subset.antisymm
  · intro z hz
    rw [← hOn]
    exact ⟨hz.1, glued_triangles_intersect_on_line hc hd hz⟩
  · intro z hz
    exact ⟨segment_subset_convexHull hAB hBB hz,
      segment_subset_convexHull (by simp) (by simp) hz⟩

private theorem segment_endpoint_on_base {u v w z : Point} (h : orient u v w ≠ 0)
    (hz : z ∈ segment ℝ u w) (hLine : orient u v z = 0) : z = u := by
  obtain ⟨r, s, _, _, hsum, rfl⟩ := hz
  have hEval : orient u v (r • u + s • w) = s * orient u v w := by
    unfold orient
    change (v.1 - u.1) * (r * u.2 + s * w.2 - u.2) -
      (v.2 - u.2) * (r * u.1 + s * w.1 - u.1) = _
    linear_combination ((v.1 - u.1) * u.2 - (v.2 - u.2) * u.1) * hsum
  have hs : s = 0 := (mul_eq_zero.mp (hEval ▸ hLine)).resolve_right h
  have hr : r = 1 := by simpa [hs] using hsum
  simp [hr, hs]

theorem glued_nonadjacent_edges_disjoint (hc : Partner P true a b c) (hd : Partner P false a b d) :
    Disjoint (segment ℝ (P.pt a) (P.pt c)) (segment ℝ (P.pt b) (P.pt d)) ∧
      Disjoint (segment ℝ (P.pt b) (P.pt c)) (segment ℝ (P.pt a) (P.pt d)) := by
  have hC : 0 < turn P a b c := hc.1
  have hD : turn P a b d < 0 := hd.1
  have hne : a ≠ b := (glued_distinct hc hd).ab
  have hOnLine {u v : Fin n} {z : Point} (hU : u = a ∨ u = b) (hV : v = a ∨ v = b)
      (hu : z ∈ segment ℝ (P.pt u) (P.pt c)) (hv : z ∈ segment ℝ (P.pt v) (P.pt d)) :
      orient (P.pt a) (P.pt b) z = 0 := by
    have hu₀ : P.pt u ∈ ({P.pt a, P.pt b, P.pt c} : Set Point) := by
      rcases hU with rfl | rfl <;> simp
    have hv₀ : P.pt v ∈ ({P.pt a, P.pt b, P.pt d} : Set Point) := by
      rcases hV with rfl | rfl <;> simp
    exact glued_triangles_intersect_on_line hc hd
      ⟨segment_subset_convexHull hu₀ (by simp) hu, segment_subset_convexHull hv₀ (by simp) hv⟩
  have hCL : turn P b a c ≠ 0 := by rw [turn, orient_swap]; exact neg_ne_zero.mpr hC.ne'
  have hDL : turn P b a d ≠ 0 := by rw [turn, orient_swap]; exact neg_ne_zero.mpr hD.ne
  constructor <;> apply Set.disjoint_left.mpr
  · intro z hz hw
    have hLine := hOnLine (Or.inl rfl) (Or.inr rfl) hz hw
    have h₁ := segment_endpoint_on_base hC.ne' hz hLine
    have hRev : orient (P.pt b) (P.pt a) z = 0 := by rw [orient_swap, hLine, neg_zero]
    exact hne (P.distinct (h₁.symm.trans (segment_endpoint_on_base hDL hw hRev)))
  · intro z hz hw
    have hLine := hOnLine (Or.inr rfl) (Or.inl rfl) hz hw
    have h₂ := segment_endpoint_on_base hD.ne hw hLine
    have hRev : orient (P.pt b) (P.pt a) z = 0 := by rw [orient_swap, hLine, neg_zero]
    exact hne (P.distinct (h₂.symm.trans (segment_endpoint_on_base hCL hz hRev)))

theorem alternate_order (hc : Partner P true a b c) (hd : Partner P false a b d) :
    turn P c d a < turn P c d b := by
  have hC : 0 < turn P a b c := hc.1
  have hD : turn P a b d < 0 := hd.1
  have he : turn P c d b - turn P c d a = turn P a b c - turn P a b d := by
    unfold turn orient
    ring
  linarith only [he, hC, hD]

private theorem forbids_triangle (P : Input n) (s : Finset (Fin n))
    (hs : InConvexPosition (pts P s)) {w x y z : Fin n} (hw : w ∈ s)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hIn : P.pt w ∈ triangle (P.pt x) (P.pt y) (P.pt z)) : False := by
  apply (position_iff _).mp hs (P.pt w) ⟨w, hw, rfl⟩
  apply convexHull_mono _ hIn
  intro point hp
  rcases (show point = P.pt x ∨ point = P.pt y ∨ point = P.pt z from by simpa using hp) with h | h | h
  · exact ⟨⟨x, hx, h.symm⟩, fun he => hwx (P.distinct ((Set.mem_singleton_iff.mp he).symm.trans h))⟩
  · exact ⟨⟨y, hy, h.symm⟩, fun he => hwy (P.distinct ((Set.mem_singleton_iff.mp he).symm.trans h))⟩
  · exact ⟨⟨z, hz, h.symm⟩, fun he => hwz (P.distinct ((Set.mem_singleton_iff.mp he).symm.trans h))⟩

theorem convex_alternate_signs (hGP : GeneralPosition P) (hc : Partner P true a b c)
    (hd : Partner P false a b d) (hConvex : InConvexPosition (pts P {a, b, c, d})) :
    turn P c d a < 0 ∧ 0 < turn P c d b := by
  classical
  have hn := glued_distinct hc hd
  have hlt := alternate_order hc hd
  have hC : 0 < turn P a b c := hc.1
  have hD : turn P a b d < 0 := hd.1
  have hADB : 0 < turn P a d b := by
    rw [turn, orient_swap_last]
    exact neg_pos.mpr hD
  have hDBA : 0 < turn P d b a := by simpa only [turn, ← orient_cycle (P.pt a) _ _] using hADB
  have hBCA : 0 < turn P b c a := by simpa only [turn, ← orient_cycle (P.pt a) _ _] using hC
  have hCAB : 0 < turn P c a b := by simpa only [turn, orient_cycle (P.pt c) _ _] using hC
  constructor
  · by_contra! h0
    have hA : 0 < turn P c d a := h0.lt_of_ne (hGP c d a hn.cd hn.ac.symm hn.ad.symm).symm
    have hB : 0 < turn P c d b := hA.trans hlt
    have hTri : 0 < turn P d b c := by simpa only [turn, ← orient_cycle (P.pt c) _ _] using hB
    exact forbids_triangle P {a, b, c, d} hConvex (by simp) (by simp) (by simp) (by simp)
      hn.ad hn.ab hn.ac ((mem_triangle_iff hTri).mpr ⟨hDBA.le, hBCA.le, hA.le⟩)
  · by_contra! h0
    have hB : turn P c d b < 0 := h0.lt_of_ne (hGP c d b hn.cd hn.bc.symm hn.bd.symm)
    have hA : turn P c d a < 0 := hlt.trans hB
    have hTri : 0 < turn P d c a := by rw [turn, orient_swap]; exact neg_pos.mpr hA
    have hDCB : 0 < turn P d c b := by rw [turn, orient_swap]; exact neg_pos.mpr hB
    exact forbids_triangle P {a, b, c, d} hConvex (by simp) (by simp) (by simp) (by simp)
      hn.bd hn.bc hn.ab.symm ((mem_triangle_iff hTri).mpr ⟨hDCB.le, hCAB.le, hADB.le⟩)

private theorem four_sublist {V : Type} {a b c d x y z : V} (h : [x, y, z] <+ [a, b, c, d]) :
    [x, y, z] = [a, b, c] ∨ [x, y, z] = [a, b, d] ∨
      [x, y, z] = [a, c, d] ∨ [x, y, z] = [b, c, d] := by
  rcases List.sublist_cons_iff.mp h with h | ⟨rest, he, hTail⟩
  · exact Or.inr (Or.inr (Or.inr (h.eq_of_length_le (by simp))))
  · obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rcases List.sublist_cons_iff.mp hTail with hTail | ⟨rest, he, hTail⟩
    · exact Or.inr (Or.inr (Or.inl (congrArg (List.cons _) (hTail.eq_of_length_le (by simp)))))
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      have hz : z ∈ [c, d] := List.singleton_sublist.mp hTail
      rcases (show z = c ∨ z = d from by simpa using hz) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

theorem ccw_of_alternate_signs (hc : Partner P true a b c) (hd : Partner P false a b d)
    (hAltA : turn P c d a < 0) (hAltB : 0 < turn P c d b) : CCW P [a, d, b, c] := by
  have hD : turn P a b d < 0 := hd.1
  have hADB : 0 < turn P a d b := by rw [turn, orient_swap_last]; exact neg_pos.mpr hD
  have hADC : 0 < turn P a d c := by
    rw [turn, orient_swap_last, orient_cycle (P.pt a) _ _]
    exact neg_pos.mpr hAltA
  have hDBC : 0 < turn P d b c := by
    rw [turn, orient_cycle (P.pt d) _ _, orient_cycle (P.pt b) _ _]
    exact hAltB
  intro x y z h
  rcases four_sublist h with hEq | hEq | hEq | hEq
  · obtain ⟨rfl, rfl, rfl⟩ : x = a ∧ y = d ∧ z = b := by simpa using hEq
    exact hADB
  · obtain ⟨rfl, rfl, rfl⟩ : x = a ∧ y = d ∧ z = c := by simpa using hEq
    exact hADC
  · obtain ⟨rfl, rfl, rfl⟩ : x = a ∧ y = b ∧ z = c := by simpa using hEq
    exact hc.1
  · obtain ⟨rfl, rfl, rfl⟩ : x = d ∧ y = b ∧ z = c := by simpa using hEq
    exact hDBC

theorem convex_of_alternate_signs (hc : Partner P true a b c) (hd : Partner P false a b d)
    (hAltA : turn P c d a < 0) (hAltB : 0 < turn P c d b) :
    InConvexPosition (pts P {a, b, c, d}) := by
  have h := position_of_ccw (ccw_of_alternate_signs hc hd hAltA hAltB) (by simp)
  have he : ([a, d, b, c] : List (Fin n)).toFinset = {a, b, c, d} := by ext u; simp [or_left_comm, or_comm]
  rwa [he] at h

private theorem hull_side_of_ccw {u v : Fin n} {rest : List (Fin n)}
    (h : CCW P (u :: v :: rest)) {z : Point}
    (hz : z ∈ convexHull ℝ (pts P (u :: v :: rest).toFinset)) :
    0 ≤ orient (P.pt u) (P.pt v) z := by
  refine convexHull_min ?_ (convex_orient_halfplane _ _) hz
  rintro _ ⟨q, hq, rfl⟩
  change q ∈ (u :: v :: rest).toFinset at hq
  rw [List.mem_toFinset] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · simp [orient]
  rcases List.mem_cons.mp hq with rfl | hq
  · simp [orient, mul_comm]
  · exact (ccw_first_edge_support h hq).le

private theorem triangle_flip (x y z : Point) : triangle x y z = triangle y x z := by
  unfold triangle
  congr 1
  ext w
  simp [or_left_comm]

theorem Partner.flip {pos : Bool} (h : Partner P pos a b c) : Partner P (!pos) b a c := by
  have hEmpty : EmptyTriangle P b a c := by
    intro i
    rw [triangle_flip (P.pt b) (P.pt a)]
    exact h.2 i
  refine ⟨?_, hEmpty⟩
  cases pos
  · change 0 < turn P b a c
    rw [turn, orient_swap]
    exact neg_pos.mpr h.1
  · change turn P b a c < 0
    rw [turn, orient_swap]
    exact neg_neg_of_pos h.1

theorem convex_glued_hull (hc : Partner P true a b c) (hd : Partner P false a b d)
    (hAltA : turn P c d a < 0) (hAltB : 0 < turn P c d b) :
    convexHull ℝ (pts P {a, b, c, d}) =
      triangle (P.pt a) (P.pt b) (P.pt c) ∪ triangle (P.pt a) (P.pt b) (P.pt d) := by
  classical
  have hCCW := ccw_of_alternate_signs hc hd hAltA hAltB
  have h₁ : CCW P [d, b, c, a] := by
    simpa using (ccw_append_comm (l := [a]) (r := [d, b, c]) hCCW)
  have h₂ : CCW P [b, c, a, d] := by
    simpa using (ccw_append_comm (l := [a, d]) (r := [b, c]) hCCW)
  have h₃ : CCW P [c, a, d, b] := by
    simpa using (ccw_append_comm (l := [a, d, b]) (r := [c]) hCCW)
  have hHull (l : List (Fin n)) (h : ∀ q, q ∈ l ↔ q ∈ ({a, b, c, d} : Finset (Fin n))) :
      l.toFinset = {a, b, c, d} := by
    ext q
    rw [List.mem_toFinset, h]
  have hs₀ := hHull [a, d, b, c] (by intro q; simp [or_left_comm, or_comm])
  have hs₁ := hHull [d, b, c, a] (by intro q; simp [or_left_comm, or_comm])
  have hs₂ := hHull [b, c, a, d] (by intro q; simp [or_left_comm, or_comm])
  have hs₃ := hHull [c, a, d, b] (by intro q; simp [or_left_comm, or_comm])
  apply Set.Subset.antisymm
  · intro z hz
    have hAD := hull_side_of_ccw hCCW (by rwa [hs₀])
    have hDB := hull_side_of_ccw h₁ (by rwa [hs₁])
    have hBC := hull_side_of_ccw h₂ (by rwa [hs₂])
    have hCA := hull_side_of_ccw h₃ (by rwa [hs₃])
    by_cases hAB : 0 ≤ orient (P.pt a) (P.pt b) z
    · exact Or.inl ((mem_triangle_iff hc.1).mpr ⟨hAB, hBC, hCA⟩)
    · right
      rw [triangle_flip]
      have hRev : 0 < turn P b a d := by rw [turn, orient_swap]; exact neg_pos.mpr hd.1
      refine (mem_triangle_iff hRev).mpr ⟨?_, hAD, hDB⟩
      rw [orient_swap (P.pt b) (P.pt a)]
      exact neg_nonneg.mpr (le_of_not_ge hAB)
  · have hTriangle (u v w : Fin n) (hu : u ∈ ({a,b,c,d} : Finset (Fin n)))
        (hv : v ∈ ({a,b,c,d} : Finset (Fin n))) (hw : w ∈ ({a,b,c,d} : Finset (Fin n))) :
        triangle (P.pt u) (P.pt v) (P.pt w) ⊆ convexHull ℝ (pts P {a,b,c,d}) := by
      refine convexHull_mono ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩
      · exact ⟨w, hw, rfl⟩
    exact Set.union_subset (hTriangle a b c (by simp) (by simp) (by simp))
      (hTriangle a b d (by simp) (by simp) (by simp))

theorem alternate_partners (hGP : GeneralPosition P) (hc : Partner P true a b c)
    (hd : Partner P false a b d) (hAltA : turn P c d a < 0) (hAltB : 0 < turn P c d b) :
    Partner P true c d b ∧ Partner P false c d a := by
  have hHull := convex_glued_hull hc hd hAltA hAltB
  have hVertices {v : Fin n} (hv : P.pt v ∈ convexHull ℝ (pts P {a, b, c, d})) :
      v = a ∨ v = b ∨ v = c ∨ v = d := glued_only_vertices hGP hc hd (hHull ▸ hv)
  have hEmpty {u v w x : Fin n} (hPos : 0 < turn P u v w) (hNeg : turn P u v x < 0)
      (hMembers : ∀ i, i = u ∨ i = v ∨ i = w → i ∈ ({a,b,c,d} : Finset (Fin n)))
      (hFour : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d → i = u ∨ i = v ∨ i = w ∨ i = x) :
      EmptyTriangle P u v w := by
    intro i hi
    have hiClosed := interior_subset hi
    have hSub : triangle (P.pt u) (P.pt v) (P.pt w) ⊆ convexHull ℝ (pts P {a,b,c,d}) := by
      refine convexHull_mono ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨u, hMembers u (Or.inl rfl), rfl⟩
      · exact ⟨v, hMembers v (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨w, hMembers w (Or.inr (Or.inr rfl)), rfl⟩
    have ⟨hi₁, hi₂, hi₃⟩ := (mem_interior_triangle_iff hPos).mp hi
    rcases hFour i (hVertices (hSub hiClosed)) with rfl | rfl | rfl | rfl
    · simp [orient] at hi₁
    · simp [orient] at hi₂
    · simp [orient] at hi₃
    · exact hNeg.not_gt hi₁
  refine ⟨⟨hAltB, hEmpty hAltB hAltA ?_ ?_⟩, ⟨hAltA, ?_⟩⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro i hi
    tauto
  · have hRevA : 0 < turn P d c a := by rw [turn, orient_swap]; exact neg_pos.mpr hAltA
    have hRevB : turn P d c b < 0 := by rw [turn, orient_swap]; exact neg_neg_of_pos hAltB
    have hRevEmpty := hEmpty hRevA hRevB (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto) (by intro i hi; tauto)
    intro i
    rw [triangle_flip (P.pt c) (P.pt d)]
    exact hRevEmpty i

end ConvexLean.EmptyQuadIncidence
