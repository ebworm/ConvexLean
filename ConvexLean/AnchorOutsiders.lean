import ConvexLean.AnchorHullStability
import ConvexLean.PolygonCliqueGeometry

/-! An omitted input point of an empty hull is strictly outside in general position. -/

namespace ConvexLean.AnchorArc

open Projection PolygonVisibility

theorem outside_emptyHull {n : ℕ} {P : Input n} (hGP : GeneralPosition P)
    {s : Finset (Fin n)} {q : Fin n} (hq : q ∉ s) (he : IsEmptyHull P s) :
    P.pt q ∉ convexHull ℝ (pts P s) := by
  intro h
  have hFresh {z : Point} (hz : z ∈ pts P s) : z ≠ P.pt q := by
    rintro rfl
    obtain ⟨i, hi, hEq⟩ := hz
    exact hq (P.distinct hEq ▸ hi)
  have hTurn {a b : Point} (ha : a ∈ pts P s) (hb : b ∈ pts P s) (hab : a ≠ b) :
      orient a b (P.pt q) ≠ 0 := by
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact hGP i j q (fun e => hab (congrArg P.pt e)) (fun e => hq (e ▸ hi)) (fun e => hq (e ▸ hj))
  have hTriangle {a b c : Point} (ha : a ∈ pts P s) (hb : b ∈ pts P s) (hc : c ∈ pts P s)
      (hPos : 0 < orient a b c) (hMem : P.pt q ∈ triangle a b c) : False := by
    obtain ⟨hab, hbc, hca⟩ := (mem_triangle_iff hPos).mp hMem
    have ha' : a ≠ b := by rintro rfl; simp [orient] at hPos
    have hb' : b ≠ c := by rintro rfl; simp [orient, mul_comm] at hPos
    have hc' : c ≠ a := by rintro rfl; simp [orient] at hPos
    have hI := (mem_interior_triangle_iff hPos).mpr
      ⟨lt_of_le_of_ne hab (hTurn ha hb ha').symm,
        lt_of_le_of_ne hbc (hTurn hb hc hb').symm,
        lt_of_le_of_ne hca (hTurn hc ha hc').symm⟩
    apply he q
    apply interior_mono _ hI
    apply convexHull_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rcases caratheodory_planar h with ⟨a, ha, hA⟩ | ⟨a, ha, b, hb, hab, hSeg⟩ |
    ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hMem⟩
  · exact hFresh ha hA.symm
  · exact (hTurn ha hb hab) (segment_collinear hSeg)
  · have hN : orient a b c ≠ 0 := by
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, _, rfl⟩ := hb
      obtain ⟨k, _, rfl⟩ := hc
      exact hGP i j k (fun e => hab (congrArg P.pt e)) (fun e => hac (congrArg P.pt e)) (fun e => hbc (congrArg P.pt e))
    rcases lt_or_gt_of_ne hN with hNeg | hPos
    · have hFlip : triangle a b c = triangle b a c := by
        unfold triangle
        congr 1
        ext x
        simp [or_left_comm]
      rw [hFlip] at hMem
      exact hTriangle hb ha hc (by rw [orient_swap]; exact neg_pos.mpr hNeg) hMem
    · exact hTriangle ha hb hc hPos hMem

end ConvexLean.AnchorArc
