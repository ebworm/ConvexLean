import ConvexLean.ProjectionTriangle
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Opposite-side empty triangle pairs and their distinguished diagonal. -/

namespace ConvexLean.EmptyQuadIncidence

open Projection (GeneralPosition EmptyTriangle triangle mem_triangle_iff mem_interior_triangle_iff)
open scoped BigOperators

variable {n : ℕ}

def Partner (P : Input n) (pos : Bool) (a b c : Fin n) : Prop :=
  (if pos then 0 < orient (P.pt a) (P.pt b) (P.pt c)
    else orient (P.pt a) (P.pt b) (P.pt c) < 0) ∧ EmptyTriangle P a b c

noncomputable def partners (P : Input n) (pos : Bool) (a b : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Partner P pos a b)

@[simp] theorem mem_partners {P : Input n} {pos : Bool} {a b c : Fin n} :
    c ∈ partners P pos a b ↔ Partner P pos a b c := by
  classical
  simp [partners]

private theorem triangle_swap (a b c : Point) : triangle a b c = triangle b a c := by
  unfold triangle
  congr 1
  ext x
  simp [or_left_comm]

private theorem distinct_of_positive {a b c : Point} (h : 0 < orient a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [orient, mul_comm] at h

theorem empty_triangle_only_vertices {P : Input n} (hGP : GeneralPosition P)
    {a b c z : Fin n} (hPos : 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (hEmpty : EmptyTriangle P a b c)
    (hz : P.pt z ∈ triangle (P.pt a) (P.pt b) (P.pt c)) : z = a ∨ z = b ∨ z = c := by
  by_contra! hOutside
  obtain ⟨hab, hac, hbc⟩ := distinct_of_positive hPos
  have hab' : a ≠ b := fun h => hab (congrArg P.pt h)
  have hac' : a ≠ c := fun h => hac (congrArg P.pt h)
  have hbc' : b ≠ c := fun h => hbc (congrArg P.pt h)
  obtain ⟨hAB, hBC, hCA⟩ := (mem_triangle_iff hPos).mp hz
  exact hEmpty z ((mem_interior_triangle_iff hPos).mpr
    ⟨hAB.lt_of_ne (hGP a b z hab' hOutside.1.symm hOutside.2.1.symm).symm,
      hBC.lt_of_ne (hGP b c z hbc' hOutside.2.1.symm hOutside.2.2.symm).symm,
      hCA.lt_of_ne (hGP c a z hac'.symm hOutside.2.2.symm hOutside.1.symm).symm⟩)

theorem glued_only_vertices {P : Input n} (hGP : GeneralPosition P) {a b c d z : Fin n}
    (hc : Partner P true a b c) (hd : Partner P false a b d)
    (hz : P.pt z ∈ triangle (P.pt a) (P.pt b) (P.pt c) ∪ triangle (P.pt a) (P.pt b) (P.pt d)) :
    z = a ∨ z = b ∨ z = c ∨ z = d := by
  have hRev : 0 < orient (P.pt b) (P.pt a) (P.pt d) := by
    rw [orient_swap (P.pt b) (P.pt a)]
    exact neg_pos.mpr hd.1
  rcases hz with hz | hz
  · rcases empty_triangle_only_vertices hGP hc.1 hc.2 hz with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
  · rw [triangle_swap] at hz
    have hEmptyRev : EmptyTriangle P b a d := by
      intro v
      rw [triangle_swap (P.pt b) (P.pt a)]
      exact hd.2 v
    rcases empty_triangle_only_vertices hGP hRev hEmptyRev hz with he | he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inr he))

theorem glued_triangles_intersect_on_line {P : Input n} {a b c d : Fin n} {z : Point}
    (hc : Partner P true a b c) (hd : Partner P false a b d)
    (hz : z ∈ triangle (P.pt a) (P.pt b) (P.pt c) ∩ triangle (P.pt a) (P.pt b) (P.pt d)) :
    orient (P.pt a) (P.pt b) z = 0 := by
  have hp := (mem_triangle_iff hc.1).mp hz.1
  have hRev : 0 < orient (P.pt b) (P.pt a) (P.pt d) := by
    rw [orient_swap (P.pt b) (P.pt a)]
    exact neg_pos.mpr hd.1
  have hOther := hz.2
  rw [triangle_swap] at hOther
  have hm := ((mem_triangle_iff hRev).mp hOther).1
  rw [orient_swap (P.pt b) (P.pt a)] at hm
  linarith only [hp.1, hm]

noncomputable def diagonals (P : Input n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun ab => (P.pt ab.1).1 < (P.pt ab.2).1

noncomputable def gluings (P : Input n) : Finset (Σ _ : Fin n × Fin n, Fin n × Fin n) := by
  classical
  exact (diagonals P).sigma fun ab => partners P true ab.1 ab.2 ×ˢ partners P false ab.1 ab.2

theorem gluing_count (P : Input n) :
    (gluings P).card = ∑ ab ∈ diagonals P, (partners P true ab.1 ab.2).card * (partners P false ab.1 ab.2).card := by
  classical
  rw [gluings, Finset.card_sigma]
  simp only [Finset.card_product]

end ConvexLean.EmptyQuadIncidence
