import ConvexLean.AreaConformFan

/-! Refine a triangle at marked points on its three sides while preserving its region. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open Projection (triangle)

noncomputable section

structure SideCuts where
  marks : List ℝ
  ordered : marks.Pairwise (· < ·)
  between : ∀ t ∈ marks, (0 : ℝ) < t ∧ t < 1

private def Triangle.center (T : Triangle) : Point :=
  ((T.a.1 + T.b.1 + T.c.1) / 3, (T.a.2 + T.b.2 + T.c.2) / 3)

private theorem center_turns (T : Triangle) :
    0 < orient T.center T.a T.b ∧ 0 < orient T.center T.b T.c ∧ 0 < orient T.center T.c T.a := by
  have hAB : orient T.center T.a T.b = orient T.a T.b T.c / 3 := by unfold Triangle.center orient; dsimp; ring
  have hBC : orient T.center T.b T.c = orient T.a T.b T.c / 3 := by unfold Triangle.center orient; dsimp; ring
  have hCA : orient T.center T.c T.a = orient T.a T.b T.c / 3 := by unfold Triangle.center orient; dsimp; ring
  rw [hAB, hBC, hCA]
  exact ⟨div_pos T.positive (by norm_num), div_pos T.positive (by norm_num), div_pos T.positive (by norm_num)⟩

private theorem sidePoint_zero (a b : Point) : sidePoint a b 0 = a := by simp [sidePoint]

private theorem sidePoint_one (a b : Point) : sidePoint a b 1 = b := by
  unfold sidePoint
  rw [one_smul]
  abel

private def refineSide (p a b : Point) (h : 0 < orient p a b) (cuts : SideCuts) : Counted (List Triangle) :=
  subdivideSide p a b h 1 cuts.marks 0 (by norm_num) cuts.ordered cuts.between

private theorem refineSide_verified (p a b : Point) (h : 0 < orient p a b) (cuts : SideCuts) :
    let r := refineSide p a b h cuts
    r.out.length = cuts.marks.length + 1 ∧ r.steps = 24 * cuts.marks.length + 20 ∧
    triangleRegion r.out = triangle p a b ∧ SeparatedTriangles r.out := by
  simpa only [refineSide, sidePoint_zero, sidePoint_one] using
    subdivideSide_verified p a b h 1 cuts.marks 0 (by norm_num) cuts.ordered cuts.between

private theorem triangleRegion_append (ts us : List Triangle) :
    triangleRegion (ts ++ us) = triangleRegion ts ∪ triangleRegion us := by
  simp only [triangleRegion, List.foldr_append]
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.foldr_cons, ih, Set.union_assoc]

private theorem refined_apart {left right : List Triangle} {A B : Set Point}
    (hLeft : triangleRegion left = A) (hRight : triangleRegion right = B)
    (hApart : Disjoint (interior A) (interior B)) (u : Triangle) (hu : u ∈ left) (v : Triangle) (hv : v ∈ right) :
    Disjoint (interior u.closed) (interior v.closed) := by
  apply Set.disjoint_left.mpr
  intro q hU hV
  have hSubU : u.closed ⊆ A := by rw [← hLeft]; exact fun _ hq => mem_triangleRegion.mpr ⟨u, hu, hq⟩
  have hSubV : v.closed ⊆ B := by rw [← hRight]; exact fun _ hq => mem_triangleRegion.mpr ⟨v, hv, hq⟩
  exact Set.disjoint_left.mp hApart (interior_mono hSubU hU) (interior_mono hSubV hV)

def refineTriangle (T : Triangle) (ab bc ca : SideCuts) : Counted (List Triangle) :=
  let turns := center_turns T
  let first := refineSide T.center T.a T.b turns.1 ab
  let second := refineSide T.center T.b T.c turns.2.1 bc
  let third := refineSide T.center T.c T.a turns.2.2 ca
  let faces := (first.out ++ second.out) ++ third.out
  ⟨faces, first.steps + second.steps + third.steps + 8 * faces.length + 32⟩

theorem refineTriangle_verified (T : Triangle) (ab bc ca : SideCuts) :
    let r := refineTriangle T ab bc ca
    let k := ab.marks.length + bc.marks.length + ca.marks.length
    r.out.length = k + 3 ∧ r.steps = 32 * k + 116 ∧
      triangleRegion r.out = T.closed ∧ SeparatedTriangles r.out := by
  let p := T.center
  let turns := center_turns T
  let first := refineSide p T.a T.b turns.1 ab
  let second := refineSide p T.b T.c turns.2.1 bc
  let third := refineSide p T.c T.a turns.2.2 ca
  obtain ⟨hAL, hAS, hAR, hAP⟩ := refineSide_verified p T.a T.b turns.1 ab
  obtain ⟨hBL, hBS, hBR, hBP⟩ := refineSide_verified p T.b T.c turns.2.1 bc
  obtain ⟨hCL, hCS, hCR, hCP⟩ := refineSide_verified p T.c T.a turns.2.2 ca
  change first.out.length = _ at hAL
  change second.out.length = _ at hBL
  change third.out.length = _ at hCL
  change first.steps = _ at hAS
  change second.steps = _ at hBS
  change third.steps = _ at hCS
  change triangleRegion first.out = _ at hAR
  change triangleRegion second.out = _ at hBR
  change triangleRegion third.out = _ at hCR
  have hLength : ((first.out ++ second.out) ++ third.out).length =
      ab.marks.length + bc.marks.length + ca.marks.length + 3 := by simp only [List.length_append, hAL, hBL, hCL]; omega
  refine ⟨hLength, ?_, ?_, ?_⟩
  · change first.steps + second.steps + third.steps + 8 * ((first.out ++ second.out) ++ third.out).length + 32 = _
    rw [hAS, hBS, hCS, hLength]
    omega
  · change triangleRegion ((first.out ++ second.out) ++ third.out) = triangle T.a T.b T.c
    rw [triangleRegion_append, triangleRegion_append, hAR, hBR, hCR]
    exact triangle_radial_coverage turns.1 turns.2.1 turns.2.2
  · change SeparatedTriangles ((first.out ++ second.out) ++ third.out)
    unfold SeparatedTriangles at hAP hBP hCP ⊢
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hAP, hBP, refined_apart hAR hBR (radial_triangle_separated turns.1 turns.2.1)⟩, hCP, ?_⟩
    intro u hu v hv
    rcases List.mem_append.mp hu with hu | hu
    · exact refined_apart hAR hCR (radial_triangle_separated turns.2.2 turns.1).symm u hu v hv
    · exact refined_apart hBR hCR (radial_triangle_separated turns.2.1 turns.2.2) u hu v hv

end
end ConvexLean.AreaPointLocation
