import ConvexLean.AreaFlatEar

/-! Clip an ear whose diagonal may pass through the old center. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open Projection (triangle)
open scoped Classical

noncomputable section

private def stripSides (start : Point) : Point → List Point → List (Point × Point)
  | u, [] => [(u, start)]
  | u, v :: tail => (u, v) :: stripSides start v tail

def cavitySides : List Point → List (Point × Point)
  | [] => []
  | u :: tail => stripSides u u tail

def cavityRegion (p : Point) (vertices : List Point) : Set Point :=
  (cavitySides vertices).foldr (fun e region => triangle p e.1 e.2 ∪ region) ∅

structure CavityEar where
  triangle : Triangle
  residual : List Point

def weakClip (p : Point) : List Point → Option CavityEar
  | a :: b :: c :: d :: rest =>
    if h : (0 < orient p a b ∧ 0 < orient p b c) ∧ 0 ≤ orient p a c ∧ 0 < orient a b c then
      some ⟨⟨a, b, c, h.2.2⟩, a :: c :: d :: rest⟩
    else none
  | _ => none

private theorem flat_triangle_subset_ear {p a b c : Point} (hp : p ∈ openSegment ℝ a c) :
    triangle p a c ⊆ triangle a b c := by
  have ha : a ∈ triangle a b c := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ triangle a b c := subset_convexHull ℝ _ (by simp)
  have hIn : p ∈ triangle a b c :=
    (convex_convexHull ℝ _).segment_subset ha hc (openSegment_subset_segment ℝ _ _ hp)
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact hIn
  · exact ha
  · exact hc

private theorem weak_ear_union {p a b c : Point} (hAB : 0 < orient p a b) (hBC : 0 < orient p b c)
    (hDiagonal : 0 ≤ orient p a c) (hCorner : 0 < orient a b c) :
    triangle p a b ∪ triangle p b c = triangle a b c ∪ triangle p a c := by
  rcases hDiagonal.eq_or_lt with h | h
  · have hp := center_on_flat_diagonal hAB hBC h.symm
    rw [replace_flat_radial_ear hAB hBC h.symm hCorner, Set.union_eq_left.mpr (flat_triangle_subset_ear hp)]
  · rw [replace_radial_ear hAB hBC h hCorner, ← Projection.triangle_rotate p a c]

theorem weakClip_verified {p : Point} {vertices : List Point} {result : CavityEar}
    (h : weakClip p vertices = some result) :
    result.residual.length + 1 = vertices.length ∧
      cavityRegion p vertices = result.triangle.closed ∪ cavityRegion p result.residual := by
  match vertices with
  | a :: b :: c :: d :: rest =>
    by_cases hTurn : (0 < orient p a b ∧ 0 < orient p b c) ∧ 0 ≤ orient p a c ∧ 0 < orient a b c
    · rw [weakClip, dite_eq_left hTurn, Option.some.injEq] at h
      subst result
      refine ⟨by simp, ?_⟩
      simp only [cavityRegion, cavitySides, stripSides, List.foldr_cons, Triangle.closed]
      rw [← Set.union_assoc, weak_ear_union hTurn.1.1 hTurn.1.2 hTurn.2.1 hTurn.2.2, Set.union_assoc]
    · simp [weakClip, hTurn] at h
  | [] | [_] | [_, _] | [_, _, _] => simp [weakClip] at h

private def shiftCavity : List Point → List Point
  | [] => []
  | u :: tail => tail ++ [u]

private theorem shiftCavity_length (vertices : List Point) : (shiftCavity vertices).length = vertices.length := by
  cases vertices <;> simp [shiftCavity]

private theorem stripSides_append (start u last : Point) (middle : List Point) :
    stripSides start u (middle ++ [last]) = stripSides last u middle ++ [(last, start)] := by
  induction middle generalizing u with
  | nil => rfl
  | cons v rest ih => simp only [List.cons_append, stripSides, ih]

private theorem shiftCavity_region (p : Point) (vertices : List Point) :
    cavityRegion p (shiftCavity vertices) = cavityRegion p vertices := by
  cases vertices with
  | nil => rfl
  | cons u tail =>
    cases tail with
    | nil => rfl
    | cons v rest =>
      simp only [shiftCavity, cavityRegion, List.cons_append, cavitySides, stripSides_append, stripSides,
        List.foldr_append, List.foldr_cons, List.foldr_nil, Set.union_empty]
      generalize stripSides u v rest = sides
      induction sides with
      | nil => simp
      | cons head tail ih =>
        simp only [List.foldr_cons] at ih ⊢
        rw [← Set.union_assoc, Set.union_comm (triangle p u v), Set.union_assoc, ← ih]

def scanWeakClip (p : Point) : ℕ → List Point → Counted (Option CavityEar)
  | 0, _ => ⟨none, 4⟩
  | fuel + 1, vertices =>
    match weakClip p vertices with
    | some clip => ⟨some clip, 44⟩
    | none =>
      let tail := scanWeakClip p fuel (shiftCavity vertices)
      ⟨tail.out, tail.steps + 2 * vertices.length + 44⟩

theorem scanWeakClip_verified (p : Point) (fuel : ℕ) (vertices : List Point) :
    let r := scanWeakClip p fuel vertices
    r.steps ≤ fuel * (2 * vertices.length + 44) + 4 ∧
      ∀ clip, r.out = some clip → clip.residual.length + 1 = vertices.length ∧
        cavityRegion p vertices = clip.triangle.closed ∪ cavityRegion p clip.residual := by
  induction fuel generalizing vertices with
  | zero => simp [scanWeakClip]
  | succ fuel ih =>
    cases h : weakClip p vertices with
    | some clip =>
      simp only [scanWeakClip, h, Option.some.injEq, Nat.succ_mul]
      exact ⟨by omega, fun result he => he ▸ weakClip_verified h⟩
    | none =>
      obtain ⟨hSteps, hSpec⟩ := ih (shiftCavity vertices)
      rw [shiftCavity_length] at hSteps
      simp only [scanWeakClip, h]
      refine ⟨?_, fun result he => ?_⟩
      · change (scanWeakClip p fuel (shiftCavity vertices)).steps + 2 * vertices.length + 44 ≤
          (fuel + 1) * (2 * vertices.length + 44) + 4
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simpa only [shiftCavity_length, shiftCavity_region] using hSpec result he

end
end ConvexLean.AreaPointLocation
