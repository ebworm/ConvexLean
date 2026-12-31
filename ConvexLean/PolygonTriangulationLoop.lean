import ConvexLean.PolygonTriangulationCut

/-! A recursive polygon loop retains original vertex labels, with a compact
index for comparing coordinates in its current boundary order. -/
namespace ConvexLean.PolygonVisibility

open ParentJournal (BoundaryOrder advance)
open Cost (Counted)
open Projection (GeneralPosition)

noncomputable section

variable {n : ℕ}

structure PolygonLoop (n : ℕ) where
  vertices : List (Fin n)
  distinct : vertices.Nodup

abbrev PolygonLoop.size (L : PolygonLoop n) := L.vertices.length

def PolygonLoop.index (L : PolygonLoop n) : Vector (Fin n) L.size := ⟨L.vertices.toArray, by simp⟩

theorem PolygonLoop.index_get (L : PolygonLoop n) (i : Fin L.size) : L.index.get i = L.vertices[i.val] := by
  simp [PolygonLoop.index, Vector.get]

theorem PolygonLoop.index_injective (L : PolygonLoop n) : Function.Injective L.index.get := by
  intro i j h
  rw [L.index_get, L.index_get] at h
  exact Fin.ext (L.distinct.eq_of_getElem_eq i.isLt j.isLt h)

def PolygonLoop.localInput (L : PolygonLoop n) (P : Input n) : Input L.size :=
  let index := L.index
  ⟨fun i => P.pt (index.get i), P.distinct.comp L.index_injective⟩

theorem PolygonLoop.localInput_general (L : PolygonLoop n) (P : Input n) (hGP : GeneralPosition P) :
    GeneralPosition (L.localInput P) := by
  intro a b c hab hac hbc
  exact hGP _ _ _ (fun h => hab (L.index_injective h)) (fun h => hac (L.index_injective h)) (fun h => hbc (L.index_injective h))

def PolygonLoop.successors (L : PolygonLoop n) : Vector (Fin L.size) L.size := Vector.ofFn advance

def PolygonLoop.predecessors (L : PolygonLoop n) (h : L.size ≠ 0) : Vector (Fin L.size) L.size :=
  letI : NeZero L.size := ⟨h⟩
  Vector.ofFn (BoundaryOrder.previousInEnumeration (Equiv.refl _))

structure PolygonLoop.Cut (L : PolygonLoop n) where
  lower : Fin L.size
  upper : Fin L.size
  left : PolygonLoop n
  right : PolygonLoop n
  parts : (left.vertices, right.vertices) = (splitBoundaryList L.vertices lower.val upper.val).out
  leftMin : 3 ≤ left.size
  rightMin : 3 ≤ right.size
  leftSmaller : left.size < L.size
  rightSmaller : right.size < L.size
  total : left.size + right.size = L.size + 2

def PolygonLoop.split (L : PolygonLoop n) (P : Input n) (hn : 3 < L.size) : Counted (Option L.Cut) := by
  let picked := selectPolygonDiagonal (L.localInput P) L.successors (L.predecessors (by omega)) (by omega)
  let lo := min picked.out.1 picked.out.2
  let hi := max picked.out.1 picked.out.2
  if hSpan : lo.val + 1 < hi.val ∧ hi.val + 1 < L.size + lo.val then
    let arcs := splitBoundaryList L.vertices lo.val hi.val
    have h := splitBoundaryList_verified L.vertices L.distinct lo.val hi.val hi.isLt hSpan.1 hSpan.2
    exact ⟨some ⟨lo, hi, ⟨arcs.out.1, h.1⟩, ⟨arcs.out.2, h.2.1⟩, Prod.eta _,
      h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
      picked.steps + arcs.steps + 40 * L.size + 16⟩
  else
    exact ⟨none, picked.steps + 40 * L.size + 16⟩

theorem PolygonLoop.split_steps (L : PolygonLoop n) (P : Input n) (hn : 3 < L.size) :
    (L.split P hn).steps ≤ 168 * L.size + 56 := by
  let picked := selectPolygonDiagonal (L.localInput P) L.successors (L.predecessors (by omega)) (by omega)
  have hPick : picked.steps = 96 * L.size + 28 := selectPolygonDiagonal_steps _ _ _ _
  unfold PolygonLoop.split
  dsimp only
  split
  · change picked.steps + (32 * L.size + 12) + 40 * L.size + 16 ≤ _
    omega
  · change picked.steps + 40 * L.size + 16 ≤ _
    omega

theorem PolygonLoop.split_verified (L : PolygonLoop n) (P : Input n) (hn : 3 < L.size) {R : Set Point}
    {S : PolygonSides (L.localInput P) R} (B : S.CyclicBoundary) (hOrder : (B.next : Fin L.size → Fin L.size) = advance)
    (hLeft : S.LeftNeighborhood) (hGP : GeneralPosition P) (hCompact : IsCompact R)
    (hX : Function.Injective fun v => (P.pt v).1) :
    ∃ cut, (L.split P hn).out = some cut ∧ cut.lower < cut.upper ∧
      (cut.lower, cut.upper) ∉ S.sides ∧ (cut.upper, cut.lower) ∉ S.sides ∧
      openSegment ℝ (P.pt (L.index.get cut.lower)) (P.pt (L.index.get cut.upper)) ⊆ interior R := by
  let _ : NeZero L.size := ⟨by omega⟩
  let order : Fin L.size ≃ Fin L.size := Equiv.refl _
  let previous := L.predecessors (by omega)
  have hSame : (BoundaryOrder.ofEnumeration order (by omega : 1 < L.size)).next = B.next := hOrder.symm
  have hSuccessors : L.successors.get = B.next := by
    funext i
    change (Vector.ofFn advance)[i.val] = B.next i
    rw [Vector.getElem_ofFn, hOrder]
  have hPredecessors : previous.get = B.next.symm := by
    funext i
    apply B.next.injective
    rw [B.next.apply_symm_apply]
    change B.next ((Vector.ofFn (BoundaryOrder.previousInEnumeration order))[i.val]) = i
    rw [Vector.getElem_ofFn, ← hSame]
    exact BoundaryOrder.ofEnumeration_previous order (by omega) i
  let picked := selectPolygonDiagonal (L.localInput P) L.successors previous (by omega)
  let lo := min picked.out.1 picked.out.2
  let hi := max picked.out.1 picked.out.2
  obtain ⟨hNe, hF, hB, hInside, _⟩ := selectPolygonDiagonal_verified B hLeft (L.localInput_general P hGP) hCompact
    (hX.comp L.index_injective) hn order hSame L.successors previous hSuccessors hPredecessors
  change picked.out.1 ≠ picked.out.2 at hNe
  change picked.out ∉ S.sides at hF
  change (picked.out.2, picked.out.1) ∉ S.sides at hB
  change openSegment ℝ (P.pt (L.index.get picked.out.1)) (P.pt (L.index.get picked.out.2)) ⊆ interior R at hInside
  have hSorted : lo < hi := by
    rcases lt_or_gt_of_ne hNe with h | h
    · simpa [lo, hi, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [lo, hi, min_eq_right h.le, max_eq_left h.le] using h
  have hSortedEdges : (lo, hi) ∉ S.sides ∧ (hi, lo) ∉ S.sides ∧
      openSegment ℝ (P.pt (L.index.get lo)) (P.pt (L.index.get hi)) ⊆ interior R := by
    rcases le_total picked.out.1 picked.out.2 with h | h
    · simpa [lo, hi, min_eq_left h, max_eq_right h, Prod.eta] using ⟨hF, hB, hInside⟩
    · have hInside' : openSegment ℝ (P.pt (L.index.get picked.out.2)) (P.pt (L.index.get picked.out.1)) ⊆ interior R := by
        rwa [openSegment_symm]
      simpa [lo, hi, min_eq_right h, max_eq_left h, Prod.eta] using ⟨hB, hF, hInside'⟩
  have hSpan := nonadjacent_indices B order (by omega) hSame hSorted hSortedEdges.1 hSortedEdges.2.1
  unfold PolygonLoop.split
  dsimp only
  rw [dite_eq_left hSpan]
  exact ⟨_, rfl, hSorted, hSortedEdges⟩

end
end ConvexLean.PolygonVisibility
