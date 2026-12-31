import ConvexLean.PolygonTriangulationSelect
import ConvexLean.PolygonTriangulationCutList

/-! Connect the physical diagonal selection to the two ordered boundary arcs. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open ParentJournal (BoundaryOrder advance)
open Projection (GeneralPosition)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

structure BoundaryCut (n : ℕ) where
  diagonal : Fin n × Fin n
  first : List (Fin n)
  second : List (Fin n)

def cutOrderedBoundary (P : Input n) (order : Fin n ≃ Fin n) (next previous : Vector (Fin n) n) (hn : 0 < n) :
    Counted (BoundaryCut n) :=
  let cut := selectPolygonDiagonal P next previous hn
  let i := order.symm cut.out.1
  let j := order.symm cut.out.2
  let lo := min i j
  let hi := max i j
  let vertices := (List.finRange n).map order
  let split := splitBoundaryList vertices lo.val hi.val
  ⟨⟨(order lo, order hi), split.out.1, split.out.2⟩, cut.steps + split.steps + 12 * n + 16⟩

theorem cutOrderedBoundary_steps (P : Input n) (order : Fin n ≃ Fin n) (next previous : Vector (Fin n) n) (hn : 0 < n) :
    (cutOrderedBoundary P order next previous hn).steps = 140 * n + 56 := by
  simp [cutOrderedBoundary, splitBoundaryList, selectPolygonDiagonal_steps]
  omega

theorem nonadjacent_indices [NeZero n] (B : S.CyclicBoundary) (order : Fin n ≃ Fin n) (hn : 1 < n)
    (hOrder : (BoundaryOrder.ofEnumeration order hn).next = B.next) {lo hi : Fin n} (hRank : lo < hi)
    (hF : (order lo, order hi) ∉ S.sides) (hB : (order hi, order lo) ∉ S.sides) :
    lo.val + 1 < hi.val ∧ hi.val + 1 < n + lo.val := by
  have hNext (j : Fin n) : B.next (order j) = order (advance j) :=
    (congrFun hOrder (order j)).symm.trans (BoundaryOrder.ofEnumeration_next order hn j)
  have hFor := B.outgoing (order lo)
  have hBack := B.outgoing (order hi)
  rw [hNext] at hFor hBack
  have hBounds := hi.isLt
  have hLt : lo.val < hi.val := hRank
  constructor
  · by_contra! h
    have hStep : advance lo = hi := by
      apply Fin.ext
      change (lo.val + 1) % n = hi.val
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    exact hF (hStep ▸ hFor)
  · by_contra! h
    have hStep : advance hi = lo := by
      apply Fin.ext
      change (hi.val + 1) % n = lo.val
      have he : hi.val + 1 = n := by omega
      rw [he, Nat.mod_self]
      omega
    exact hB (hStep ▸ hBack)

theorem cutOrderedBoundary_verified [NeZero n] (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood) (hGP : GeneralPosition P)
    (hCompact : IsCompact R) (hX : Function.Injective fun v => (P.pt v).1) (hn : 3 < n)
    (order : Fin n ≃ Fin n) (hOrder : (BoundaryOrder.ofEnumeration order (by omega : 1 < n)).next = B.next)
    (next previous : Vector (Fin n) n) (hNext : next.get = B.next) (hPrev : previous.get = B.next.symm) :
    let result := cutOrderedBoundary P order next previous (by omega)
    result.out.diagonal.1 ≠ result.out.diagonal.2 ∧ result.out.diagonal ∉ S.sides ∧ result.out.diagonal.swap ∉ S.sides ∧
    openSegment ℝ (P.pt result.out.diagonal.1) (P.pt result.out.diagonal.2) ⊆ interior R ∧
    result.out.first.Nodup ∧ result.out.second.Nodup ∧
    3 ≤ result.out.first.length ∧ result.out.first.length < n ∧
    3 ≤ result.out.second.length ∧ result.out.second.length < n ∧
    result.out.first.length + result.out.second.length = n + 2 ∧
    result.out.first.toFinset ∪ result.out.second.toFinset = Finset.univ ∧
    result.out.first.toFinset ∩ result.out.second.toFinset = {result.out.diagonal.1, result.out.diagonal.2} ∧
    result.steps ≤ 140 * n + 56 := by
  let picked := selectPolygonDiagonal P next previous (by omega)
  let i := order.symm picked.out.1
  let j := order.symm picked.out.2
  let lo := min i j
  let hi := max i j
  let vertices := (List.finRange n).map order
  let split := splitBoundaryList vertices lo.val hi.val
  obtain ⟨hNe, hF, hB, hInside, hSteps⟩ := selectPolygonDiagonal_verified B hLeft hGP hCompact hX hn order hOrder next previous hNext hPrev
  have hij : i ≠ j := fun he => hNe (order.symm.injective he)
  have hLoHi : lo < hi := by
    rcases lt_or_gt_of_ne hij with h | h
    · simpa [lo, hi, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [lo, hi, min_eq_right h.le, max_eq_left h.le] using h
  change picked.out ∉ S.sides at hF
  change (picked.out.2, picked.out.1) ∉ S.sides at hB
  have hOrdered : (order lo, order hi) ∉ S.sides ∧ (order hi, order lo) ∉ S.sides ∧
      openSegment ℝ (P.pt (order lo)) (P.pt (order hi)) ⊆ interior R := by
    rcases le_total i j with h | h
    · simpa [lo, hi, min_eq_left h, max_eq_right h, i, j, Prod.eta] using ⟨hF, hB, hInside⟩
    · have hInside' : openSegment ℝ (P.pt picked.out.2) (P.pt picked.out.1) ⊆ interior R := by
        rwa [openSegment_symm]
      simpa [lo, hi, min_eq_right h, max_eq_left h, i, j, Prod.eta] using ⟨hB, hF, hInside'⟩
  obtain ⟨hGap, hWrap⟩ := nonadjacent_indices B order (by omega) hOrder hLoHi hOrdered.1 hOrdered.2.1
  have hLen : vertices.length = n := by simp [vertices]
  have hVertices : vertices.Nodup := (List.nodup_finRange n).map order.injective
  obtain ⟨hA, hC, hLowA, hHighA, hLowC, hHighC, hSum, hCover, hShare, hSplit⟩ :=
    splitBoundaryList_verified vertices hVertices lo.val hi.val (by rw [hLen]; exact hi.isLt) hGap (by rwa [hLen])
  have hFinset : vertices.toFinset = Finset.univ := by
    ext u
    exact ⟨fun _ => Finset.mem_univ _, fun _ => List.mem_toFinset.mpr (List.mem_map.mpr ⟨order.symm u, List.mem_finRange _, order.apply_symm_apply u⟩)⟩
  have hGet (k : Fin n) (hk : k.val < vertices.length) : vertices[k.val]'hk = order k := by
    simp only [vertices, List.getElem_map, List.getElem_finRange]
    rfl
  rw [hFinset] at hCover
  rw [hLen] at hHighA hHighC hSum hSplit
  rw [hGet lo, hGet hi] at hShare
  refine ⟨fun he => hLoHi.ne (order.injective he), hOrdered.1, hOrdered.2.1, hOrdered.2.2,
    hA, hC, hLowA, hHighA, hLowC, hHighC, hSum, hCover, hShare, ?_⟩
  change picked.steps + split.steps + 12 * n + 16 ≤ _
  change picked.steps ≤ _ at hSteps
  change split.steps = _ at hSplit
  omega

end
end ConvexLean.PolygonVisibility
