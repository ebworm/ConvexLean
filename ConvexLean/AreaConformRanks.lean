import ConvexLean.AreaConformCharge
import ConvexLean.AreaConformLines

/-! Disjoint triangle interiors imply a linear budget for splitting collinear edges. -/
namespace ConvexLean.AreaPointLocation

structure RankedLineSides (line : SupportingLine) (slots m : ℕ) where
  sides : Fin m → AlignedSide line
  spans : Fin m → SideSpan slots
  endpoints : Fin (slots + 1) → ℝ
  ordered : StrictMono endpoints
  lo : ∀ i, min (sides i).start (sides i).finish = endpoints ⟨(spans i).lo, by
    have h := (spans i).ordered.trans (spans i).upper
    omega⟩
  hi : ∀ i, max (sides i).start (sides i).finish = endpoints ⟨(spans i).hi, by
    have h := (spans i).upper
    omega⟩

namespace RankedLineSides

variable {line : SupportingLine} {slots m : ℕ}

theorem elementary_intervals_disjoint (rows : RankedLineSides line slots m) (i j : Fin slots) (h : i ≠ j) :
    Disjoint (Set.Ioo (rows.endpoints i.castSucc) (rows.endpoints i.succ))
      (Set.Ioo (rows.endpoints j.castSucc) (rows.endpoints j.succ)) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hBorder := rows.ordered.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hlt)
    exact hi.2.not_ge (hBorder.trans hj.1.le)
  · have hBorder := rows.ordered.monotone (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt hlt)
    exact hj.2.not_ge (hBorder.trans hi.1.le)

theorem covering_count (rows : RankedLineSides line slots m)
    (apart : ∀ i j, i ≠ j → ¬ (rows.sides i).triangle.Overlaps (rows.sides j).triangle) (k : ℕ) (hk : k < slots) :
    (Finset.univ.filter fun i => (rows.spans i).lo ≤ k ∧ k < (rows.spans i).hi).card ≤ 2 := by
  classical
  let left : Fin (slots + 1) := ⟨k, by omega⟩
  let right : Fin (slots + 1) := ⟨k + 1, by omega⟩
  let x := (rows.endpoints left + rows.endpoints right) / 2
  have hNeighbors : rows.endpoints left < rows.endpoints right := rows.ordered (show k < k + 1 by omega)
  have hLeft : rows.endpoints left < x := by dsimp [x]; linarith
  have hRight : x < rows.endpoints right := by dsimp [x]; linarith
  refine (Finset.card_le_card ?_).trans (at_most_two_aligned_sides rows.sides apart x)
  intro i hi
  obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [rows.lo]
    exact (rows.ordered.monotone (show (rows.spans i).lo ≤ k from hlo)).trans_lt hLeft
  · rw [rows.hi]
    exact hRight.trans_le (rows.ordered.monotone (show k + 1 ≤ (rows.spans i).hi from hhi))

theorem split_steps (rows : RankedLineSides line slots m)
    (apart : ∀ i j, i ≠ j → ¬ (rows.sides i).triangle.Overlaps (rows.sides j).triangle) :
    (splitSpans rows.spans).steps ≤ 8 * m + 12 * slots + 4 := by
  have h := splitSpans_steps rows.spans 2 (rows.covering_count apart)
  simpa only [← Nat.mul_assoc] using h

end RankedLineSides
end ConvexLean.AreaPointLocation
