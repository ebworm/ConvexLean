import ConvexLean.AreaConformRanks
import ConvexLean.AreaConformTriangle

/-! Read the breakpoints strictly inside each side in its directed order. -/
namespace ConvexLean.AreaPointLocation.RankedLineSides

open Cost (Counted)

noncomputable section

variable {line : SupportingLine} {slots m : ℕ}

private def interiorRank (span : SideSpan slots) (forward : Bool) (k : Fin (span.hi - span.lo - 1)) : Fin (slots + 1) :=
  if forward then ⟨span.lo + k.val + 1, by have h := k.isLt; have hU := span.upper; omega⟩
  else ⟨span.hi - (k.val + 1), by have hU := span.upper; omega⟩

private theorem interiorRank_bounds (span : SideSpan slots) (forward : Bool) (k : Fin (span.hi - span.lo - 1)) :
    span.lo < (interiorRank span forward k).val ∧ (interiorRank span forward k).val < span.hi := by
  have hk := k.isLt
  cases forward <;> simp only [interiorRank, Bool.false_eq_true, ite_false, ite_true] <;> omega

private def cutParameter (side : AlignedSide line) (x : ℝ) : ℝ :=
  (x - side.start) / (side.finish - side.start)

theorem sidePoint_cutParameter (side : AlignedSide line) (x : ℝ) :
    sidePoint side.triangle.a side.triangle.b (cutParameter side x) = line.pointAt x := by
  rw [sidePoint, side.hStart, side.hFinish, line.sub_points, smul_smul]
  unfold cutParameter
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr side.ne.symm), ← line.sub_points side.start x]
  abel

private def interiorParameters (rows : RankedLineSides line slots m) (i : Fin m) : List ℝ :=
  let side := rows.sides i
  let span := rows.spans i
  List.ofFn (fun k : Fin (span.hi - span.lo - 1) =>
    cutParameter side (rows.endpoints (interiorRank span (decide (side.start < side.finish)) k)))

private theorem interiorParameters_between (rows : RankedLineSides line slots m) (i : Fin m) :
    ∀ t ∈ interiorParameters rows i, (0 : ℝ) < t ∧ t < 1 := by
  intro t ht
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
  let side := rows.sides i
  let span := rows.spans i
  let rank := interiorRank span (decide (side.start < side.finish)) k
  let x := rows.endpoints rank
  obtain ⟨hLo, hHi⟩ := interiorRank_bounds span (decide (side.start < side.finish)) k
  have hLeft : min side.start side.finish < x := by
    rw [rows.lo i]
    exact rows.ordered hLo
  have hRight : x < max side.start side.finish := by
    rw [rows.hi i]
    exact rows.ordered hHi
  change 0 < cutParameter side x ∧ cutParameter side x < 1
  unfold cutParameter
  rcases lt_or_gt_of_ne side.ne with h | h
  · rw [min_eq_left h.le] at hLeft
    rw [max_eq_right h.le] at hRight
    have hDiff := sub_pos.mpr h
    exact ⟨div_pos (sub_pos.mpr hLeft) hDiff, (div_lt_iff₀ hDiff).mpr (by linarith)⟩
  · rw [min_eq_right h.le] at hLeft
    rw [max_eq_left h.le] at hRight
    have hDiff := sub_neg.mpr h
    exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hRight) hDiff, (div_lt_iff_of_neg hDiff).mpr (by linarith)⟩

private theorem interiorParameters_ordered (rows : RankedLineSides line slots m) (i : Fin m) :
    (interiorParameters rows i).Pairwise (· < ·) := by
  let side := rows.sides i
  let span := rows.spans i
  apply List.pairwise_iff_getElem.mpr
  intro j k hj hk hjk
  simp only [interiorParameters, List.getElem_ofFn]
  change cutParameter side (rows.endpoints (interiorRank span (decide (side.start < side.finish)) ⟨j, by simpa [interiorParameters, span] using hj⟩)) <
    cutParameter side (rows.endpoints (interiorRank span (decide (side.start < side.finish)) ⟨k, by simpa [interiorParameters, span] using hk⟩))
  rcases lt_or_gt_of_ne side.ne with h | h
  · simp only [decide_eq_true h, cutParameter]
    apply (div_lt_div_iff_of_pos_right (sub_pos.mpr h)).mpr
    apply sub_lt_sub_right
    apply rows.ordered
    change span.lo + j + 1 < span.lo + k + 1
    omega
  · have h' : ¬ side.start < side.finish := h.not_gt
    simp only [decide_eq_false h', cutParameter]
    rw [div_lt_iff_of_neg (sub_neg.mpr h), div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne)]
    apply sub_lt_sub_right
    apply rows.ordered
    change span.hi - (k + 1) < span.hi - (j + 1)
    simp only [interiorParameters, List.length_ofFn] at hj hk
    have hK : k < span.hi - span.lo - 1 := hk
    omega

def prepareSideCuts (rows : RankedLineSides line slots m) (i : Fin m) : Counted SideCuts :=
  let marks := interiorParameters rows i
  ⟨⟨marks, interiorParameters_ordered rows i, interiorParameters_between rows i⟩, 16 * marks.length + 8⟩

theorem prepareSideCuts_verified (rows : RankedLineSides line slots m) (i : Fin m) :
    let r := prepareSideCuts rows i
    r.out.marks.length = (rows.spans i).hi - (rows.spans i).lo - 1 ∧
      r.steps = 16 * ((rows.spans i).hi - (rows.spans i).lo - 1) + 8 ∧
      ∀ t ∈ r.out.marks, ∃ j : Fin (slots + 1), (rows.spans i).lo < j.val ∧ j.val < (rows.spans i).hi ∧
        sidePoint (rows.sides i).triangle.a (rows.sides i).triangle.b t = line.pointAt (rows.endpoints j) := by
  refine ⟨by simp [prepareSideCuts, interiorParameters], by simp [prepareSideCuts, interiorParameters], ?_⟩
  intro t ht
  change t ∈ interiorParameters rows i at ht
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
  let j := interiorRank (rows.spans i) (decide ((rows.sides i).start < (rows.sides i).finish)) k
  obtain ⟨hLo, hHi⟩ := interiorRank_bounds (rows.spans i) _ k
  exact ⟨j, hLo, hHi, sidePoint_cutParameter (rows.sides i) (rows.endpoints j)⟩

end
end ConvexLean.AreaPointLocation.RankedLineSides
