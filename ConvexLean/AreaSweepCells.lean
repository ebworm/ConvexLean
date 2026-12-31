import ConvexLean.AreaSweepOverlay

/-! Build positive vertical bands from the same optimizer-cell slabs as the finest mesh. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

noncomputable section

def prepareSweepCells (cell : CellBands) : Counted (List SweepBand) :=
  if cell.possible && decide (cell.minX < cell.maxX) then
    let lower := prepareAffineLines cell.lower
    let upper := prepareAffineLines (cell.upper.map AffineLine.neg)
    let marks := lower.out.directory.rootMarks.toList ++ upper.out.directory.rootMarks.toList
    let cells := prepareSlabMarks marks (-cell.maxX) (-cell.minX)
    let fragments := overlaySweepFragments lower.out upper.out cells.out
    ⟨fragments.out.filterMap id, lower.steps + upper.steps + cells.steps + fragments.steps +
      8 * marks.length + 8 * cell.upper.length + 8 * fragments.out.length + 32⟩
  else ⟨[], 8⟩

private theorem sweepSlab_strip {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) (band : SweepBand)
    (hSome : (overlaySweepSlab lower upper mark).out = some band) {q : Point} (hq : q ∈ band.openRegion) :
    -q.1 ∈ Set.Ioo mark.1 mark.2 := by
  have hSub : band.closedRegion ⊆ Set.Icc (-mark.2) (-mark.1) ×ˢ (Set.univ : Set ℝ) := by
    cases hL : (envelopeSlabWinner lower.directory mark.1 mark.2).out with
    | none => simp [overlaySweepSlab, hL] at hSome
    | some i =>
      cases hU : (envelopeSlabWinner upper.directory mark.1 mark.2).out with
      | none => simp [overlaySweepSlab, hL, hU] at hSome
      | some j =>
        simp only [overlaySweepSlab, hL, hU] at hSome
        rw [prepareSweepBand_region hSome]
        exact fun p hp => ⟨⟨hp.1, hp.2.1⟩, Set.mem_univ p.2⟩
  have hQ := interior_mono hSub ((band.mem_interior).mpr hq)
  rw [interior_prod_eq, interior_Icc] at hQ
  obtain ⟨hL, hR⟩ := hQ.1
  exact ⟨by linarith only [hR], by linarith only [hL]⟩

private theorem someBandUnion (xs : List (Option SweepBand)) :
    (⋃ b ∈ xs.filterMap id, b.closedRegion) = ⋃ o ∈ xs, optionalBandRegion o := by
  ext q
  constructor
  · intro h
    obtain ⟨b, hb, hq⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hb
    change o = some b at he
    exact Set.mem_iUnion₂.mpr ⟨o, ho, he.symm ▸ hq⟩
  · intro h
    obtain ⟨o, ho, hq⟩ := Set.mem_iUnion₂.mp h
    cases o with
    | none => exact (Set.notMem_empty q hq).elim
    | some b => exact Set.mem_iUnion₂.mpr ⟨b, List.mem_filterMap.mpr ⟨some b, ho, rfl⟩, hq⟩

theorem prepareSweepCells_geometry (cell : CellBands) (hBelow : cell.lower ≠ []) (hAbove : cell.upper ≠ []) :
    let r := prepareSweepCells cell
    (∀ b ∈ r.out, b.closedRegion ⊆ {q | cell.Holds q}) ∧
    interior (⋃ b ∈ r.out, b.closedRegion) = interior {q | cell.Holds q} ∧
    r.out.Pairwise fun a b => Disjoint a.openRegion b.openRegion := by
  by_cases hOn : (cell.possible && decide (cell.minX < cell.maxX)) = true
  · have hWidth : cell.minX < cell.maxX := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hOn; exact hOn.2
    let lower := (prepareAffineLines cell.lower).out
    let upper := (prepareAffineLines (cell.upper.map AffineLine.neg)).out
    let marks := lower.directory.rootMarks.toList ++ upper.directory.rootMarks.toList
    let slabs := (prepareSlabMarks marks (-cell.maxX) (-cell.minX)).out
    let raw := (overlaySweepFragments lower upper slabs).out
    have hOut : (prepareSweepCells cell).out = raw.filterMap id := by simp [prepareSweepCells, hOn, raw, slabs, marks, lower, upper]
    have hOrig : (prepareSlabOverlay cell).out = (overlayFragments lower upper slabs).out := by
      simp [prepareSlabOverlay, hOn, slabs, marks, lower, upper]
    have hOrigRegion := prepareSlabOverlay_correct cell hBelow hAbove hWidth
    rw [hOrig] at hOrigRegion
    refine ⟨?_, ?_, ?_⟩
    · intro b hb q hq
      rw [hOut] at hb
      obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hb
      change o = some b at he
      subst o
      change some b ∈ (overlaySweepFragments lower upper slabs).out at ho
      rw [overlaySweepFragments_out] at ho
      obtain ⟨mark, hMark, hSome⟩ := List.mem_map.mp ho
      change (overlaySweepSlab lower upper mark).out = some b at hSome
      have hSub := (overlaySweepSlab_region lower upper mark).1
      rw [hSome] at hSub
      rw [← hOrigRegion]
      exact Set.mem_iUnion₂.mpr ⟨_, by rw [overlayFragments_out]; exact List.mem_map_of_mem hMark, hSub hq⟩
    · rw [hOut, someBandUnion, overlaySweepFragments_interior, hOrigRegion]
    · rw [hOut]
      change ((overlaySweepFragments lower upper slabs).out.filterMap id).Pairwise _
      rw [overlaySweepFragments_out, List.filterMap_map]
      apply List.Pairwise.filterMap _ _ (prepareSlabMarks_separated marks _ _)
      intro a b hab A hA B hB
      refine Set.disjoint_left.mpr (fun q hQA hQB => ?_)
      have hFirst := sweepSlab_strip lower upper a A hA hQA
      have hSecond := sweepSlab_strip lower upper b B hB hQB
      exact hFirst.2.not_ge (hab.trans hSecond.1.le)
  · have hOff : (prepareSweepCells cell).out = [] := by simp [prepareSweepCells, hOn]
    have hInterior : interior {q | cell.Holds q} = ∅ := by
      by_cases hP : cell.possible = true
      · have hWidth : ¬ cell.minX < cell.maxX := by simpa [hP] using hOn
        exact cell.emptyInterior_of_nonpositive_width hWidth
      · cases hB : cell.possible <;> simp [hB, CellBands.Holds] at hP ⊢
    simp [hOff, hInterior]

theorem prepareSweepCells_budget (cell : CellBands) :
    let n := cell.lower.length + cell.upper.length
    let r := prepareSweepCells cell
    r.out.length ≤ 2 * n + 6 ∧ r.steps ≤ 1500 * ((n + 5) * (n.log2 + 5)) + 160 * n + 552 := by
  have hOrigN := prepareSlabOverlay_size cell
  have hOrigS := prepareSlabOverlay_steps cell
  by_cases hOn : (cell.possible && decide (cell.minX < cell.maxX)) = true
  · let lower := prepareAffineLines cell.lower
    let upper := prepareAffineLines (cell.upper.map AffineLine.neg)
    let marks := lower.out.directory.rootMarks.toList ++ upper.out.directory.rootMarks.toList
    let slabs := prepareSlabMarks marks (-cell.maxX) (-cell.minX)
    let base := overlayFragments lower.out upper.out slabs.out
    let sweep := overlaySweepFragments lower.out upper.out slabs.out
    have hSize : slabs.out.length ≤ 2 * (cell.lower.length + cell.upper.length) + 6 := by
      rw [prepareSlabOverlay, ite_eq_left hOn] at hOrigN
      change base.out.length ≤ _ at hOrigN
      simpa only [base, overlayFragments_out, List.length_map] using hOrigN
    have hSweepN : sweep.out.length = slabs.out.length := by simp only [sweep, overlaySweepFragments_out, List.length_map]
    have hSweepS : sweep.steps ≤ base.steps + 72 * slabs.out.length := overlaySweepFragments_steps lower.out upper.out slabs.out
    rw [prepareSlabOverlay, ite_eq_left hOn] at hOrigS
    change lower.steps + upper.steps + slabs.steps + base.steps + 8 * marks.length + 8 * cell.upper.length + 24 ≤ _ at hOrigS
    rw [prepareSweepCells, ite_eq_left hOn]
    refine ⟨(List.length_filterMap_le (l := sweep.out) (f := id)).trans (hSweepN.le.trans hSize), ?_⟩
    change lower.steps + upper.steps + slabs.steps + sweep.steps + 8 * marks.length + 8 * cell.upper.length +
      8 * sweep.out.length + 32 ≤ _
    rw [hSweepN]
    omega
  · simp only [prepareSweepCells, ite_eq_right hOn, List.length_nil]
    omega

end
end ConvexLean.AreaEnvelope
