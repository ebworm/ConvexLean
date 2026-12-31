import ConvexLean.AreaUpperTapePair

/-! A seam event chooses the segment on its right, even though a
geometric query exactly at the event can use the preceding segment. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def upperSegmentPairAfter {n : Nat} (y : ℝ) : List (BridgeSegment n) → (Fin n × Fin n) → Fin n × Fin n
  | [], pair => pair
  | head :: tail, pair =>
    if head.bottom ≤ y then upperSegmentPairAfter y tail (head.left, head.right) else pair

theorem seamSwitchMarkers_strict {n : Nat} (segments : List (BridgeSegment n)) (lower : ℝ)
    (hChain : BridgeChain segments lower) (left right : Fin n) :
    (seamSwitchMarkers left right segments).out.Pairwise (fun a b => a.ordinate < b.ordinate) := by
  induction segments generalizing lower left right with
  | nil => simp [seamSwitchMarkers]
  | cons head tail ih =>
    have hNext := hChain.2
    have hTail : (seamSwitchMarkers head.left head.right tail).out.Pairwise (fun a b => a.ordinate < b.ordinate) ∧
        ∀ m ∈ (seamSwitchMarkers head.left head.right tail).out, head.bottom < m.ordinate := by
      cases ht : head.top with
      | none => rw [ht] at hNext; subst tail; simp [seamSwitchMarkers]
      | some cap =>
        rw [ht] at hNext
        have hBounds := (seamSwitchMarkers_verified tail cap hNext.2 head.left head.right).2.1
        exact ⟨ih cap hNext.2 head.left head.right, fun m hm => hChain.1.trans_lt (hNext.1.trans_le (hBounds m hm))⟩
    by_cases hPair : left = head.left ∧ right = head.right
    · simpa only [seamSwitchMarkers, ite_eq_left hPair] using hTail.1
    · exact (by simp only [seamSwitchMarkers, ite_eq_right hPair, List.pairwise_cons]; exact ⟨hTail.2, hTail.1⟩)

theorem logicalOutgoingPair_seam_cut {n : Nat} (segments : List (BridgeSegment n)) (lower : ℝ)
    (hChain : BridgeChain segments lower) (left right : Fin n) (y : ℝ) :
    logicalOutgoingPair (upperTapeBefore (seamSwitchMarkers left right segments).out y) (left, right) =
      upperSegmentPairAfter y segments (left, right) := by
  induction segments generalizing lower left right with
  | nil => simp [upperSegmentPairAfter, logicalOutgoingPair, upperTapeBefore, seamSwitchMarkers]
  | cons head tail ih =>
    let full := (seamSwitchMarkers left right (head :: tail)).out
    have hSorted := (seamSwitchMarkers_verified (head :: tail) lower hChain left right).1
    by_cases hy : head.bottom ≤ y
    · have hRecur : logicalOutgoingPair (upperTapeBefore (seamSwitchMarkers head.left head.right tail).out y)
          (head.left, head.right) = upperSegmentPairAfter y tail (head.left, head.right) := by
        have hNext := hChain.2
        cases ht : head.top with
        | none => rw [ht] at hNext; subst tail; simp [upperSegmentPairAfter, logicalOutgoingPair, upperTapeBefore, seamSwitchMarkers]
        | some cap => rw [ht] at hNext; exact ih cap hNext.2 head.left head.right
      by_cases hPair : left = head.left ∧ right = head.right
      · simpa [seamSwitchMarkers, hPair.1, hPair.2, upperSegmentPairAfter, hy] using hRecur
      · have hCut : upperTapeBefore full y =
            ⟨head.bottom, .seamChange left right head.left head.right⟩ ::
              upperTapeBefore (seamSwitchMarkers head.left head.right tail).out y := by
          simp [full, seamSwitchMarkers, hPair, upperTapeBefore, hy]
        change logicalOutgoingPair (upperTapeBefore full y) (left, right) = _
        rw [hCut]
        simpa only [upperSegmentPairAfter, ite_eq_left hy, logicalOutgoingPair, UpperMergeJob.outgoingPair] using hRecur
    · have hFilter : full.filter (fun m => decide (m.ordinate ≤ y)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro m hm
        have h := (seamSwitchMarkers_verified (head :: tail) lower hChain left right).2.1 m hm
        have hLower : head.bottom ≤ m.ordinate := hChain.1.trans_le h
        simp [show ¬m.ordinate ≤ y from fun hx => hy (hLower.trans hx)]
      change logicalOutgoingPair (upperTapeBefore full y) (left, right) = _
      rw [upperTapeBefore_eq_filter full y hSorted, hFilter]
      simp [upperSegmentPairAfter, hy, logicalOutgoingPair]

theorem upperSegmentPairAfter_near {n : Nat} (segments : List (BridgeSegment n)) (lower : ℝ)
    (hChain : BridgeChain segments lower) (last : BridgeSegment n) (hLast : segments.getLast? = some last)
    (hEnd : last.top = none) (y : ℝ) (hy : lower ≤ y) (initial : Fin n × Fin n) :
    ∃ radius > 0, ∀ t ∈ Set.Ioo y (y + radius),
      (witnessSegmentAt t segments).map (fun p => (p.left, p.right)) = some (upperSegmentPairAfter y segments initial) := by
  induction segments generalizing lower initial with
  | nil => simp at hLast
  | cons head tail ih =>
    have hBorn : head.bottom ≤ y := hChain.1.trans_le hy
    have hNext := hChain.2
    cases ht : head.top with
    | none =>
      rw [ht] at hNext
      subst tail
      refine ⟨1, zero_lt_one, fun t ht' => ?_⟩
      simp [witnessSegmentAt, ht, upperSegmentPairAfter, hBorn]
    | some cap =>
      rw [ht] at hNext
      by_cases hBefore : y < cap
      · have hSame : upperSegmentPairAfter y tail (head.left, head.right) = (head.left, head.right) := by
          cases tail with
          | nil => rfl
          | cons next rest =>
            have hAbove : ¬next.bottom ≤ y := by simpa only [hNext.2.1] using hBefore.not_ge
            simp [upperSegmentPairAfter, hAbove]
        refine ⟨cap - y, sub_pos.mpr hBefore, fun t hT => ?_⟩
        have hBeforeCap : ¬cap < t := not_lt_of_ge (by linarith only [hT.2])
        simp [witnessSegmentAt, ht, hBeforeCap, upperSegmentPairAfter, hBorn, hSame]
      · have hTail : tail.getLast? = some last := by
          cases he : tail.getLast? with
          | none =>
            have hHead : head = last := by simpa [List.getLast?_cons, he] using hLast
            have hBad : head.top = none := hHead.symm ▸ hEnd
            rw [ht] at hBad
            cases hBad
          | some p => simpa [List.getLast?_cons, he] using hLast
        obtain ⟨radius, hRadius, hAfter⟩ := ih cap hNext.2 hTail (le_of_not_gt hBefore) (head.left, head.right)
        refine ⟨radius, hRadius, fun t hT => ?_⟩
        have hPast : cap < t := (le_of_not_gt hBefore).trans_lt hT.1
        simpa only [witnessSegmentAt, ht, Option.map_some, Option.getD_some, decide_eq_true_eq, ite_eq_left hPast,
          upperSegmentPairAfter, ite_eq_left hBorn] using hAfter t hT

theorem fullUpperPairAfter_near {n : Nat} (lift : Fin n → Lift) (run : FullUpperSweep n)
    (hChain : BridgeChain run.sweep.segments run.seed.ordinate) (last : BridgeSegment n)
    (hLast : run.sweep.segments.getLast? = some last) (hTop : last.top = none) (y : ℝ) :
    let pair := upperSegmentPairAfter y run.sweep.segments (run.seed.left, run.seed.right)
    ∃ radius > 0, ∀ t ∈ Set.Ioo y (y + radius),
      ((fullUpperBridgeAt lift run t).left, (fullUpperBridgeAt lift run t).right) = pair := by
  by_cases hy : y < run.seed.ordinate
  · have hPair : upperSegmentPairAfter y run.sweep.segments (run.seed.left, run.seed.right) =
        (run.seed.left, run.seed.right) := by
      cases he : run.sweep.segments with
      | nil => rfl
      | cons head tail =>
        have hBorn := (show BridgeChain (head :: tail) run.seed.ordinate by rwa [he] at hChain).1
        have hAbove : ¬head.bottom ≤ y := by simpa only [hBorn] using hy.not_ge
        simp [upperSegmentPairAfter, hAbove]
    refine ⟨run.seed.ordinate - y, sub_pos.mpr hy, fun t ht => ?_⟩
    have hT : t ≤ run.seed.ordinate := by linarith only [ht.2]
    simp [fullUpperBridgeAt, hT, hPair]
  · obtain ⟨radius, hRadius, hAfter⟩ := upperSegmentPairAfter_near run.sweep.segments run.seed.ordinate hChain last hLast hTop
      y (le_of_not_gt hy) (run.seed.left, run.seed.right)
    refine ⟨radius, hRadius, fun t hT => ?_⟩
    have hAfterSeed : ¬ t ≤ run.seed.ordinate := ((le_of_not_gt hy).trans_lt hT.1).not_ge
    simp [fullUpperBridgeAt, hAfterSeed, hAfter t hT]

end ConvexLean.AreaEnvelope
