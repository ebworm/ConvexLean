import ConvexLean.AreaFullUpperSweep
import ConvexLean.AreaMergedWitnessAudit
import ConvexLean.AreaBridgeContinuity

/-! Read the exact bridge at any ordinate directly from the completed
chain, including its initial unbounded interval. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem witnessSegmentAt_complete {n : Nat} (segments : List (BridgeSegment n)) (lower : ℝ)
    (hChain : BridgeChain segments lower) (last : BridgeSegment n) (hLast : segments.getLast? = some last)
    (hUnbounded : last.top = none) (y : ℝ) (hy : lower ≤ y) :
    ∃ selected ∈ segments, witnessSegmentAt y segments = some selected ∧ selected.contains y := by
  induction segments generalizing lower with
  | nil => simp at hLast
  | cons first tail ih =>
    have hBot := hChain.1
    have hNext := hChain.2
    have hLo : first.bottom ≤ y := hBot.symm ▸ hy
    cases he : first.top with
    | none =>
      exact ⟨first, List.mem_cons_self, by simp [witnessSegmentAt, he], hLo, by simp [WithinEnd, he]⟩
    | some top =>
      by_cases hY : y ≤ top
      · have hKeep : ¬ top < y := not_lt_of_ge hY
        exact ⟨first, List.mem_cons_self, by simp [witnessSegmentAt, he, hKeep], hLo, by simpa [WithinEnd, he] using hY⟩
      · have hTail : tail.getLast? = some last := by
          cases ht : tail.getLast? with
          | none =>
            have hEq : first = last := by simpa [List.getLast?_cons, ht] using hLast
            have hBad : first.top = none := hEq.symm ▸ hUnbounded
            rw [he] at hBad
            cases hBad
          | some q => simpa [List.getLast?_cons, ht] using hLast
        rw [he] at hNext
        have hAfter : top < y := lt_of_not_ge hY
        obtain ⟨p, hp, hAt, hContains⟩ := ih top hNext.2 hTail hAfter.le
        exact ⟨p, List.mem_cons_of_mem _ hp, by simp [witnessSegmentAt, he, hAfter, hAt], hContains⟩

def fullUpperBridgeAt {n : Nat} (lift : Fin n → Lift) (run : FullUpperSweep n) (y : ℝ) : SpatialBridge (Fin n) :=
  let pair := if y ≤ run.seed.ordinate then (run.seed.left, run.seed.right)
    else (witnessSegmentAt y run.sweep.segments).map (fun p => (p.left, p.right)) |>.getD (run.seed.left, run.seed.right)
  ⟨pair.1, pair.2, (bridgeLine (lift pair.1) (lift pair.2)).eval y⟩

theorem fullUpperBridgeAt_valid {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (run : FullUpperSweep n) (hSeed : UpperNegativeSeed.Valid lift sites L R (some run.seed))
    (hChain : BridgeChain run.sweep.segments run.seed.ordinate) (last : BridgeSegment n)
    (hLast : run.sweep.segments.getLast? = some last) (hTop : last.top = none)
    (hActive : ∀ p ∈ run.sweep.segments, ∀ y, p.contains y →
      SpatialBridge.Valid lift y sites L R
        (some ⟨p.left, p.right, (bridgeLine (lift p.left) (lift p.right)).eval y⟩)) (y : ℝ) :
    SpatialBridge.Valid lift y sites L R (some (fullUpperBridgeAt lift run y)) := by
  by_cases hy : y ≤ run.seed.ordinate
  · have hL : run.seed.left ∈ L := hSeed.1
    have hR : run.seed.right ∈ R := hSeed.2.1
    simp only [fullUpperBridgeAt, ite_eq_left hy]
    exact ⟨hL, hR, bridgeLine_tie _ _ (hX (hSep _ hL _ hR)).ne y, fun w hw => (hSeed.2.2 y hy w hw).1⟩
  · obtain ⟨p, hp, hLookup, hIn⟩ := witnessSegmentAt_complete run.sweep.segments run.seed.ordinate
      hChain last hLast hTop y (le_of_not_ge hy)
    simp only [fullUpperBridgeAt, ite_eq_right hy, hLookup, Option.map_some, Option.getD_some]
    exact hActive p hp y hIn

theorem fullUpperBridgeAt_continuous {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSet : sites.toFinset = L ∪ R) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (run : FullUpperSweep n) (hValid : ∀ y, SpatialBridge.Valid lift y sites L R (some (fullUpperBridgeAt lift run y))) :
    Continuous (fun y => (fullUpperBridgeAt lift run y).abscissa) := by
  apply spatialBridge_abscissa_continuous lift hX L R hSep
  intro y
  obtain ⟨ha, hb, hEq, hMax⟩ := hValid y
  exact ⟨ha, hb, hEq, fun w hw => hMax w (List.mem_toFinset.mp (hSet.symm ▸ hw))⟩

end ConvexLean.AreaEnvelope
