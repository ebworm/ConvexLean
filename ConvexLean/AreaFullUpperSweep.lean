import ConvexLean.AreaUpperNegativeSeed
import ConvexLean.AreaIndexedUpperSweep
import ConvexLean.AreaBridgeSegments

/-! Initialize the measured sweep with the actual first contacts. The
initial pair also represents the entire part below the finite start. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure FullUpperSweep (n : Nat) where
  seed : UpperNegativeSeed (Fin n)
  sweep : IndexedUpperSweepRun n

def prepareFullUpperSweep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (fuel : Nat) : Counted (Option (FullUpperSweep n)) :=
  let seed := prepareUpperNegativeSeed lift hX isLeft sites
  match seed.out with
  | none => ⟨none, seed.steps + 12⟩
  | some first =>
    let state : IndexedUpperSweepState n :=
      ⟨rows, Array.replicate n [], Array.replicate n 0, 1, first.ordinate, first.left, first.right⟩
    let sweep := runIndexedUpperSweep lift hX isLeft fuel state
    ⟨some ⟨first, sweep.out⟩, seed.steps + sweep.steps + 16 * n + 24⟩

theorem prepareFullUpperSweep_some {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (fuel : Nat) (L R : Finset (Fin n)) (hSorted : sites.Pairwise (· < ·)) (hSet : sites.toFinset = L ∪ R)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hSelect : ∀ v ∈ sites, isLeft v = true ↔ v ∈ L)
    (hTurn : ∀ l ∈ L, ∀ r ∈ R, ∀ w ∈ sites, w ≠ l → w ≠ r → orient (lift l).1 (lift r).1 (lift w).1 ≠ 0)
    (hLeft : L.Nonempty) (hRight : R.Nonempty) :
    ∃ run, (prepareFullUpperSweep lift hX isLeft sites rows fuel).out = some run ∧
      UpperNegativeSeed.Valid lift sites L R (some run.seed) ∧
      (prepareFullUpperSweep lift hX isLeft sites rows fuel).steps ≤
        (runIndexedUpperSweep lift hX isLeft fuel
          ⟨rows, Array.replicate n [], Array.replicate n 0, 1, run.seed.ordinate, run.seed.left, run.seed.right⟩).steps +
          192 * sites.length + 16 * n + 84 := by
  let seed := prepareUpperNegativeSeed lift hX isLeft sites
  have hSeed := prepareUpperNegativeSeed_correct lift hX isLeft sites L R hSorted hSet hSep hSelect hTurn
  have hSteps := prepareUpperNegativeSeed_steps lift hX isLeft sites
  change UpperNegativeSeed.Valid lift sites L R seed.out at hSeed
  change seed.steps ≤ 192 * sites.length + 60 at hSteps
  cases hs : seed.out with
  | none =>
    rw [hs] at hSeed
    rcases hSeed with hL | hR
    · exact (hLeft.ne_empty hL).elim
    · exact (hRight.ne_empty hR).elim
  | some first =>
    rw [hs] at hSeed
    let state : IndexedUpperSweepState n :=
      ⟨rows, Array.replicate n [], Array.replicate n 0, 1, first.ordinate, first.left, first.right⟩
    let run := runIndexedUpperSweep lift hX isLeft fuel state
    have hs' : (prepareUpperNegativeSeed lift hX isLeft sites).out = some first := hs
    refine ⟨⟨first, run.out⟩, ?_, hSeed, ?_⟩
    · simp only [prepareFullUpperSweep, hs', run, state]
    · simp only [prepareFullUpperSweep, hs']
      change seed.steps + run.steps + 16 * n + 24 ≤ run.steps + 192 * sites.length + 16 * n + 84
      omega

theorem bridgeChain_covers_above {n : Nat} (segments : List (BridgeSegment n)) (lower : ℝ)
    (hChain : BridgeChain segments lower) (last : BridgeSegment n)
    (hLast : segments.getLast? = some last) (hUnbounded : last.top = none) (y : ℝ) (hy : lower ≤ y) :
    ∃ p ∈ segments, p.contains y := by
  induction segments generalizing lower with
  | nil => simp at hLast
  | cons p rest ih =>
    have hP : p.bottom = lower := hChain.1
    have hNext := hChain.2
    cases ht : p.top with
    | none => exact ⟨p, List.mem_cons_self, ⟨by simpa [hP] using hy, by simp [WithinEnd, ht]⟩⟩
    | some top =>
      by_cases hY : y ≤ top
      · exact ⟨p, List.mem_cons_self, ⟨by simpa [hP] using hy, by simpa [WithinEnd, ht] using hY⟩⟩
      · have hTail : rest.getLast? = some last := by
          cases he : rest.getLast? with
          | none =>
            have hEq : p = last := by simpa [List.getLast?_cons, he] using hLast
            have hpTop : p.top = none := hEq.symm ▸ hUnbounded
            rw [ht] at hpTop
            cases hpTop
          | some p' => simpa [List.getLast?_cons, he] using hLast
        have hCons : lower < top ∧ BridgeChain rest top := by simpa only [ht] using hNext
        obtain ⟨piece, hp, hPiece⟩ := ih top hCons.2 hTail (le_of_not_ge hY)
        exact ⟨piece, List.mem_cons_of_mem _ hp, hPiece⟩

theorem fullUpperSweep_covers {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (run : FullUpperSweep n) (hSeed : UpperNegativeSeed.Valid lift sites L R (some run.seed))
    (hChain : BridgeChain run.sweep.segments run.seed.ordinate)
    (last : BridgeSegment n) (hLast : run.sweep.segments.getLast? = some last) (hTop : last.top = none)
    (hActive : ∀ p ∈ run.sweep.segments, ∀ y, p.contains y →
      SpatialBridge.Valid lift y sites L R
        (some ⟨p.left, p.right, (bridgeLine (lift p.left) (lift p.right)).eval y⟩)) (y : ℝ) :
    ∃ b : SpatialBridge (Fin n), SpatialBridge.Valid lift y sites L R (some b) := by
  by_cases hy : y ≤ run.seed.ordinate
  · have hL : run.seed.left ∈ L := hSeed.1
    have hR : run.seed.right ∈ R := hSeed.2.1
    refine ⟨⟨run.seed.left, run.seed.right, (bridgeLine (lift run.seed.left) (lift run.seed.right)).eval y⟩,
      hL, hR, bridgeLine_tie _ _ (hX (hSep _ hL _ hR)).ne y, fun w hw => (hSeed.2.2 y hy w hw).1⟩
  · obtain ⟨p, hp, hY⟩ := bridgeChain_covers_above _ _ hChain last hLast hTop y (le_of_not_ge hy)
    exact ⟨_, hActive p hp y hY⟩

end ConvexLean.AreaEnvelope
