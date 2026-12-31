import ConvexLean.AreaCompleteUpperChildren
import ConvexLean.AreaUpperMergeAssembly

/-! The counted node merge runs the complete indexed seam and uses its
returned chain to drive the actual boundary-row assembly. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def mergeClosedUpperRows {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (leftCaps rightCaps : List (UpperMergeMarker n)) : Counted (Option (FullUpperSweep n × AssembledUpperRows n)) :=
  let cut := prepareCompleteChildUpperSweep lift hX isLeft sites rows
  match cut.out with
  | none => ⟨none, cut.steps + 12⟩
  | some seam =>
    let assembled := assembleUpperRows lift isLeft rows leftCaps rightCaps seam
    ⟨some (seam, assembled.out), cut.steps + assembled.steps + 24⟩

theorem prepareFullUpperSweep_returned_chain {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n))) (fuel : Nat)
    (returned : FullUpperSweep n) (hReturned : (prepareFullUpperSweep lift hX isLeft sites rows fuel).out = some returned) :
    BridgeChain returned.sweep.segments returned.seed.ordinate ∧ returned.sweep.segments.length ≤ fuel ∧
      (returned.sweep.complete = true → ∃ last, returned.sweep.segments.getLast? = some last ∧ last.top = none) := by
  let seed := prepareUpperNegativeSeed lift hX isLeft sites
  cases hSeed : seed.out with
  | none =>
    have he : (prepareUpperNegativeSeed lift hX isLeft sites).out = none := hSeed
    simp [prepareFullUpperSweep, he] at hReturned
  | some first =>
    let initial : IndexedUpperSweepState n := ⟨rows, Array.replicate n [], Array.replicate n 0, 1, first.ordinate,
      first.left, first.right⟩
    let run := (runIndexedUpperSweep lift hX isLeft fuel initial).out
    have he : (prepareUpperNegativeSeed lift hX isLeft sites).out = some first := hSeed
    have hResult : ⟨first, run⟩ = returned := Option.some.inj (by simpa only [prepareFullUpperSweep, he, run, initial] using hReturned)
    rw [← hResult]
    obtain ⟨hChain, hLast⟩ := runIndexedUpperSweep_chain lift hX isLeft fuel initial
    obtain ⟨hLen, hEvents⟩ := runIndexedUpperSweep_event_bound lift hX isLeft fuel initial
    exact ⟨hChain, hLen.trans hEvents, hLast⟩

set_option maxHeartbeats 700000 in
theorem mergeClosedUpperRows_verified_run {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n)
    (L R : Finset (Fin n)) (data : IndexedUpperStatic lift isLeft sites L R rows)
    (hSorted : sites.Pairwise (· < ·)) (hL : L.Nonempty) (hR : R.Nonempty)
    (leftCaps rightCaps : List (UpperMergeMarker n)) (hLeft : leftCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hRight : rightCaps.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) :
    let result := mergeClosedUpperRows lift hX isLeft sites rows leftCaps rightCaps
    ∃ seam output, result.out = some (seam, output) ∧ seam.sweep.complete = true ∧
      (∀ y, SpatialBridge.Valid lift y sites L R (some (fullUpperBridgeAt lift seam y))) ∧
      output.rows.size = n ∧ output.caps.Pairwise (fun a b => a.ordinate ≤ b.ordinate) ∧
      result.steps ≤ 3528 * indexedBoundaryWork n rows + 24924 * n + 192 * sites.length +
        1488 * (leftCaps.length + rightCaps.length) + 16 * (output.rows.toList.map fun row => row.remaining.length).sum + 3916 := by
  let cut := prepareCompleteChildUpperSweep lift hX isLeft sites rows
  obtain ⟨seam, hSeam, hDone, hRead⟩ := prepareCompleteChildUpperSweep_trace lift hX isLeft sites rows hRows L R data hSorted hL hR
  obtain ⟨_, hSweepWork⟩ := prepareCompleteChildUpperSweep_verified lift hX isLeft sites rows hRows L R data hSorted hL hR
  have hFull : (prepareFullUpperSweep lift hX isLeft sites rows (upperSweepFuelFor rows (6 * n))).out = some seam := hSeam
  obtain ⟨hChain, hLen, _⟩ := prepareFullUpperSweep_returned_chain lift hX isLeft sites rows _ seam hFull
  let assembled := assembleUpperRows lift isLeft rows leftCaps rightCaps seam
  obtain ⟨hSize, hSortedCaps, _, hAssembleWork⟩ := assembleUpperRows_work lift isLeft rows hRows leftCaps rightCaps seam hChain hLeft hRight
  refine ⟨seam, assembled.out, ?_, hDone, hRead, hSize, hSortedCaps, ?_⟩
  · simp only [mergeClosedUpperRows, hSeam, assembled]
  · simp only [mergeClosedUpperRows, hSeam]
    change cut.steps + assembled.steps + 24 ≤ _
    change cut.steps ≤ 2028 * indexedBoundaryWork n rows + 15856 * n + 192 * sites.length + 856 at hSweepWork
    change assembled.steps ≤ 12 * indexedBoundaryWork n rows +
      1488 * (leftCaps.length + rightCaps.length + seam.sweep.segments.length) +
      16 * (assembled.out.rows.toList.map fun row => row.remaining.length).sum + 140 * n + 60 at hAssembleWork
    change seam.sweep.segments.length ≤ indexedBoundaryWork n rows + 6 * n + 2 at hLen
    omega

end ConvexLean.AreaEnvelope
