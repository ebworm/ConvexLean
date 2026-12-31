import ConvexLean.AreaBridgeChainBudget
import ConvexLean.AreaIndexedUpperStart
import ConvexLean.AreaFullUpperSweep
import ConvexLean.AreaBridgeLookup

/-! The linear event budget determines sufficient fuel for the actual
upper merge. The resulting chain is complete on every real ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def upperSweepFuelFor {n : Nat} (original : Array (BoundaryCursorData (Fin n))) (bound : Nat) : Nat :=
  indexedBoundaryWork n original + bound + 2

def upperSweepFuel {n : Nat} (original : Array (BoundaryCursorData (Fin n))) : Nat := upperSweepFuelFor original (4 * n)

set_option maxHeartbeats 650000 in
theorem runIndexedUpperSweep_complete_of_faces {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (original : Array (BoundaryCursorData (Fin n)))
    (sites : List (Fin n)) (L R : Finset (Fin n)) (s : IndexedUpperSweepState n)
    (data : IndexedUpperStatic lift isLeft sites L R original) (hs : IndexedUpperInvariant lift L R original s)
    (bound : Nat) (hBudget : LargeUpperFaceBudget lift bound) :
    let run := runIndexedUpperSweep lift hX isLeft (upperSweepFuelFor original bound) s
    run.out.complete = true ∧
    run.steps ≤ 12 * indexedBoundaryWork n s.rows + 2016 * indexedBoundaryWork n original + 2640 * bound + 772 := by
  let fuel := upperSweepFuelFor original bound
  let run := runIndexedUpperSweep lift hX isLeft fuel s
  obtain ⟨hValid, hExhaust, hWork⟩ := runIndexedUpperSweep_verified lift hX isLeft original sites L R fuel s data hs
  obtain ⟨hLen, hCharge⟩ := runIndexedUpperSweep_charges lift hX isLeft original sites L R fuel s data hs
  have hChain := (runIndexedUpperSweep_chain lift hX isLeft fuel s).1
  obtain ⟨hCount, hVolume⟩ := indexedBridgeChain_budget_of_faces lift hX bound hBudget L R data.partition data.separated
    (upperBoundaryCaps original) run.out.segments s.y ⟨s.left, s.right, s.y, none⟩ hChain hValid hCharge
  have hCaps := upperBoundaryCaps_bound original
  change run.out.segments.length = run.out.events at hLen
  refine ⟨?_, ?_⟩
  · by_contra hNot
    have hFalse : run.out.complete = false := Bool.eq_false_iff.mpr hNot
    have hFull := (hExhaust hFalse).1
    change run.out.events = indexedBoundaryWork n original + bound + 2 at hFull
    omega
  · change run.steps + 12 * indexedBoundaryWork n run.out.state.rows ≤ 12 * indexedBoundaryWork n s.rows +
      624 * indexedChainVolume lift L R run.out.segments + 768 * run.out.events + 4 at hWork
    change run.steps ≤ _
    omega

theorem runIndexedUpperSweep_complete {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (original : Array (BoundaryCursorData (Fin n)))
    (sites : List (Fin n)) (L R : Finset (Fin n)) (s : IndexedUpperSweepState n)
    (data : IndexedUpperStatic lift isLeft sites L R original) (hs : IndexedUpperInvariant lift L R original s)
    (hExtreme : Set.range lift ⊆ (convexHull ℝ (Set.range lift)).extremePoints ℝ) :
    let run := runIndexedUpperSweep lift hX isLeft (upperSweepFuel original) s
    run.out.complete = true ∧
    run.steps ≤ 12 * indexedBoundaryWork n s.rows + 2016 * indexedBoundaryWork n original + 10560 * n + 772 := by
  simpa only [upperSweepFuel, ← Nat.mul_assoc] using runIndexedUpperSweep_complete_of_faces lift hX isLeft original
    sites L R s data hs (4 * n) (largeUpperFaceBudget_of_extreme lift hX hExtreme data.turn)

def prepareCompleteUpperSweepWithBudget {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n))) (bound : Nat) :
    Counted (Option (FullUpperSweep n)) :=
  prepareFullUpperSweep lift hX isLeft sites rows (upperSweepFuelFor rows bound)

def prepareCompleteUpperSweep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n))) :
    Counted (Option (FullUpperSweep n)) :=
  prepareFullUpperSweep lift hX isLeft sites rows (upperSweepFuel rows)

set_option maxHeartbeats 750000 in
theorem prepareCompleteUpperSweep_trace_of_faces {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (hRows : rows.size = n) (L R : Finset (Fin n)) (data : IndexedUpperStatic lift isLeft sites L R rows)
    (hSorted : sites.Pairwise (· < ·)) (hL : L.Nonempty) (hR : R.Nonempty)
    (bound : Nat) (hBudget : LargeUpperFaceBudget lift bound) :
    let result := prepareCompleteUpperSweepWithBudget lift hX isLeft sites rows bound
    (∃ run, result.out = some run ∧ run.sweep.complete = true ∧
      ∀ y, SpatialBridge.Valid lift y sites L R (some (fullUpperBridgeAt lift run y))) ∧
    result.steps ≤ 2028 * indexedBoundaryWork n rows + 2640 * bound + 16 * n + 192 * sites.length + 856 := by
  let seed := prepareUpperNegativeSeed lift hX isLeft sites
  have hSeed := prepareUpperNegativeSeed_correct lift hX isLeft sites L R hSorted data.siteSet data.separated
    (fun i _ => data.selectsLeft i) (fun l hl r hr w _ hwl hwr =>
      data.turn l r w (data.separated l hl r hr).ne hwl.symm hwr.symm)
  have hSeedWork := prepareUpperNegativeSeed_steps lift hX isLeft sites
  change seed.steps ≤ 192 * sites.length + 44 + 16 at hSeedWork
  change UpperNegativeSeed.Valid lift sites L R seed.out at hSeed
  cases he : seed.out with
  | none =>
    rw [he] at hSeed
    exact (hSeed.elim (fun h => hL.ne_empty h) (fun h => hR.ne_empty h)).elim
  | some first =>
    rw [he] at hSeed
    let initial : IndexedUpperSweepState n := ⟨rows, Array.replicate n [], Array.replicate n 0, 1,
      first.ordinate, first.left, first.right⟩
    let sweep := runIndexedUpperSweep lift hX isLeft (upperSweepFuelFor rows bound) initial
    have hStart := upperNegativeSeed_initialInvariant lift hX sites L R data.siteSet data.separated rows hRows first hSeed
    obtain ⟨hDone, hWork⟩ := runIndexedUpperSweep_complete_of_faces lift hX isLeft rows sites L R initial data hStart bound hBudget
    obtain ⟨hChain, hLast⟩ := runIndexedUpperSweep_chain lift hX isLeft (upperSweepFuelFor rows bound) initial
    obtain ⟨last, hLastSome, hUnbounded⟩ := hLast hDone
    have hValid := (runIndexedUpperSweep_verified lift hX isLeft rows sites L R (upperSweepFuelFor rows bound) initial data hStart).1
    have he' : (prepareUpperNegativeSeed lift hX isLeft sites).out = some first := he
    refine ⟨⟨⟨first, sweep.out⟩, ?_, hDone, ?_⟩, ?_⟩
    · simp only [prepareCompleteUpperSweepWithBudget, prepareFullUpperSweep, he', sweep, initial]
    · intro y
      apply fullUpperBridgeAt_valid lift hX sites L R data.separated ⟨first, sweep.out⟩ hSeed hChain last hLastSome hUnbounded
      intro p hp ordinate hOrd
      obtain ⟨hl, hr, hPair⟩ := hValid p hp
      exact ⟨hl, hr, bridgeLine_tie _ _ (hX (data.separated _ hl _ hr)).ne ordinate,
        fun i hi => hPair ordinate hOrd i (data.siteSet ▸ List.mem_toFinset.mpr hi)⟩
    · simp only [prepareCompleteUpperSweepWithBudget, prepareFullUpperSweep, he']
      change sweep.steps ≤ 12 * indexedBoundaryWork n rows + 2016 * indexedBoundaryWork n rows + 2640 * bound + 772 at hWork
      change seed.steps + sweep.steps + 16 * n + 24 ≤ _
      omega

theorem prepareCompleteUpperSweep_verified_of_faces {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (hRows : rows.size = n) (L R : Finset (Fin n)) (data : IndexedUpperStatic lift isLeft sites L R rows)
    (hSorted : sites.Pairwise (· < ·)) (hL : L.Nonempty) (hR : R.Nonempty)
    (bound : Nat) (hBudget : LargeUpperFaceBudget lift bound) :
    let result := prepareCompleteUpperSweepWithBudget lift hX isLeft sites rows bound
    (∃ run, result.out = some run ∧ run.sweep.complete = true ∧
      ∀ y, ∃ b : SpatialBridge (Fin n), SpatialBridge.Valid lift y sites L R (some b)) ∧
    result.steps ≤ 2028 * indexedBoundaryWork n rows + 2640 * bound + 16 * n + 192 * sites.length + 856 := by
  obtain ⟨⟨run, hOut, hDone, hRead⟩, hWork⟩ := prepareCompleteUpperSweep_trace_of_faces lift hX isLeft sites rows hRows L R
    data hSorted hL hR bound hBudget
  exact ⟨⟨run, hOut, hDone, fun y => ⟨fullUpperBridgeAt lift run y, hRead y⟩⟩, hWork⟩

theorem prepareCompleteUpperSweep_verified {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (hRows : rows.size = n) (L R : Finset (Fin n)) (data : IndexedUpperStatic lift isLeft sites L R rows)
    (hSorted : sites.Pairwise (· < ·)) (hL : L.Nonempty) (hR : R.Nonempty)
    (hExtreme : Set.range lift ⊆ (convexHull ℝ (Set.range lift)).extremePoints ℝ) :
    let result := prepareCompleteUpperSweep lift hX isLeft sites rows
    (∃ run, result.out = some run ∧ run.sweep.complete = true ∧
      ∀ y, ∃ b : SpatialBridge (Fin n), SpatialBridge.Valid lift y sites L R (some b)) ∧
    result.steps ≤ 2028 * indexedBoundaryWork n rows + 10576 * n + 192 * sites.length + 856 := by
  obtain ⟨hCorrect, hRate⟩ := prepareCompleteUpperSweep_verified_of_faces lift hX isLeft sites rows hRows L R data hSorted hL hR
    (4 * n) (largeUpperFaceBudget_of_extreme lift hX hExtreme data.turn)
  change (prepareCompleteUpperSweep lift hX isLeft sites rows).steps ≤ _ at hRate
  rw [← Nat.mul_assoc] at hRate
  refine ⟨hCorrect, ?_⟩
  change (prepareCompleteUpperSweep lift hX isLeft sites rows).steps ≤ _
  omega

end ConvexLean.AreaEnvelope
