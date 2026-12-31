import ConvexLean.AreaCompleteUpperSweep
import ConvexLean.AreaChildTiedBudget

/-! The complete merge needs extreme input vertices only within each
child, allowing discarded vertices in the union. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

theorem largeUpperFaceBudget_of_children {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hPartition : L ∪ R = Finset.univ) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (hExtremeL : lift '' (L : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (L : Set (Fin n)))).extremePoints ℝ)
    (hExtremeR : lift '' (R : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (R : Set (Fin n)))).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0) :
    LargeUpperFaceBudget lift (6 * n) := by
  intro times query top hY hSupport face hFace hBig
  have hDisjoint : Disjoint L R := Finset.disjoint_left.mpr fun i hL hR => (lt_irrefl i) (hSep i hL i hR)
  simpa only [← Nat.mul_assoc] using bridgeTiedVolume_le_children lift hX L R hPartition hDisjoint hExtremeL hExtremeR
    hTurn times query top hY hSupport face hFace hBig

def prepareCompleteChildUpperSweep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n))) :
    Counted (Option (FullUpperSweep n)) :=
  prepareCompleteUpperSweepWithBudget lift hX isLeft sites rows (6 * n)

theorem prepareCompleteChildUpperSweep_verified {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (hRows : rows.size = n) (L R : Finset (Fin n)) (data : IndexedUpperStatic lift isLeft sites L R rows)
    (hSorted : sites.Pairwise (· < ·)) (hL : L.Nonempty) (hR : R.Nonempty) :
    let result := prepareCompleteChildUpperSweep lift hX isLeft sites rows
    (∃ run, result.out = some run ∧ run.sweep.complete = true ∧
      ∀ y, ∃ b : SpatialBridge (Fin n), SpatialBridge.Valid lift y sites L R (some b)) ∧
    result.steps ≤ 2028 * indexedBoundaryWork n rows + 15856 * n + 192 * sites.length + 856 := by
  have hBudget := largeUpperFaceBudget_of_children lift hX L R data.partition data.separated data.leftExtreme data.rightExtreme data.turn
  obtain ⟨hCorrect, hRate⟩ := prepareCompleteUpperSweep_verified_of_faces lift hX isLeft sites rows hRows L R data hSorted hL hR _ hBudget
  change (prepareCompleteChildUpperSweep lift hX isLeft sites rows).steps ≤ _ at hRate
  rw [← Nat.mul_assoc] at hRate
  refine ⟨hCorrect, ?_⟩
  change (prepareCompleteChildUpperSweep lift hX isLeft sites rows).steps ≤ _
  omega

theorem prepareCompleteChildUpperSweep_trace {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (sites : List (Fin n)) (rows : Array (BoundaryCursorData (Fin n)))
    (hRows : rows.size = n) (L R : Finset (Fin n)) (data : IndexedUpperStatic lift isLeft sites L R rows)
    (hSorted : sites.Pairwise (· < ·)) (hL : L.Nonempty) (hR : R.Nonempty) :
    ∃ run, (prepareCompleteChildUpperSweep lift hX isLeft sites rows).out = some run ∧ run.sweep.complete = true ∧
      ∀ y, SpatialBridge.Valid lift y sites L R (some (fullUpperBridgeAt lift run y)) := by
  have hBudget := largeUpperFaceBudget_of_children lift hX L R data.partition data.separated data.leftExtreme data.rightExtreme data.turn
  exact (prepareCompleteUpperSweep_trace_of_faces lift hX isLeft sites rows hRows L R data hSorted hL hR _ hBudget).1

end ConvexLean.AreaEnvelope
