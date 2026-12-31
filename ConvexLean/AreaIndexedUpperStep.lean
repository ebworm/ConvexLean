import ConvexLean.AreaIndexedUpperTransition
import ConvexLean.AreaBridgeSegments

/-! Every actual indexed step emits a supported interval. A finite
interval advances the invariant, and an unbounded interval finishes. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

structure IndexedUpperStatic {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (sites : List (Fin n)) (L R : Finset (Fin n)) (original : Array (BoundaryCursorData (Fin n))) : Prop where
  partition : L ∪ R = Finset.univ
  siteSet : sites.toFinset = L ∪ R
  separated : ∀ l ∈ L, ∀ r ∈ R, l < r
  selectsLeft : ∀ i, isLeft i = true ↔ i ∈ L
  leftDirectory : ClosedUpperBoundaryDirectory lift L original
  rightDirectory : ClosedUpperBoundaryDirectory lift R original
  leftExtreme : lift '' (L : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (L : Set (Fin n)))).extremePoints ℝ
  rightExtreme : lift '' (R : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (R : Set (Fin n)))).extremePoints ℝ
  turn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0

set_option maxHeartbeats 800000 in
theorem stepIndexedUpperSweep_verified {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (original : Array (BoundaryCursorData (Fin n)))
    (s : IndexedUpperSweepState n) (sites : List (Fin n)) (L R : Finset (Fin n))
    (data : IndexedUpperStatic lift isLeft sites L R original) (hs : IndexedUpperInvariant lift L R original s) :
    let run := stepIndexedUpperSweep lift hX isLeft s
    ∃ piece, run.out.segment = some piece ∧ piece.left ∈ L ∧ piece.right ∈ R ∧
      (∀ y, piece.contains y → upperPairAt lift (L ∪ R) piece.left piece.right y) ∧
      (run.out.complete = true ∨ run.out.continues = true ∧ IndexedUpperInvariant lift L R original run.out.state) ∧
      run.steps + 12 * indexedBoundaryWork n run.out.state.rows ≤ 12 * indexedBoundaryWork n s.rows +
        624 * indexedEventVolume lift L R s.left s.right piece.top + 752 := by
  let line := bridgeLine (lift s.left) (lift s.right)
  let cursor := advanceIndexedBridge s.rows s.y line s.left s.right
  obtain ⟨hSome, hProgress, hSupport⟩ := advanceIndexedBridge_fromClosed lift hX original s.rows hs.rowsSize s.y
    (hs.tracks s.y le_rfl) L R data.separated data.leftDirectory data.rightDirectory s.left s.right
    hs.left_mem hs.right_mem hs.near_support
  change cursor.out.pieces.isSome = true at hSome
  cases hPieces : cursor.out.pieces with
  | none => simp [hPieces] at hSome
  | some pieces =>
    have hPieces' : (advanceIndexedBridge s.rows s.y (bridgeLine (lift s.left) (lift s.right)) s.left s.right).out.pieces =
        some pieces := hPieces
    cases hTop : cursor.out.top with
    | none =>
      have hTop' : (advanceIndexedBridge s.rows s.y (bridgeLine (lift s.left) (lift s.right)) s.left s.right).out.top = none := hTop
      refine ⟨⟨s.left, s.right, s.y, none⟩, ?_⟩
      simp only [stepIndexedUpperSweep, hPieces', hTop']
      refine ⟨True.intro, hs.left_mem, hs.right_mem, ?_, Or.inl True.intro, ?_⟩
      · intro y hy
        exact hSupport y hy.1 (by rw [hTop']; exact hy.2)
      · have hWork := (advanceIndexedBridge_work s.rows hs.rowsSize s.y line s.left s.right).2
        change cursor.steps + 12 * indexedBoundaryWork n cursor.out.rows ≤ 12 * indexedBoundaryWork n s.rows + 432 at hWork
        change cursor.steps + 36 + 12 * indexedBoundaryWork n cursor.out.rows ≤ _
        simp only [indexedEventVolume]
        omega
    | some next =>
      have hTop' : (advanceIndexedBridge s.rows s.y (bridgeLine (lift s.left) (lift s.right)) s.left s.right).out.top = some next := hTop
      have hNext : s.y < next := hProgress next hTop'
      let q : Point := (line.eval next, next)
      let event := prepareIndexedBridgeEvent lift hX next s.stamp isLeft (leftBridgeEligible lift isLeft q s.left)
        (rightBridgeEligible lift isLeft q s.right) cursor.out.rows s.contacts s.marks s.left s.right
      have hAt : upperPairAt lift (L ∪ R) s.left s.right next :=
        hSupport next hNext.le (by rw [hTop']; exact le_rfl)
      obtain ⟨⟨bridge, hOut, hInvariant⟩, hWork⟩ := indexedUpperFiniteEvent_verified lift hX isLeft original s sites L R
        data.partition data.siteSet data.separated data.selectsLeft data.leftDirectory data.rightDirectory
        data.leftExtreme data.rightExtreme data.turn hs next hNext.le hAt
      let new : IndexedUpperSweepState n := ⟨event.out.cursors, event.out.contacts, event.out.event.marks, s.stamp + 4,
        next, bridge.left, bridge.right⟩
      have hOut' : event.out.event.outgoing = some bridge := hOut
      have hRun : stepIndexedUpperSweep lift hX isLeft s =
          ⟨⟨new, some ⟨s.left, s.right, s.y, some next⟩, true, false, event.steps⟩, cursor.steps + event.steps + 68⟩ := by
        simp only [stepIndexedUpperSweep, hPieces', hTop', ite_eq_left hNext]
        change (prepareIndexedBridgeEvent lift hX next s.stamp isLeft
          (fun i => isLeft i && decide (value ((bridgeLine (lift s.left) (lift s.right)).eval next, next) (lift i) =
            value ((bridgeLine (lift s.left) (lift s.right)).eval next, next) (lift s.left)))
          (fun i => !isLeft i && decide (value ((bridgeLine (lift s.left) (lift s.right)).eval next, next) (lift i) =
            value ((bridgeLine (lift s.left) (lift s.right)).eval next, next) (lift s.right)))
          (advanceIndexedBridge s.rows s.y (bridgeLine (lift s.left) (lift s.right)) s.left s.right).out.rows
          s.contacts s.marks s.left s.right).out.event.outgoing = some bridge at hOut'
        rw [hOut'] <;> rfl
      refine ⟨⟨s.left, s.right, s.y, some next⟩, ?_⟩
      rw [hRun]
      refine ⟨rfl, hs.left_mem, hs.right_mem, ?_, Or.inr ⟨rfl, hInvariant⟩, ?_⟩
      · intro y hy
        exact hSupport y hy.1 (by rw [hTop']; exact hy.2)
      · change cursor.steps + event.steps + 12 * indexedBoundaryWork n event.out.cursors ≤
          12 * indexedBoundaryWork n s.rows + 624 * indexedEventVolume lift L R s.left s.right (some next) + 684 at hWork
        change cursor.steps + event.steps + 68 + 12 * indexedBoundaryWork n event.out.cursors ≤
          12 * indexedBoundaryWork n s.rows + 624 * indexedEventVolume lift L R s.left s.right (some next) + 752
        omega

end ConvexLean.AreaEnvelope
