import ConvexLean.AreaClosedBoundaryStep
import ConvexLean.AreaOutgoingBridgeSupport
import ConvexLean.AreaIndexedUpperSweep

/-! The actual event at a finite stop preserves the cursor state and
computes a bridge valid on the next interval. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def upperPairAt {n : Nat} (lift : Fin n → Lift) (sites : Finset (Fin n)) (left right : Fin n) (y : ℝ) : Prop :=
  ∀ i ∈ sites, value ((bridgeLine (lift left) (lift right)).eval y, y) (lift i) ≤
    value ((bridgeLine (lift left) (lift right)).eval y, y) (lift left)

structure IndexedUpperInvariant {n : Nat} (lift : Fin n → Lift) (L R : Finset (Fin n))
    (original : Array (BoundaryCursorData (Fin n))) (s : IndexedUpperSweepState n) : Prop where
  rowsSize : s.rows.size = n
  contactsSize : s.contacts.size = n
  marksSize : s.marks.size = n
  fresh : ∀ i : Fin n, s.marks.getD i.val 0 < s.stamp
  left_mem : s.left ∈ L
  right_mem : s.right ∈ R
  tracks : ∀ y, s.y ≤ y → ∀ i, boundaryCursorAt s.rows y i = boundaryCursorAt original y i
  near_support : ∃ δ > 0, ∀ y ∈ Set.Ico s.y (s.y + δ), upperPairAt lift (L ∪ R) s.left s.right y

def indexedEventVolume {n : Nat} (lift : Fin n → Lift) (L R : Finset (Fin n))
    (left right : Fin n) (stop : Option ℝ) : Nat :=
  match stop with
  | none => 0
  | some y =>
    let q : Point := ((bridgeLine (lift left) (lift right)).eval y, y)
    (L.filter (fun i => value q (lift i) = value q (lift left))).card +
      (R.filter (fun i => value q (lift i) = value q (lift right))).card

set_option maxHeartbeats 700000 in
theorem indexedUpperFiniteEvent_verified {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (original : Array (BoundaryCursorData (Fin n)))
    (s : IndexedUpperSweepState n) (sites : List (Fin n)) (L R : Finset (Fin n))
    (hPartition : L ∪ R = Finset.univ) (hSet : sites.toFinset = L ∪ R)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hSelect : ∀ i, isLeft i = true ↔ i ∈ L)
    (hLeft : ClosedUpperBoundaryDirectory lift L original) (hRight : ClosedUpperBoundaryDirectory lift R original)
    (hExtremeL : lift '' (L : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (L : Set (Fin n)))).extremePoints ℝ)
    (hExtremeR : lift '' (R : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (R : Set (Fin n)))).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (hs : IndexedUpperInvariant lift L R original s) (next : ℝ) (hNext : s.y ≤ next)
    (hAt : upperPairAt lift (L ∪ R) s.left s.right next) :
    let line := bridgeLine (lift s.left) (lift s.right)
    let cursor := advanceIndexedBridge s.rows s.y line s.left s.right
    let q : Point := (line.eval next, next)
    let event := prepareIndexedBridgeEvent lift hX next s.stamp isLeft (leftBridgeEligible lift isLeft q s.left)
      (rightBridgeEligible lift isLeft q s.right) cursor.out.rows s.contacts s.marks s.left s.right
    (∃ b, event.out.event.outgoing = some b ∧ IndexedUpperInvariant lift L R original
      ⟨event.out.cursors, event.out.contacts, event.out.event.marks, s.stamp + 4, next, b.left, b.right⟩) ∧
    cursor.steps + event.steps + 12 * indexedBoundaryWork n event.out.cursors ≤ 12 * indexedBoundaryWork n s.rows +
      624 * indexedEventVolume lift L R s.left s.right (some next) + 684 := by
  let line := bridgeLine (lift s.left) (lift s.right)
  let cursor := advanceIndexedBridge s.rows s.y line s.left s.right
  let q : Point := (line.eval next, next)
  let event := prepareIndexedBridgeEvent lift hX next s.stamp isLeft (leftBridgeEligible lift isLeft q s.left)
    (rightBridgeEligible lift isLeft q s.right) cursor.out.rows s.contacts s.marks s.left s.right
  obtain ⟨hRowsSize, hCursorWork⟩ := advanceIndexedBridge_work s.rows hs.rowsSize s.y line s.left s.right
  change cursor.steps + 12 * indexedBoundaryWork n cursor.out.rows ≤ 12 * indexedBoundaryWork n s.rows + 432 at hCursorWork
  have hTrack (y : ℝ) (hy : s.y ≤ y) (i : Fin n) : boundaryCursorAt cursor.out.rows y i = boundaryCursorAt original y i :=
    (advanceIndexedBridge_cursorAt s.rows hs.rowsSize hy line s.left s.right i).trans (hs.tracks y hy i)
  have hTie : value q (lift s.left) = value q (lift s.right) :=
    bridgeLine_tie _ _ (hX (hSep _ hs.left_mem _ hs.right_mem)).ne next
  have hContact (eligible : Fin n → Bool) (i : Fin n) :
      boundaryContactRow cursor.out.rows next eligible i = boundaryContactRow original next eligible i := by
    change (collectBoundaryLabels (boundaryCursorAt cursor.out.rows next i) eligible i).out =
      (collectBoundaryLabels (boundaryCursorAt original next i) eligible i).out
    rw [hTrack next hNext i]
  obtain ⟨hOutgoing, hValid, hNextRows, hNextContacts, hNextMarks, hNextStamp, hWork, hSitesL, hSitesR, hFuture⟩ :=
    prepareIndexedBridgeEvent_fromDirectory lift hX isLeft q L R hPartition hSep hSelect s.left s.right
      hs.left_mem hs.right_mem (fun i hi => hAt i (Finset.mem_union_left _ hi))
      (fun i hi => (hAt i (Finset.mem_union_right _ hi)).trans_eq hTie) hExtremeL hExtremeR hTurn
      original cursor.out.rows hLeft.toUpperBoundaryDirectory hRight.toUpperBoundaryDirectory hRowsSize hContact
      s.contacts hs.contactsSize s.stamp s.marks hs.marksSize hs.fresh
  change event.out.event.outgoing.isSome = true at hOutgoing
  change event.steps + 12 * indexedBoundaryWork n event.out.cursors ≤ 12 * indexedBoundaryWork n cursor.out.rows +
    624 * indexedEventVolume lift L R s.left s.right (some next) + 252 at hWork
  refine ⟨?_, ?_⟩
  · cases hOut : event.out.event.outgoing with
    | none => simp [hOut] at hOutgoing
    | some bridge =>
      change SpatialBridge.Valid (bridgeDerivativeLift ∘ lift) 1 (event.out.event.leftSites ++ event.out.event.rightSites)
        _ _ event.out.event.outgoing at hValid
      rw [hOut] at hValid
      have hOld : SpatialBridge.Valid lift next sites L R (some ⟨s.left, s.right, q.1⟩) :=
        ⟨hs.left_mem, hs.right_mem, hTie, fun i hi => hAt i (hSet ▸ List.mem_toFinset.mpr hi)⟩
      have hFace : (event.out.event.leftSites ++ event.out.event.rightSites).toFinset =
          (L.filter (fun i => value q (lift i) = value q (lift s.left))) ∪
            (R.filter (fun i => value q (lift i) = value q (lift s.right))) := by
        rw [List.toFinset_append]
        exact congrArg₂ (· ∪ ·) hSitesL hSitesR
      obtain ⟨δ, hδ, hAtNext⟩ := outgoingBridge_support_interval lift hX next sites L R hSet hSep
        ⟨s.left, s.right, q.1⟩ bridge hOld _ hFace hValid
      refine ⟨bridge, rfl, hNextRows, hNextContacts, hNextMarks, hNextStamp,
        (Finset.mem_filter.mp hValid.1).1, (Finset.mem_filter.mp hValid.2.1).1, ?_, δ, hδ, ?_⟩
      · intro y hy i
        exact (hFuture y hy (fun _ => false) i).2.trans (hTrack y (hNext.trans hy) i)
      · intro y hy i hi
        exact (hAtNext y hy).2.2.2 i (List.mem_toFinset.mp (hSet.symm ▸ hi))
  · change cursor.steps + event.steps + 12 * indexedBoundaryWork n event.out.cursors ≤ _
    omega

end ConvexLean.AreaEnvelope
