import ConvexLean.AreaBoundaryDirectory
import ConvexLean.AreaIndexedBoundaryReads

/-! Build the exact event certificates from the two original child
directories. The physical scans preserve the right-hand contact rows
while reading the left-hand tied face. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def leftBridgeEligible {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool) (q : Point)
    (left : Fin n) (i : Fin n) : Bool :=
  isLeft i && decide (value q (lift i) = value q (lift left))

def rightBridgeEligible {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool) (q : Point)
    (right : Fin n) (i : Fin n) : Bool :=
  !isLeft i && decide (value q (lift i) = value q (lift right))

private theorem leftBridgeEligible_sites {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (L : Finset (Fin n)) (hSelect : ∀ i, isLeft i = true ↔ i ∈ L) (q : Point) (left : Fin n) (i : Fin n) :
    leftBridgeEligible lift isLeft q left i = true ↔ i ∈ L ∧ value q (lift i) = value q (lift left) := by
  simp [leftBridgeEligible, hSelect]

private theorem rightBridgeEligible_sites {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (L R : Finset (Fin n)) (hPartition : L ∪ R = Finset.univ)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hSelect : ∀ i, isLeft i = true ↔ i ∈ L)
    (q : Point) (right : Fin n) (i : Fin n) :
    rightBridgeEligible lift isLeft q right i = true ↔ i ∈ R ∧ value q (lift i) = value q (lift right) := by
  have hR : i ∉ L ↔ i ∈ R := by
    constructor
    · intro hi
      have hIn : i ∈ L ∪ R := hPartition.symm ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp hIn).resolve_left hi
    · intro hi hLeft
      exact (lt_irrefl i) (hSep i hLeft i hi)
  have hNot : (!isLeft i) = true ↔ i ∉ L := by
    cases h : isLeft i <;> simp [h, ← hSelect i]
  simp only [rightBridgeEligible, Bool.and_eq_true, decide_eq_true_eq, hNot, hR]

set_option maxHeartbeats 500000 in
theorem prepareIndexedBridgeEvent_fromDirectory {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (isLeft : Fin n → Bool) (q : Point)
    (L R : Finset (Fin n)) (hPartition : L ∪ R = Finset.univ)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hSelect : ∀ i, isLeft i = true ↔ i ∈ L)
    (left right : Fin n) (hl : left ∈ L) (hr : right ∈ R)
    (hMaxL : ∀ i ∈ L, value q (lift i) ≤ value q (lift left))
    (hMaxR : ∀ i ∈ R, value q (lift i) ≤ value q (lift right))
    (hExtremeL : lift '' (L : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (L : Set (Fin n)))).extremePoints ℝ)
    (hExtremeR : lift '' (R : Set (Fin n)) ⊆ (convexHull ℝ (lift '' (R : Set (Fin n)))).extremePoints ℝ)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (lift a).1 (lift b).1 (lift c).1 ≠ 0)
    (original cursors : Array (BoundaryCursorData (Fin n)))
    (hOldL : UpperBoundaryDirectory lift L original) (hOldR : UpperBoundaryDirectory lift R original)
    (hCursorSize : cursors.size = n)
    (hTracks : ∀ eligible i, boundaryContactRow cursors q.2 eligible i = boundaryContactRow original q.2 eligible i)
    (contacts : Array (List (Fin n))) (hContacts : contacts.size = n)
    (stamp : Nat) (marks : Array Nat) (hMarks : marks.size = n)
    (hFresh : ∀ i : Fin n, marks.getD i.val 0 < stamp) :
    let leftEligible := leftBridgeEligible lift isLeft q left
    let rightEligible := rightBridgeEligible lift isLeft q right
    let leftFace := L.filter (fun i => value q (lift i) = value q (lift left))
    let rightFace := R.filter (fun i => value q (lift i) = value q (lift right))
    let result := prepareIndexedBridgeEvent lift hX q.2 stamp isLeft leftEligible rightEligible cursors contacts marks left right
    result.out.event.outgoing.isSome = true ∧
      SpatialBridge.Valid (bridgeDerivativeLift ∘ lift) 1 (result.out.event.leftSites ++ result.out.event.rightSites)
        leftFace rightFace result.out.event.outgoing ∧
      result.out.cursors.size = n ∧ result.out.contacts.size = n ∧ result.out.event.marks.size = n ∧
      (∀ v : Fin n, result.out.event.marks.getD v.val 0 < stamp + 4) ∧
      result.steps + 12 * indexedBoundaryWork n result.out.cursors ≤ 12 * indexedBoundaryWork n cursors +
        624 * (leftFace.card + rightFace.card) + 252 ∧
      result.out.event.leftSites.toFinset = leftFace ∧ result.out.event.rightSites.toFinset = rightFace ∧
      ∀ later, q.2 ≤ later → ∀ eligible i,
        boundaryContactRow result.out.cursors later eligible i = boundaryContactRow cursors later eligible i ∧
        boundaryCursorAt result.out.cursors later i = boundaryCursorAt cursors later i := by
  let leftEligible := leftBridgeEligible lift isLeft q left
  let rightEligible := rightBridgeEligible lift isLeft q right
  have hLeft := leftBridgeEligible_sites lift isLeft L hSelect q left
  have hRight := rightBridgeEligible_sites lift isLeft L R hPartition hSep hSelect q right
  let first := collectIndexedTiedFace q.2 stamp leftEligible cursors contacts marks left
  let A := prepareBoundaryFaceCertificate lift hX L original hOldL q left hl hMaxL hExtremeL hTurn
    leftEligible hLeft cursors (hTracks leftEligible)
  have hTrackR (i : Fin n) : boundaryContactRow first.out.cursors q.2 rightEligible i =
      boundaryContactRow original q.2 rightEligible i := by
    let initial : IndexedFaceTraversal n := ⟨cursors, contacts, ⟨marks.setIfInBounds left.val stamp, [left], []⟩⟩
    have h := traverseIndexedFace_future (y := q.2) (later := q.2) le_rfl stamp leftEligible rightEligible n initial hCursorSize i
    change boundaryContactRow first.out.cursors q.2 rightEligible i = _ at h
    exact h.trans (hTracks rightEligible i)
  let B := prepareBoundaryFaceCertificate lift hX R original hOldR q right hr hMaxR hExtremeR hTurn
    rightEligible hRight first.out.cursors hTrackR
  have hASub (i : Fin n) (hi : i ∈ A.face) : i ∈ L := ((hLeft i).mp ((A.sites i).mpr hi)).1
  have hBSub (i : Fin n) (hi : i ∈ B.face) : i ∈ R := ((hRight i).mp ((B.sites i).mpr hi)).1
  have hApart (i : Fin n) (hi : leftEligible i = true) (hj : rightEligible i = true) : False :=
    (lt_irrefl i) (hSep _ ((hLeft i).mp hi).1 _ ((hRight i).mp hj).1)
  have hSide (i : Fin n) (hi : i ∈ A.face ∪ B.face) : isLeft i = true ↔ i ∈ A.face := by
    constructor
    · intro hiLeft
      rcases Finset.mem_union.mp hi with ha | hb
      · exact ha
      · exact ((lt_irrefl i) (hSep _ ((hSelect i).mp hiLeft) _ (hBSub i hb))).elim
    · exact fun h => (hSelect i).mpr (hASub i h)
  have hAFace : A.face = L.filter (fun i => value q (lift i) = value q (lift left)) := by
    ext i
    rw [← A.sites, Finset.mem_filter]
    exact hLeft i
  have hBFace : B.face = R.filter (fun i => value q (lift i) = value q (lift right)) := by
    ext i
    rw [← B.sites, Finset.mem_filter]
    exact hRight i
  obtain ⟨hSome, hValid, hNextRows, hNextContacts, hNextMarks, hNextStamp, hWork⟩ :=
    prepareIndexedBridgeEvent_verified lift hX q.2 stamp isLeft leftEligible rightEligible cursors contacts
    marks left right hCursorSize hContacts hMarks hFresh A B hApart
    (fun a ha b hb => hSep a (hASub a ha) b (hBSub b hb)) hSide
  obtain ⟨hSitesL, hSitesR⟩ := prepareIndexedBridgeEvent_sites lift hX q.2 stamp isLeft leftEligible rightEligible
    cursors contacts marks left right hCursorSize hContacts hMarks hFresh A B hApart
  refine ⟨hSome, by simpa only [hAFace, hBFace] using hValid, hNextRows, hNextContacts, hNextMarks, hNextStamp,
    by simpa only [hAFace, hBFace] using hWork, hSitesL.trans hAFace, hSitesR.trans hBFace, ?_⟩
  intro later hTime eligible i
  exact ⟨prepareIndexedBridgeEvent_future lift hX hTime stamp isLeft leftEligible rightEligible cursors contacts marks
      left right hCursorSize hMarks hFresh A eligible i,
    prepareIndexedBridgeEvent_cursorAt lift hX hTime stamp isLeft leftEligible rightEligible cursors contacts marks
      left right hCursorSize hMarks hFresh A i⟩

end ConvexLean.AreaEnvelope
