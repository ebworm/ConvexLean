import ConvexLean.AreaIndexedBridgeStop
import ConvexLean.AreaIndexedEventSites

/-! Indexed reads preserve the entire future cursor, including the
active slice and its predecessor. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

def boundaryCursorAt {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (y : ℝ) (i : Fin n) :
    BoundaryCursorData (Fin n) :=
  let old := rows.getD i.val (emptyBoundaryCursor _)
  (advanceBoundaryWithPrevious y old.remaining old.previous).out

theorem seekBoundaryContacts_cursorAt {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    {y later : ℝ} (hTime : y ≤ later) (eligible : Fin n → Bool) (site i : Fin n) :
    boundaryCursorAt (seekBoundaryContacts rows y eligible site).out.1 later i = boundaryCursorAt rows later i := by
  have hLookup := (seekBoundaryContacts_lookup rows hSize y eligible site i).2
  unfold boundaryCursorAt
  by_cases he : i = site
  · subst i
    rw [ite_eq_left rfl] at hLookup
    simp only [hLookup]
    rw [advanceBoundaryWithPrevious_compose hTime]
  · rw [ite_eq_right he] at hLookup
    simp only [hLookup]

theorem traverseIndexedFace_cursorAt {n : Nat} {y later : ℝ} (hTime : y ≤ later)
    (stamp : Nat) (eligible : Fin n → Bool) (fuel : Nat) (s : IndexedFaceTraversal n)
    (hSize : s.cursors.size = n) (i : Fin n) :
    boundaryCursorAt (traverseIndexedFace y stamp eligible fuel s).out.cursors later i = boundaryCursorAt s.cursors later i := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases hPending : s.face.pending with
    | nil => simp only [traverseIndexedFace, hPending]
    | cons v pending =>
      let probe := seekBoundaryContacts s.cursors y eligible v
      let visit : FaceTraversal n := ⟨s.face.marks, pending, v :: s.face.covered⟩
      let expanded := collectFaceNeighbors stamp eligible probe.out.2 visit
      let updated : IndexedFaceTraversal n :=
        ⟨probe.out.1, s.contacts.setIfInBounds v.val probe.out.2, expanded.out⟩
      have hProbeSize : updated.cursors.size = n := (seekBoundaryContacts_lookup s.cursors hSize y eligible v v).1
      simp only [traverseIndexedFace, hPending]
      change boundaryCursorAt (traverseIndexedFace y stamp eligible fuel updated).out.cursors later i = _
      exact (ih updated hProbeSize).trans (seekBoundaryContacts_cursorAt s.cursors hSize hTime eligible v i)

theorem prepareIndexedBridgeEvent_cursorAt {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    {y later : ℝ} (hTime : y ≤ later) (stamp : Nat) (isLeft leftEligible rightEligible : Fin n → Bool)
    (cursors : Array (BoundaryCursorData (Fin n))) (contacts : Array (List (Fin n)))
    (marks : Array Nat) (left right : Fin n) (hCursorSize : cursors.size = n)
    (hMarkSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (L : TiedFaceCertificate leftEligible (boundaryContactRow cursors y leftEligible) left) (i : Fin n) :
    boundaryCursorAt (prepareIndexedBridgeEvent lift hX y stamp isLeft leftEligible rightEligible cursors contacts marks
      left right).out.cursors later i = boundaryCursorAt cursors later i := by
  let first := collectIndexedTiedFace y stamp leftEligible cursors contacts marks left
  let firstStart : IndexedFaceTraversal n := ⟨cursors, contacts, ⟨marks.setIfInBounds left.val stamp, [left], []⟩⟩
  let secondStart : IndexedFaceTraversal n := ⟨first.out.cursors, first.out.contacts,
    ⟨first.out.face.marks.setIfInBounds right.val (stamp + 1), [right], []⟩⟩
  obtain ⟨_, _, _, _, hSize, _⟩ := collectIndexedTiedFace_verified y stamp leftEligible
    cursors contacts marks left hCursorSize hMarkSize hFresh L.startValid L.connected
  exact (traverseIndexedFace_cursorAt hTime (stamp + 1) rightEligible n secondStart hSize i).trans
    (traverseIndexedFace_cursorAt hTime stamp leftEligible n firstStart hCursorSize i)

theorem advanceIndexedBridge_reads_with_top {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (y : ℝ) (line : AffineLine) (left right : Fin n) (hDistinct : left ≠ right)
    (a b : BoundaryPiece (Fin n)) (ha : (boundaryCursorAt rows y left).remaining.head? = some a)
    (hb : (boundaryCursorAt rows y right).remaining.head? = some b) :
    (advanceIndexedBridge rows y line left right).out.pieces = some (a, b) ∧
      (advanceIndexedBridge rows y line left right).out.top = (bridgeNextEvent a b line).out := by
  let p := seekBoundaryContacts rows y (fun _ => false) left
  let q := seekBoundaryContacts p.out.1 y (fun _ => false) right
  have hPS := (seekBoundaryContacts_lookup rows hSize y (fun _ => false) left left).1
  have hPL : p.out.1.getD left.val (emptyBoundaryCursor _) = boundaryCursorAt rows y left :=
    (seekBoundaryContacts_lookup rows hSize y (fun _ => false) left left).2.trans (ite_eq_left rfl)
  have hPR : p.out.1.getD right.val (emptyBoundaryCursor _) = rows.getD right.val (emptyBoundaryCursor _) :=
    (seekBoundaryContacts_lookup rows hSize y (fun _ => false) left right).2.trans (ite_eq_right hDistinct.symm)
  have hQL : q.out.1.getD left.val (emptyBoundaryCursor _) = p.out.1.getD left.val (emptyBoundaryCursor _) :=
    (seekBoundaryContacts_lookup p.out.1 hPS y (fun _ => false) right left).2.trans (ite_eq_right hDistinct)
  have hQR : q.out.1.getD right.val (emptyBoundaryCursor _) = boundaryCursorAt rows y right := by
    have h := (seekBoundaryContacts_lookup p.out.1 hPS y (fun _ => false) right right).2
    change q.out.1.getD right.val (emptyBoundaryCursor _) =
      if right = right then (advanceBoundaryWithPrevious y (p.out.1.getD right.val (emptyBoundaryCursor _)).remaining
        (p.out.1.getD right.val (emptyBoundaryCursor _)).previous).out else _ at h
    simpa only [ite_eq_left rfl, ite_true, hPR, boundaryCursorAt] using h
  have hLeft : (q.out.1.getD left.val (emptyBoundaryCursor _)).remaining.head? = some a := by rw [hQL, hPL, ha]
  have hRight : (q.out.1.getD right.val (emptyBoundaryCursor _)).remaining.head? = some b := by rw [hQR, hb]
  dsimp only [p, q] at hLeft hRight
  simp only [advanceIndexedBridge, hLeft, hRight]
  exact ⟨rfl, rfl⟩

theorem advanceIndexedBridge_reads {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (y : ℝ) (line : AffineLine) (left right : Fin n) (hDistinct : left ≠ right)
    (a b : BoundaryPiece (Fin n)) (ha : (boundaryCursorAt rows y left).remaining.head? = some a)
    (hb : (boundaryCursorAt rows y right).remaining.head? = some b) :
    (advanceIndexedBridge rows y line left right).out.pieces = some (a, b) :=
  (advanceIndexedBridge_reads_with_top rows hSize y line left right hDistinct a b ha hb).1

theorem advanceIndexedBridge_cursorAt {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    {y later : ℝ} (hTime : y ≤ later) (line : AffineLine) (left right i : Fin n) :
    boundaryCursorAt (advanceIndexedBridge rows y line left right).out.rows later i = boundaryCursorAt rows later i := by
  let first := seekBoundaryContacts rows y (fun _ => false) left
  let second := seekBoundaryContacts first.out.1 y (fun _ => false) right
  have hFirstSize := (seekBoundaryContacts_lookup rows hSize y (fun _ => false) left left).1
  have hRows : (advanceIndexedBridge rows y line left right).out.rows = second.out.1 := by
    let a := (second.out.1.getD left.val (emptyBoundaryCursor _)).remaining.head?
    let b := (second.out.1.getD right.val (emptyBoundaryCursor _)).remaining.head?
    cases ha : a <;> cases hb : b <;> dsimp only [a, b, second, first] at ha hb <;>
      simp only [advanceIndexedBridge, ha, hb] <;> rfl
  rw [hRows]
  exact (seekBoundaryContacts_cursorAt first.out.1 hFirstSize hTime (fun _ => false) right i).trans
    (seekBoundaryContacts_cursorAt rows hSize hTime (fun _ => false) left i)

end ConvexLean.AreaEnvelope
