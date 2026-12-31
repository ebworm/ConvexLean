import ConvexLean.AreaIndexedBoundaryContacts
import ConvexLean.AreaBoundaryHit

/-! The merge reads a bridge's two current pieces without discarding the
predecessors needed to recover contacts at the next ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure IndexedBridgeStop (n : Nat) where
  rows : Array (BoundaryCursorData (Fin n))
  pieces : Option (BoundaryPiece (Fin n) × BoundaryPiece (Fin n))
  top : Option ℝ

private def finishIndexedStop {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (line : AffineLine) :
    Option (BoundaryPiece (Fin n)) → Option (BoundaryPiece (Fin n)) → Counted (IndexedBridgeStop n)
  | some a, some b =>
    let endY := bridgeNextEvent a b line
    ⟨⟨rows, some (a, b), endY.out⟩, endY.steps + 24⟩
  | _, _ => ⟨⟨rows, none, none⟩, 24⟩

def advanceIndexedBridge {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (y : ℝ) (line : AffineLine)
    (left right : Fin n) : Counted (IndexedBridgeStop n) :=
  let a := seekBoundaryContacts rows y (fun _ => false) left
  let b := seekBoundaryContacts a.out.1 y (fun _ => false) right
  let west := b.out.1.getD left.val (emptyBoundaryCursor _)
  let east := b.out.1.getD right.val (emptyBoundaryCursor _)
  let step := finishIndexedStop b.out.1 line west.remaining.head? east.remaining.head?
  ⟨step.out, a.steps + b.steps + step.steps⟩

private theorem finishIndexedStop_work {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (line : AffineLine)
    (west east : Option (BoundaryPiece (Fin n))) :
    let result := finishIndexedStop rows line west east
    result.out.rows = rows ∧ result.steps ≤ 136 := by
  cases west <;> cases east <;> simp [finishIndexedStop, bridgeNextEvent, BoundaryPiece.bridgeExit]

theorem advanceIndexedBridge_work {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    (y : ℝ) (line : AffineLine) (left right : Fin n) :
    let result := advanceIndexedBridge rows y line left right
    result.out.rows.size = n ∧ result.steps + 12 * indexedBoundaryWork n result.out.rows ≤
      12 * indexedBoundaryWork n rows + 432 := by
  let a := seekBoundaryContacts rows y (fun _ => false) left
  let b := seekBoundaryContacts a.out.1 y (fun _ => false) right
  let west := b.out.1.getD left.val (emptyBoundaryCursor _)
  let east := b.out.1.getD right.val (emptyBoundaryCursor _)
  let step := finishIndexedStop b.out.1 line west.remaining.head? east.remaining.head?
  have hA : a.out.1.size = n := (seekBoundaryContacts_lookup rows hSize y _ left left).1
  have hB : b.out.1.size = n := (seekBoundaryContacts_lookup a.out.1 hA y _ right right).1
  have hBefore := seekBoundaryContacts_work rows hSize y (fun _ => false) left
  have hAfter := seekBoundaryContacts_work a.out.1 hA y (fun _ => false) right
  change a.steps + 12 * indexedBoundaryWork n a.out.1 = _ at hBefore
  change b.steps + 12 * indexedBoundaryWork n b.out.1 = _ at hAfter
  obtain ⟨hRows, hSteps⟩ := finishIndexedStop_work b.out.1 line west.remaining.head? east.remaining.head?
  change step.out.rows = b.out.1 at hRows
  change step.steps ≤ 136 at hSteps
  change step.out.rows.size = n ∧ a.steps + b.steps + step.steps + 12 * indexedBoundaryWork n step.out.rows ≤ _
  rw [hRows]
  exact ⟨hB, by omega⟩

theorem advanceIndexedBridge_future {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n)
    {y later : ℝ} (hTime : y ≤ later) (line : AffineLine) (left right i : Fin n) (eligible : Fin n → Bool) :
    boundaryContactRow (advanceIndexedBridge rows y line left right).out.rows later eligible i =
      boundaryContactRow rows later eligible i := by
  let a := seekBoundaryContacts rows y (fun _ => false) left
  let b := seekBoundaryContacts a.out.1 y (fun _ => false) right
  let west := b.out.1.getD left.val (emptyBoundaryCursor _)
  let east := b.out.1.getD right.val (emptyBoundaryCursor _)
  have hA : a.out.1.size = n := (seekBoundaryContacts_lookup rows hSize y _ left left).1
  have hRows := (finishIndexedStop_work b.out.1 line west.remaining.head? east.remaining.head?).1
  change boundaryContactRow (finishIndexedStop b.out.1 line west.remaining.head? east.remaining.head?).out.rows later eligible i = _
  rw [hRows]
  exact (seekBoundaryContacts_future a.out.1 hA hTime (fun _ => false) eligible right i).trans
    (seekBoundaryContacts_future rows hSize hTime (fun _ => false) eligible left i)

private theorem finishIndexedStop_correct {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (line : AffineLine)
    (west east : Option (BoundaryPiece (Fin n))) {a b : BoundaryPiece (Fin n)}
    (h : (finishIndexedStop rows line west east).out.pieces = some (a, b)) :
    (finishIndexedStop rows line west east).out.top = (bridgeNextEvent a b line).out := by
  cases west <;> cases east <;> simp only [finishIndexedStop, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
  rw [h.1, h.2]

theorem advanceIndexedBridge_event {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (start : ℝ)
    (line : AffineLine) (left right : Fin n) {a b : BoundaryPiece (Fin n)}
    (hPieces : (advanceIndexedBridge rows start line left right).out.pieces = some (a, b))
    (hA : a.allows start (line.eval start)) (hB : b.allows start (line.eval start)) {y : ℝ} (hy : start ≤ y) :
    WithinEnd (advanceIndexedBridge rows start line left right).out.top y ↔
      a.allows y (line.eval y) ∧ b.allows y (line.eval y) := by
  let p := seekBoundaryContacts rows start (fun _ => false) left
  let q := seekBoundaryContacts p.out.1 start (fun _ => false) right
  let west := q.out.1.getD left.val (emptyBoundaryCursor _)
  let east := q.out.1.getD right.val (emptyBoundaryCursor _)
  change (finishIndexedStop q.out.1 line west.remaining.head? east.remaining.head?).out.pieces = some (a, b) at hPieces
  change WithinEnd (finishIndexedStop q.out.1 line west.remaining.head? east.remaining.head?).out.top y ↔ _
  rw [finishIndexedStop_correct _ _ _ _ hPieces]
  exact (bridgeNextEvent_verified a b line hA hB).1 y hy

end ConvexLean.AreaEnvelope
