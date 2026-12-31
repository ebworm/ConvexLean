import ConvexLean.AreaSeamBoundary
import ConvexLean.AreaIndexedBoundaryReads

/-! Deposit seam pieces into their owner's indexed output row. Each
contact interval uses two constant-size writes. The row preserves the
chronological order of the input intervals. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure SeamRowPiece (n : Nat) where
  owner : Fin n
  start : ℝ
  piece : BoundaryPiece (Fin n)

def seamRowPieces {n : Nat} (lift : Fin n → Lift) (p : BridgeSegment n)
    (a b : BoundaryPiece (Fin n)) : Counted (List (SeamRowPiece n)) :=
  let line := bridgeLine (lift p.left) (lift p.right)
  let left := (seamLeftBoundary a p.right line).out
  let right := (seamRightBoundary b p.left line).out
  ⟨[⟨p.left, p.bottom, {left with endsAt := p.top}⟩,
     ⟨p.right, p.bottom, {right with endsAt := p.top}⟩], 52⟩

def installSeamRowPieces {n : Nat} : List (SeamRowPiece n) → Array (List (SeamRowPiece n)) →
    Counted (Array (List (SeamRowPiece n)))
  | [], rows => ⟨rows, 4⟩
  | p :: tail, rows =>
    let rest := installSeamRowPieces tail rows
    let old := rest.out.getD p.owner.val []
    ⟨rest.out.setIfInBounds p.owner.val (p :: old), rest.steps + 24⟩

theorem installSeamRowPieces_steps {n : Nat} (pieces : List (SeamRowPiece n))
    (rows : Array (List (SeamRowPiece n))) :
    (installSeamRowPieces pieces rows).steps = 24 * pieces.length + 4 := by
  induction pieces with
  | nil => simp [installSeamRowPieces]
  | cons p tail ih =>
    simp only [installSeamRowPieces, ih, List.length_cons, Nat.mul_succ]

theorem installSeamRowPieces_rows {n : Nat} (pieces : List (SeamRowPiece n))
    (rows : Array (List (SeamRowPiece n))) (hSize : rows.size = n) :
    let result := (installSeamRowPieces pieces rows).out
    result.size = n ∧ ∀ i : Fin n, result.getD i.val [] = pieces.filter (fun p => p.owner == i) ++ rows.getD i.val [] := by
  induction pieces with
  | nil => simp [installSeamRowPieces, hSize]
  | cons p tail ih =>
    let rest := (installSeamRowPieces tail rows).out
    obtain ⟨hRestSize, hRest⟩ := ih
    change rest.size = n at hRestSize
    change (rest.setIfInBounds p.owner.val (p :: rest.getD p.owner.val [])).size = n ∧ _
    refine ⟨by simpa using hRestSize, fun i => ?_⟩
    have hi : i.val < rest.size := i.isLt.trans_eq hRestSize.symm
    have hNew : i.val < (rest.setIfInBounds p.owner.val (p :: rest.getD p.owner.val [])).size := by simpa using hi
    change (rest.setIfInBounds p.owner.val (p :: rest.getD p.owner.val [])).getD i.val [] = _
    rw [← Array.getElem_eq_getD (h := hNew)]
    by_cases he : p.owner = i
    · subst i
      rw [Array.getElem_setIfInBounds_self]
      simpa using hRest p.owner
    · have hNe : p.owner.val ≠ i.val := fun h => he (Fin.ext h)
      rw [Array.getElem_setIfInBounds_ne hi hNe]
      have hGet : rest[i.val]'hi = rest.getD i.val [] := Array.getElem_eq_getD []
      rw [hGet]
      simpa [he] using hRest i

def replaySeamRowPieces {n : Nat} (lift : Fin n → Lift) : List (BridgeSegment n) →
    Array (BoundaryCursorData (Fin n)) → Counted (Array (BoundaryCursorData (Fin n)) × List (SeamRowPiece n))
  | [], rows => ⟨(rows, []), 4⟩
  | p :: tail, rows =>
    let read := advanceIndexedBridge rows p.bottom (bridgeLine (lift p.left) (lift p.right)) p.left p.right
    let rest := replaySeamRowPieces lift tail read.out.rows
    match read.out.pieces with
    | none => ⟨rest.out, read.steps + rest.steps + 20⟩
    | some (a, b) =>
      let pieces := seamRowPieces lift p a b
      ⟨(rest.out.1, pieces.out ++ rest.out.2), read.steps + rest.steps + pieces.steps + 20⟩

theorem replaySeamRowPieces_work {n : Nat} (lift : Fin n → Lift) (segments : List (BridgeSegment n))
    (rows : Array (BoundaryCursorData (Fin n))) (hSize : rows.size = n) :
    let result := replaySeamRowPieces lift segments rows
    result.out.1.size = n ∧ result.out.2.length ≤ 2 * segments.length ∧
    result.steps + 12 * indexedBoundaryWork n result.out.1 ≤ 12 * indexedBoundaryWork n rows + 504 * segments.length + 4 := by
  induction segments generalizing rows with
  | nil =>
    simp [replaySeamRowPieces, hSize]
    omega
  | cons p tail ih =>
    let line := bridgeLine (lift p.left) (lift p.right)
    let read := advanceIndexedBridge rows p.bottom line p.left p.right
    let rest := replaySeamRowPieces lift tail read.out.rows
    obtain ⟨hReadSize, hReadWork⟩ := advanceIndexedBridge_work rows hSize p.bottom line p.left p.right
    obtain ⟨hRestSize, hRestLen, hRestWork⟩ := ih read.out.rows hReadSize
    have hReadWork' : read.steps + 12 * indexedBoundaryWork n read.out.rows ≤ 12 * indexedBoundaryWork n rows + 432 := hReadWork
    have hRestLen' : rest.out.2.length ≤ 2 * tail.length := hRestLen
    have hRestWork' : rest.steps + 12 * indexedBoundaryWork n rest.out.1 ≤ 12 * indexedBoundaryWork n read.out.rows + 504 * tail.length + 4 := hRestWork
    cases he : read.out.pieces with
    | none =>
      have he' : (advanceIndexedBridge rows p.bottom (bridgeLine (lift p.left) (lift p.right)) p.left p.right).out.pieces = none := he
      simp only [replaySeamRowPieces, he']
      refine ⟨hRestSize, ?_, ?_⟩
      · change rest.out.2.length ≤ 2 * (p :: tail).length
        simp only [List.length_cons]
        omega
      · change read.steps + rest.steps + 20 + 12 * indexedBoundaryWork n rest.out.1 ≤ _
        simp only [List.length_cons]
        omega
    | some pair =>
      obtain ⟨a, b⟩ := pair
      have he' : (advanceIndexedBridge rows p.bottom (bridgeLine (lift p.left) (lift p.right)) p.left p.right).out.pieces = some (a, b) := he
      simp only [replaySeamRowPieces, he']
      refine ⟨hRestSize, ?_, ?_⟩
      · simp only [List.length_append, seamRowPieces, List.length_cons, List.length_nil]
        change 2 + rest.out.2.length ≤ 2 * (p :: tail).length
        simp only [List.length_cons]
        omega
      · change read.steps + rest.steps + 52 + 20 + 12 * indexedBoundaryWork n rest.out.1 ≤ _
        simp only [List.length_cons]
        omega

end ConvexLean.AreaEnvelope
