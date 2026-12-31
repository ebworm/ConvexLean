import ConvexLean.AreaBoundaryFaceLabel
import ConvexLean.AreaBoundaryPredecessor

/-! Embed local boundary labels into the indices of their parent subproblem. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def BoundaryLimit.relabel {U V : Type*} (rename : U → V) (bound : BoundaryLimit U) : BoundaryLimit V :=
  ⟨bound.line, rename bound.neighbor⟩

def BoundaryPiece.relabel {U V : Type*} (rename : U → V) (piece : BoundaryPiece U) : BoundaryPiece V :=
  ⟨piece.endsAt, piece.west.map (BoundaryLimit.relabel rename), piece.east.map (BoundaryLimit.relabel rename)⟩

def BoundaryCursorData.relabel {U V : Type*} (rename : U → V) (cursor : BoundaryCursorData U) : BoundaryCursorData V :=
  ⟨cursor.previous.map (BoundaryPiece.relabel rename), cursor.remaining.map (BoundaryPiece.relabel rename)⟩

@[simp] theorem BoundaryPiece.relabel_passed {U V : Type*} (rename : U → V) (piece : BoundaryPiece U) (y : ℝ) :
    (piece.relabel rename).passed y = piece.passed y := rfl

@[simp] theorem BoundaryPiece.relabel_allows {U V : Type*} (rename : U → V) (piece : BoundaryPiece U) (y x : ℝ) :
    (piece.relabel rename).allows y x ↔ piece.allows y x := by
  cases hw : piece.west <;> cases he : piece.east <;>
    simp [BoundaryPiece.relabel, BoundaryLimit.relabel, BoundaryPiece.allows, BoundaryPiece.westAllows,
      BoundaryPiece.eastAllows, hw, he]

@[simp] theorem pieceLabels_relabel {U V : Type*} (rename : U → V) (piece : Option (BoundaryPiece U)) :
    pieceLabels (piece.map (BoundaryPiece.relabel rename)) = (pieceLabels piece).map rename := by
  cases piece with
  | none => rfl
  | some piece =>
    cases hw : piece.west <;> cases he : piece.east <;>
      simp [pieceLabels, BoundaryPiece.relabel, BoundaryLimit.relabel, hw, he]

theorem BoundarySlice.relabel {U V : Type*} (rename : U ↪ V) (lift : V → Lift) (sites : Set Lift)
    {owner : U} {piece : BoundaryPiece U} {y : ℝ} (slice : BoundarySlice (lift ∘ rename) sites owner piece y) :
    BoundarySlice lift sites (rename owner) (piece.relabel rename) y := by
  constructor
  · intro x
    exact (piece.relabel_allows rename y x).trans (slice.exactAt x)
  · intro bound hBound
    obtain ⟨old, hOld, rfl⟩ := Option.map_eq_some_iff.mp hBound
    obtain ⟨hne, hSite, hTie⟩ := slice.westLabel old hOld
    exact ⟨fun he => hne (rename.injective he), hSite, hTie⟩
  · intro bound hBound
    obtain ⟨old, hOld, rfl⟩ := Option.map_eq_some_iff.mp hBound
    obtain ⟨hne, hSite, hTie⟩ := slice.eastLabel old hOld
    exact ⟨fun he => hne (rename.injective he), hSite, hTie⟩

theorem advanceBoundary_relabel {U V : Type*} (rename : U → V) (y : ℝ) (pieces : List (BoundaryPiece U)) :
    (advanceBoundary y (pieces.map (BoundaryPiece.relabel rename))).out =
      (advanceBoundary y pieces).out.map (BoundaryPiece.relabel rename) := by
  induction pieces with
  | nil => rfl
  | cons p tail ih =>
    by_cases h : p.passed y = true <;> simp [advanceBoundary, h, ih]

theorem advanceBoundaryWithPrevious_relabel {U V : Type*} (rename : U → V) (y : ℝ)
    (pieces : List (BoundaryPiece U)) (before : Option (BoundaryPiece U)) :
    (advanceBoundaryWithPrevious y (pieces.map (BoundaryPiece.relabel rename))
      (before.map (BoundaryPiece.relabel rename))).out =
      (advanceBoundaryWithPrevious y pieces before).out.relabel rename := by
  induction pieces generalizing before with
  | nil => rfl
  | cons p tail ih =>
    by_cases h : p.passed y = true
    · simpa [advanceBoundaryWithPrevious, BoundaryCursorData.relabel, h] using ih (some p)
    · simp [advanceBoundaryWithPrevious, BoundaryCursorData.relabel, h]

end ConvexLean.AreaEnvelope
