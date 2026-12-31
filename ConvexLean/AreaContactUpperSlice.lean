import ConvexLean.AreaQuietUpperSlice
import ConvexLean.AreaUpperMarkerGeometry

/-! When a site stays on the bridge, its cross-child boundary is the
same affine line throughout the interval, including tied ordinates. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

theorem classifySeamLeft_hits {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ)
    (h : p.strictAllows y (line.eval y)) :
    (classifySeamLeft p other line y).out = some (seamLeftBoundary p other line).out := by
  have hWest : p.westAllows y (line.eval y) := by
    cases hw : p.west with
    | none => simp [BoundaryPiece.westAllows, hw]
    | some w => simpa only [BoundaryPiece.westAllows, hw] using (h.2.1 w hw).le
  have hEast : p.east.any (fun bound => decide (bound.line.eval y ≤ line.eval y)) = false := by
    cases he : p.east with
    | none => rfl
    | some e => simp [(h.2.2 e he).not_ge]
  simp [classifySeamLeft, hWest, hEast]

theorem classifySeamRight_hits {V : Type*} (p : BoundaryPiece V) (other : V) (line : AffineLine) (y : ℝ)
    (h : p.strictAllows y (line.eval y)) :
    (classifySeamRight p other line y).out = some (seamRightBoundary p other line).out := by
  have hEast : p.eastAllows y (line.eval y) := by
    cases he : p.east with
    | none => simp [BoundaryPiece.eastAllows, he]
    | some e => simpa only [BoundaryPiece.eastAllows, he] using (h.2.2 e he).le
  have hWest : p.west.any (fun bound => decide (line.eval y ≤ bound.line.eval y)) = false := by
    cases hw : p.west with
    | none => rfl
    | some w => simp [(h.2.1 w hw).not_ge]
  simp [classifySeamRight, hEast, hWest]

theorem contactLeftSlice_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (left right : Fin n) (hl : left ∈ L) (hr : right ∈ R)
    (p : BoundaryPiece (Fin n)) (span : Set ℝ)
    (hChild : ∀ y ∈ span, BoundarySlice lift (lift '' (L : Set (Fin n))) left p y)
    (hOther : ∀ y ∈ span, ∃ rp, BoundarySlice lift (lift '' (R : Set (Fin n))) right rp y)
    (hSeam : ∀ y ∈ span, upperPairAt lift (L ∪ R) left right y) :
    let line := bridgeLine (lift left) (lift right)
    ∀ y ∈ span, BoundarySlice lift (lift '' (↑(L ∪ R) : Set (Fin n))) left (seamLeftBoundary p right line).out y := by
  dsimp only
  intro y hy
  obtain ⟨rp, hRight⟩ := hOther y hy
  exact (seamBoundaries_correct lift hX y L R hSep left right hl hr p rp (hChild y hy) hRight (hSeam y hy)).1

theorem contactRightSlice_exact {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (left right : Fin n) (hl : left ∈ L) (hr : right ∈ R)
    (p : BoundaryPiece (Fin n)) (span : Set ℝ)
    (hChild : ∀ y ∈ span, BoundarySlice lift (lift '' (R : Set (Fin n))) right p y)
    (hOther : ∀ y ∈ span, ∃ lp, BoundarySlice lift (lift '' (L : Set (Fin n))) left lp y)
    (hSeam : ∀ y ∈ span, upperPairAt lift (L ∪ R) left right y) :
    let line := bridgeLine (lift left) (lift right)
    ∀ y ∈ span, BoundarySlice lift (lift '' (↑(L ∪ R) : Set (Fin n))) right (seamRightBoundary p left line).out y := by
  dsimp only
  intro y hy
  obtain ⟨lp, hLeft⟩ := hOther y hy
  exact (seamBoundaries_correct lift hX y L R hSep left right hl hr lp p hLeft (hChild y hy) (hSeam y hy)).2

end ConvexLean.AreaEnvelope
