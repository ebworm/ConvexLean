import ConvexLean.AreaBoundaryHit
import ConvexLean.AreaSpatialBridge

/-! At a bridge ordinate, union optimizers are precisely the appropriate
child optimizers cut by the bridge abscissa. The horizontal boundary clip
computes the resulting bound and retains its edge label. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

theorem mergedOptimum_left_at {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : SpatialBridge (Fin n)) (hL : bridge.left ∈ L) (hR : bridge.right ∈ R)
    (hTie : value (bridge.abscissa, y) (lift bridge.left) = value (bridge.abscissa, y) (lift bridge.right))
    (hMax : ∀ w ∈ L ∪ R, value (bridge.abscissa, y) (lift w) ≤ value (bridge.abscissa, y) (lift bridge.left))
    (site : Fin n) (hSite : site ∈ L) (x : ℝ) :
    (∀ w ∈ L ∪ R, value (x, y) (lift w) ≤ value (x, y) (lift site)) ↔
      x ≤ bridge.abscissa ∧ ∀ w ∈ L, value (x, y) (lift w) ≤ value (x, y) (lift site) := by
  obtain ⟨hLeft, hRight⟩ := spatialBridge_partition lift hX y hSep bridge hL hR hTie hMax
  constructor
  · intro h
    refine ⟨?_, fun w hw => h w (Finset.mem_union_left _ hw)⟩
    by_contra! hx
    exact (hRight x hx site hSite).not_ge (h _ (Finset.mem_union_right _ hR))
  · rintro ⟨hx, hLocal⟩ w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact hLocal w h
    · have hCap : value (x, y) (lift w) ≤ value (x, y) (lift bridge.left) := by
        rcases hx.lt_or_eq with ht | he
        · exact (hLeft x ht w h).le
        · rw [he]
          exact hMax w (Finset.mem_union_right _ h)
      exact hCap.trans (hLocal bridge.left hL)

theorem mergedOptimum_right_at {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (bridge : SpatialBridge (Fin n)) (hL : bridge.left ∈ L) (hR : bridge.right ∈ R)
    (hTie : value (bridge.abscissa, y) (lift bridge.left) = value (bridge.abscissa, y) (lift bridge.right))
    (hMax : ∀ w ∈ L ∪ R, value (bridge.abscissa, y) (lift w) ≤ value (bridge.abscissa, y) (lift bridge.left))
    (site : Fin n) (hSite : site ∈ R) (x : ℝ) :
    (∀ w ∈ L ∪ R, value (x, y) (lift w) ≤ value (x, y) (lift site)) ↔
      bridge.abscissa ≤ x ∧ ∀ w ∈ R, value (x, y) (lift w) ≤ value (x, y) (lift site) := by
  obtain ⟨hLeft, hRight⟩ := spatialBridge_partition lift hX y hSep bridge hL hR hTie hMax
  constructor
  · intro h
    refine ⟨?_, fun w hw => h w (Finset.mem_union_right _ hw)⟩
    by_contra! hx
    exact (hLeft x hx site hSite).not_ge (h _ (Finset.mem_union_left _ hL))
  · rintro ⟨hx, hLocal⟩ w hw
    rcases Finset.mem_union.mp hw with h | h
    · have hCap : value (x, y) (lift w) ≤ value (x, y) (lift bridge.right) := by
        rcases hx.lt_or_eq with ht | he
        · exact (hRight x ht w h).le
        · rw [← he]
          exact (hMax w (Finset.mem_union_left _ h)).trans_eq hTie
      exact hCap.trans (hLocal bridge.right hR)
    · exact hLocal w h

def clipBoundaryEast {V : Type*} (piece : BoundaryPiece V) (bridge : BoundaryLimit V) (y : ℝ) :
    Counted (BoundaryPiece V) :=
  let limit := match piece.east with
    | none => bridge
    | some old => if old.line.eval y ≤ bridge.line.eval y then old else bridge
  ⟨{piece with east := some limit}, 28⟩

def clipBoundaryWest {V : Type*} (piece : BoundaryPiece V) (bridge : BoundaryLimit V) (y : ℝ) :
    Counted (BoundaryPiece V) :=
  let limit := match piece.west with
    | none => bridge
    | some old => if bridge.line.eval y ≤ old.line.eval y then old else bridge
  ⟨{piece with west := some limit}, 28⟩

theorem clipBoundaryEast_allows {V : Type*} (piece : BoundaryPiece V) (bridge : BoundaryLimit V) (y x : ℝ) :
    (clipBoundaryEast piece bridge y).out.allows y x ↔ piece.allows y x ∧ x ≤ bridge.line.eval y := by
  cases h : piece.east with
  | none => simp [clipBoundaryEast, BoundaryPiece.allows, BoundaryPiece.westAllows, BoundaryPiece.eastAllows, h, and_assoc]
  | some old =>
    by_cases ho : old.line.eval y ≤ bridge.line.eval y
    · simp only [clipBoundaryEast, BoundaryPiece.allows, BoundaryPiece.eastAllows, BoundaryPiece.westAllows, h, ite_eq_left ho]
      exact ⟨fun p => ⟨p, p.2.2.trans ho⟩, And.left⟩
    · simp only [clipBoundaryEast, BoundaryPiece.allows, BoundaryPiece.eastAllows, BoundaryPiece.westAllows, h, ite_eq_right ho]
      exact ⟨fun p => ⟨⟨p.1, p.2.1, p.2.2.trans (le_of_not_ge ho)⟩, p.2.2⟩,
        fun p => ⟨p.1.1, p.1.2.1, p.2⟩⟩

theorem clipBoundaryWest_allows {V : Type*} (piece : BoundaryPiece V) (bridge : BoundaryLimit V) (y x : ℝ) :
    (clipBoundaryWest piece bridge y).out.allows y x ↔ piece.allows y x ∧ bridge.line.eval y ≤ x := by
  cases h : piece.west with
  | none => simp [clipBoundaryWest, BoundaryPiece.allows, BoundaryPiece.westAllows, BoundaryPiece.eastAllows, h, and_assoc] <;> tauto
  | some old =>
    by_cases ho : bridge.line.eval y ≤ old.line.eval y
    · simp only [clipBoundaryWest, BoundaryPiece.allows, BoundaryPiece.eastAllows, BoundaryPiece.westAllows, h, ite_eq_left ho]
      exact ⟨fun p => ⟨p, ho.trans p.2.1⟩, And.left⟩
    · simp only [clipBoundaryWest, BoundaryPiece.allows, BoundaryPiece.eastAllows, BoundaryPiece.westAllows, h, ite_eq_right ho]
      exact ⟨fun p => ⟨⟨p.1, (le_of_not_ge ho).trans p.2.1, p.2.2⟩, p.2.1⟩,
        fun p => ⟨p.1.1, p.2, p.1.2.2⟩⟩

end ConvexLean.AreaEnvelope
