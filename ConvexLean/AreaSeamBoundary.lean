import ConvexLean.AreaSeamWitness

/-! On an active seam interval, each contact keeps the outward bound of
its child cell. The other bound is the affine seam and carries the
opposite child contact's exact label. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def seamLeftBoundary {V : Type*} (left : BoundaryPiece V) (right : V) (line : AffineLine) :
    Counted (BoundaryPiece V) :=
  ⟨{left with east := some ⟨line, right⟩}, 12⟩

def seamRightBoundary {V : Type*} (right : BoundaryPiece V) (left : V) (line : AffineLine) :
    Counted (BoundaryPiece V) :=
  ⟨{right with west := some ⟨line, left⟩}, 12⟩

private theorem seamLeftBoundary_allows {V : Type*} (piece : BoundaryPiece V) (right : V)
    (line : AffineLine) (y x : ℝ) (hAt : piece.allows y (line.eval y)) :
    (seamLeftBoundary piece right line).out.allows y x ↔ piece.allows y x ∧ x ≤ line.eval y := by
  change WithinEnd piece.endsAt y ∧ piece.westAllows y x ∧ x ≤ line.eval y ↔ _
  constructor
  · rintro ⟨hEnd, hWest, hX⟩
    have hEast : piece.eastAllows y x := by
      cases he : piece.east with
      | none => simp [BoundaryPiece.eastAllows, he]
      | some old =>
        have h := hAt.2.2
        simp only [BoundaryPiece.eastAllows, he] at h ⊢
        exact hX.trans h
    exact ⟨⟨hEnd, hWest, hEast⟩, hX⟩
  · rintro ⟨⟨hEnd, hWest, _⟩, hX⟩
    exact ⟨hEnd, hWest, hX⟩

private theorem seamRightBoundary_allows {V : Type*} (piece : BoundaryPiece V) (left : V)
    (line : AffineLine) (y x : ℝ) (hAt : piece.allows y (line.eval y)) :
    (seamRightBoundary piece left line).out.allows y x ↔ piece.allows y x ∧ line.eval y ≤ x := by
  change WithinEnd piece.endsAt y ∧ line.eval y ≤ x ∧ piece.eastAllows y x ↔ _
  constructor
  · rintro ⟨hEnd, hX, hEast⟩
    have hWest : piece.westAllows y x := by
      cases hw : piece.west with
      | none => simp [BoundaryPiece.westAllows, hw]
      | some old =>
        have h := hAt.2.1
        simp only [BoundaryPiece.westAllows, hw] at h ⊢
        exact h.trans hX
    exact ⟨⟨hEnd, hWest, hEast⟩, hX⟩
  · rintro ⟨⟨hEnd, _, hEast⟩, hX⟩
    exact ⟨hEnd, hX, hEast⟩

theorem seamBoundaries_correct {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (left right : Fin n) (hL : left ∈ L) (hR : right ∈ R) (lp rp : BoundaryPiece (Fin n))
    (hLeft : BoundarySlice lift (lift '' (L : Set (Fin n))) left lp y)
    (hRight : BoundarySlice lift (lift '' (R : Set (Fin n))) right rp y)
    (hMax : ∀ i ∈ L ∪ R, value ((bridgeLine (lift left) (lift right)).eval y, y) (lift i) ≤
      value ((bridgeLine (lift left) (lift right)).eval y, y) (lift left)) :
    let line := bridgeLine (lift left) (lift right)
    let S := lift '' (↑(L ∪ R) : Set (Fin n))
    BoundarySlice lift S left (seamLeftBoundary lp right line).out y ∧
      BoundarySlice lift S right (seamRightBoundary rp left line).out y := by
  let line := bridgeLine (lift left) (lift right)
  let S := lift '' (↑(L ∪ R) : Set (Fin n))
  let b : SpatialBridge (Fin n) := ⟨left, right, line.eval y⟩
  have hNe := (hSep left hL right hR).ne
  have hTie := bridgeLine_tie (lift left) (lift right) (hX (hSep left hL right hR)).ne y
  have hLAt : lp.allows y (line.eval y) := (hLeft.exactAt _).mpr (by
    rintro _ ⟨i, hi, rfl⟩
    exact hMax i (Finset.mem_union_left _ hi))
  have hRAt : rp.allows y (line.eval y) := (hRight.exactAt _).mpr (by
    rintro _ ⟨i, hi, rfl⟩
    exact (hMax i (Finset.mem_union_right _ hi)).trans_eq hTie)
  have hImage (block : Finset (Fin n)) (owner : Fin n) (x : ℝ) :
      (∀ z ∈ lift '' (block : Set (Fin n)), value (x, y) z ≤ value (x, y) (lift owner)) ↔
        ∀ i ∈ block, value (x, y) (lift i) ≤ value (x, y) (lift owner) := by
    constructor
    · exact fun h i hi => h _ ⟨i, hi, rfl⟩
    · rintro h _ ⟨i, hi, rfl⟩
      exact h i hi
  have hLeftSubset : lift '' (L : Set (Fin n)) ⊆ S := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_union_left _ hi, rfl⟩
  have hRightSubset : lift '' (R : Set (Fin n)) ⊆ S := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_union_right _ hi, rfl⟩
  change BoundarySlice lift S left (seamLeftBoundary lp right line).out y ∧
    BoundarySlice lift S right (seamRightBoundary rp left line).out y
  constructor
  · refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [seamLeftBoundary_allows lp right line y x hLAt, hLeft.exactAt, hImage, hImage]
      exact (and_comm ..).trans (mergedOptimum_left_at lift hX y L R hSep b hL hR hTie hMax left hL x).symm
    · intro bound hb
      obtain ⟨hn, hi, ht⟩ := hLeft.westLabel bound hb
      exact ⟨hn, hLeftSubset hi, ht⟩
    · intro bound hb
      change some (⟨line, right⟩ : BoundaryLimit (Fin n)) = some bound at hb
      cases Option.some.inj hb
      exact ⟨hNe.symm, ⟨right, Finset.mem_union_right _ hR, rfl⟩, hTie.symm⟩
  · refine ⟨fun x => ?_, ?_, ?_⟩
    · rw [seamRightBoundary_allows rp left line y x hRAt, hRight.exactAt, hImage, hImage]
      exact (and_comm ..).trans (mergedOptimum_right_at lift hX y L R hSep b hL hR hTie hMax right hR x).symm
    · intro bound hb
      change some (⟨line, left⟩ : BoundaryLimit (Fin n)) = some bound at hb
      cases Option.some.inj hb
      exact ⟨hNe, ⟨left, Finset.mem_union_left _ hL, rfl⟩, hTie⟩
    · intro bound hb
      obtain ⟨hn, hi, ht⟩ := hRight.eastLabel bound hb
      exact ⟨hn, hRightSubset hi, ht⟩

end ConvexLean.AreaEnvelope
