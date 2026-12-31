import ConvexLean.AreaIndexedBridgeStop
import ConvexLean.AreaBoundaryDirectory

/-! A bridge valid immediately to the right of the current ordinate
cannot stop there. Its computed stop preserves exact support up to and
including that ordinate. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private def endRoom (y : ℝ) : Option ℝ → ℝ
  | none => 1
  | some top => top - y

private theorem endRoom_pos {V : Type*} (p : BoundaryPiece V) (y : ℝ) (h : p.passed y = false) :
    0 < endRoom y p.endsAt := by
  cases he : p.endsAt with
  | none => simp [endRoom]
  | some top =>
    have hTop : ¬ top ≤ y := by simpa [BoundaryPiece.passed, he] using h
    exact sub_pos.mpr (lt_of_not_ge hTop)

private theorem endRoom_valid (y t : ℝ) (top : Option ℝ) (h : t ≤ endRoom y top) :
    WithinEnd top (y + t) := by
  cases top with
  | none => trivial
  | some top =>
    change t ≤ top - y at h
    change y + t ≤ top
    linarith only [h]

theorem indexedBridgeStop_forward {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (rows : Array (BoundaryCursorData (Fin n)))
    (start : ℝ) (L R : Finset (Fin n)) (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r)
    (left right : Fin n) (hL : left ∈ L) (hR : right ∈ R)
    (a b : BoundaryPiece (Fin n)) (hAStart : a.passed start = false) (hBStart : b.passed start = false)
    (hPieces : (advanceIndexedBridge rows start (bridgeLine (lift left) (lift right)) left right).out.pieces = some (a, b))
    (hA : ∀ y, start ≤ y → WithinEnd a.endsAt y → BoundarySlice lift (lift '' (L : Set (Fin n))) left a y)
    (hB : ∀ y, start ≤ y → WithinEnd b.endsAt y → BoundarySlice lift (lift '' (R : Set (Fin n))) right b y)
    (hNear : ∃ δ > 0, ∀ y ∈ Set.Ico start (start + δ),
      ∀ i ∈ L ∪ R, value ((bridgeLine (lift left) (lift right)).eval y, y) (lift i) ≤
        value ((bridgeLine (lift left) (lift right)).eval y, y) (lift left)) :
    let stop := (advanceIndexedBridge rows start (bridgeLine (lift left) (lift right)) left right).out.top
    (∀ y, stop = some y → start < y) ∧
      ∀ y, start ≤ y → WithinEnd stop y → ∀ i ∈ L ∪ R,
        value ((bridgeLine (lift left) (lift right)).eval y, y) (lift i) ≤
          value ((bridgeLine (lift left) (lift right)).eval y, y) (lift left) := by
  let line := bridgeLine (lift left) (lift right)
  let stop := (advanceIndexedBridge rows start line left right).out.top
  obtain ⟨δ, hδ, hSupport⟩ := hNear
  have hPosA := endRoom_pos a start hAStart
  have hPosB := endRoom_pos b start hBStart
  have hTie (y : ℝ) := bridgeLine_tie (lift left) (lift right) (hX (hSep _ hL _ hR)).ne y
  have hReadA (y : ℝ) (hy : y ∈ Set.Ico start (start + δ)) (hEnd : WithinEnd a.endsAt y) :
      a.allows y (line.eval y) := by
    apply ((hA y hy.1 hEnd).exactAt _).mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hSupport y hy i (Finset.mem_union_left _ hi)
  have hReadB (y : ℝ) (hy : y ∈ Set.Ico start (start + δ)) (hEnd : WithinEnd b.endsAt y) :
      b.allows y (line.eval y) := by
    apply ((hB y hy.1 hEnd).exactAt _).mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (hSupport y hy i (Finset.mem_union_right _ hi)).trans_eq (hTie y)
  have hInitialA := hReadA start ⟨le_rfl, by linarith only [hδ]⟩
    (by simpa using endRoom_valid start 0 a.endsAt hPosA.le)
  have hInitialB := hReadB start ⟨le_rfl, by linarith only [hδ]⟩
    (by simpa using endRoom_valid start 0 b.endsAt hPosB.le)
  have hStop {y : ℝ} (hy : start ≤ y) : WithinEnd stop y ↔
      a.allows y (line.eval y) ∧ b.allows y (line.eval y) :=
    advanceIndexedBridge_event rows start line left right hPieces hInitialA hInitialB hy
  constructor
  · intro y hy
    let t := min δ (min (endRoom start a.endsAt) (endRoom start b.endsAt)) / 2
    have hPos := lt_min hδ (lt_min hPosA hPosB)
    have ht : 0 < t := half_pos hPos
    have hlt : t < min δ (min (endRoom start a.endsAt) (endRoom start b.endsAt)) := half_lt_self hPos
    have hBounds := lt_min_iff.mp hlt
    have hRooms := lt_min_iff.mp hBounds.2
    have hY : start + t ∈ Set.Ico start (start + δ) :=
      ⟨le_add_of_nonneg_right ht.le, by linarith only [hBounds.1]⟩
    have hWithin := (hStop hY.1).mpr ⟨hReadA _ hY (endRoom_valid _ _ _ hRooms.1.le),
      hReadB _ hY (endRoom_valid _ _ _ hRooms.2.le)⟩
    change stop = some y at hy
    rw [hy] at hWithin
    exact (lt_add_of_pos_right _ ht).trans_le hWithin
  · intro y hy hWithin i hi
    obtain ⟨hAllowsA, hAllowsB⟩ := (hStop hy).mp hWithin
    rcases Finset.mem_union.mp hi with hi | hi
    · exact ((hA y hy hAllowsA.1).exactAt _).mp hAllowsA (lift i) ⟨i, hi, rfl⟩
    · exact (((hB y hy hAllowsB.1).exactAt _).mp hAllowsB (lift i) ⟨i, hi, rfl⟩).trans_eq (hTie y).symm

end ConvexLean.AreaEnvelope
