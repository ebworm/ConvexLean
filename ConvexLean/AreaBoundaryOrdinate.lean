import ConvexLean.AreaBoundaryStrictSlice

/-! Choose a sample from an open ordinate span on which a linear gap is positive. -/
namespace ConvexLean.AreaEnvelope

noncomputable section

def afterOrdinate (low : Option ℝ) (y : ℝ) : Prop := ∀ b, low = some b → b < y

def atOrAfterOrdinate (low : Option ℝ) (y : ℝ) : Prop := ∀ b, low = some b → b ≤ y

def beforeOrdinate (high : Option ℝ) (y : ℝ) : Prop := ∀ b, high = some b → y < b

private def laterOrdinate : Option ℝ → ℝ → Option ℝ
  | none, b => some b
  | some a, b => some (max a b)

private def midOrdinate : Option ℝ → Option ℝ → Option ℝ
  | none, none => some 0
  | some lo, none => some (lo + 1)
  | none, some hi => some (hi - 1)
  | some lo, some hi => if lo < hi then some ((lo + hi) / 2) else none

private theorem midOrdinate_sound {low high : Option ℝ} {y : ℝ} (h : midOrdinate low high = some y) :
    afterOrdinate low y ∧ beforeOrdinate high y := by
  cases low with
  | none =>
    cases high
    · simp [midOrdinate, afterOrdinate, beforeOrdinate] at h ⊢
    · simp [midOrdinate, afterOrdinate, beforeOrdinate] at h ⊢
      linarith
  | some lo =>
    cases high with
    | none => simp [midOrdinate, afterOrdinate, beforeOrdinate] at h ⊢; linarith
    | some hi =>
      by_cases hOrder : lo < hi
      · simp [midOrdinate, hOrder, afterOrdinate, beforeOrdinate] at h ⊢
        constructor <;> linarith
      · simp [midOrdinate, hOrder] at h

private theorem midOrdinate_complete {low high : Option ℝ} {y : ℝ}
    (hLo : atOrAfterOrdinate low y) (hHi : beforeOrdinate high y) : (midOrdinate low high).isSome = true := by
  cases low with
  | none => cases high <;> rfl
  | some lo =>
    cases high with
    | none => rfl
    | some hi => simp [midOrdinate, (hLo _ rfl).trans_lt (hHi _ rfl)]

def strictGapOrdinate (low high : Option ℝ) (slope height : ℝ) : Option ℝ :=
  if 0 < slope then midOrdinate low (earlierEnd high (some (height / slope)))
  else if slope < 0 then midOrdinate (laterOrdinate low (height / slope)) high
  else if 0 < height then midOrdinate low high else none

theorem strictGapOrdinate_sound {low high : Option ℝ} {slope height y : ℝ}
    (h : strictGapOrdinate low high slope height = some y) :
    afterOrdinate low y ∧ beforeOrdinate high y ∧ slope * y < height := by
  by_cases hp : 0 < slope
  · simp only [strictGapOrdinate, ite_eq_left hp] at h
    obtain ⟨hLo, hHi⟩ := midOrdinate_sound h
    have hHi' : beforeOrdinate high y ∧ y < height / slope := by
      cases high <;> simp [beforeOrdinate, earlierEnd, lt_min_iff] at hHi ⊢ <;> tauto
    exact ⟨hLo, hHi'.1, by simpa only [mul_comm y slope] using (lt_div_iff₀ hp).mp hHi'.2⟩
  by_cases hn : slope < 0
  · simp only [strictGapOrdinate, ite_eq_right hp, ite_eq_left hn] at h
    obtain ⟨hLo, hHi⟩ := midOrdinate_sound h
    have hLo' : afterOrdinate low y ∧ height / slope < y := by
      cases low <;> simp [afterOrdinate, laterOrdinate, max_lt_iff] at hLo ⊢ <;> tauto
    exact ⟨hLo'.1, hHi, by simpa only [mul_comm y slope] using (div_lt_iff_of_neg hn).mp hLo'.2⟩
  have hz : slope = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  by_cases hy : 0 < height
  · have hMid : midOrdinate low high = some y := by simpa [strictGapOrdinate, hp, hn, hy] using h
    exact ⟨(midOrdinate_sound hMid).1, (midOrdinate_sound hMid).2, by simpa [hz] using hy⟩
  · simp [strictGapOrdinate, hp, hn, hy] at h

theorem strictGapOrdinate_complete {low high : Option ℝ} {slope height y : ℝ}
    (hLo : atOrAfterOrdinate low y) (hHi : beforeOrdinate high y) (hGap : slope * y < height) :
    (strictGapOrdinate low high slope height).isSome = true := by
  by_cases hp : 0 < slope
  · have hAffine : y < height / slope := (lt_div_iff₀ hp).mpr (by simpa only [mul_comm y slope] using hGap)
    have hTop : beforeOrdinate (earlierEnd high (some (height / slope))) y := by
      cases high <;> simp [beforeOrdinate, earlierEnd, lt_min_iff] at hHi ⊢ <;> tauto
    simpa only [strictGapOrdinate, ite_eq_left hp] using midOrdinate_complete hLo hTop
  by_cases hn : slope < 0
  · have hAffine : height / slope < y := (div_lt_iff_of_neg hn).mpr (by simpa only [mul_comm y slope] using hGap)
    have hBottom : atOrAfterOrdinate (laterOrdinate low (height / slope)) y := by
      have ha := hAffine.le
      cases low <;> simp [atOrAfterOrdinate, laterOrdinate, max_le_iff] at hLo ⊢ <;> tauto
    simpa only [strictGapOrdinate, ite_eq_right hp, ite_eq_left hn] using midOrdinate_complete hBottom hHi
  have hz : slope = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  have ht : 0 < height := by simpa [hz] using hGap
  simpa only [strictGapOrdinate, ite_eq_right hp, ite_eq_right hn, ite_eq_left ht] using midOrdinate_complete hLo hHi

def sampleStrictBoundaryPiece {V : Type*} (low : Option ℝ) (piece : BoundaryPiece V) : Option Point :=
  match piece.west, piece.east with
  | none, none => (midOrdinate low piece.endsAt).map fun y => (0, y)
  | some west, none => (midOrdinate low piece.endsAt).map fun y => (west.line.eval y + 1, y)
  | none, some east => (midOrdinate low piece.endsAt).map fun y => (east.line.eval y - 1, y)
  | some west, some east =>
    (strictGapOrdinate low piece.endsAt (west.line.slope - east.line.slope)
      (east.line.intercept - west.line.intercept)).map fun y => ((west.line.eval y + east.line.eval y) / 2, y)

theorem sampleStrictBoundaryPiece_sound {V : Type*} {low : Option ℝ} {piece : BoundaryPiece V} {q : Point}
    (h : sampleStrictBoundaryPiece low piece = some q) :
    afterOrdinate low q.2 ∧ beforeOrdinate piece.endsAt q.2 ∧ piece.strictAllows q.2 q.1 := by
  have hEnd {y : ℝ} (hHi : beforeOrdinate piece.endsAt y) : WithinEnd piece.endsAt y := by
    cases he : piece.endsAt with
    | none => simp [WithinEnd]
    | some b => simpa [WithinEnd, he] using (hHi b he).le
  cases hw : piece.west with
  | none =>
    cases he : piece.east with
    | none =>
      simp only [sampleStrictBoundaryPiece, hw, he, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨hl, hh⟩ := midOrdinate_sound hy
      exact ⟨hl, hh, hEnd hh, by simp [hw], by simp [he]⟩
    | some e =>
      simp only [sampleStrictBoundaryPiece, hw, he, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨hl, hh⟩ := midOrdinate_sound hy
      exact ⟨hl, hh, hEnd hh, by simp [hw], by simp [he]⟩
  | some w =>
    cases he : piece.east with
    | none =>
      simp only [sampleStrictBoundaryPiece, hw, he, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨hl, hh⟩ := midOrdinate_sound hy
      exact ⟨hl, hh, hEnd hh, by simp [hw], by simp [he]⟩
    | some e =>
      simp only [sampleStrictBoundaryPiece, hw, he, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨hl, hh, hs⟩ := strictGapOrdinate_sound hy
      have hGap : w.line.eval y < e.line.eval y := by unfold AffineLine.eval; nlinarith only [hs]
      refine ⟨hl, hh, hEnd hh, ?_, ?_⟩
      · simp only [hw, Option.some.injEq, forall_eq']
        linarith
      · simp only [he, Option.some.injEq, forall_eq']
        linarith

theorem sampleStrictBoundaryPiece_complete {V : Type*} {low : Option ℝ} {piece : BoundaryPiece V} {q : Point}
    (hLo : atOrAfterOrdinate low q.2) (hHi : beforeOrdinate piece.endsAt q.2) (hStrict : piece.strictAllows q.2 q.1) :
    (sampleStrictBoundaryPiece low piece).isSome = true := by
  cases hw : piece.west <;> cases he : piece.east
  · simpa only [sampleStrictBoundaryPiece, hw, he, Option.isSome_map] using midOrdinate_complete hLo hHi
  · simpa only [sampleStrictBoundaryPiece, hw, he, Option.isSome_map] using midOrdinate_complete hLo hHi
  · simpa only [sampleStrictBoundaryPiece, hw, he, Option.isSome_map] using midOrdinate_complete hLo hHi
  · rename_i w e
    have hGap := (hStrict.2.1 w hw).trans (hStrict.2.2 e he)
    have hs : (w.line.slope - e.line.slope) * q.2 < e.line.intercept - w.line.intercept := by
      unfold AffineLine.eval at hGap
      nlinarith only [hGap]
    simpa only [sampleStrictBoundaryPiece, hw, he, Option.isSome_map] using strictGapOrdinate_complete hLo hHi hs

end
end ConvexLean.AreaEnvelope
