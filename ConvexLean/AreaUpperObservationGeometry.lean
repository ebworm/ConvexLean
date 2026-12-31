import ConvexLean.AreaQuietUpperSlice
import ConvexLean.AreaUpperRowUpdateSound

/-! Compare an actual filtered observation with the exact slice at an
ordinary ordinate. Positive width supplies a strict support witness. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

theorem BoundaryPiece.separated_of_positiveWidth {V : Type*} (p : BoundaryPiece V) (y : ℝ)
    (hEnd : WithinEnd p.endsAt y) (hWidth : positiveWidthAt p y) :
    ∃ a b, a < b ∧ p.allows y a ∧ p.allows y b := by
  cases hw : p.west with
  | none =>
    cases he : p.east with
    | none => exact ⟨0, 1, zero_lt_one, ⟨hEnd, by simp [BoundaryPiece.westAllows, hw], by simp [BoundaryPiece.eastAllows, he]⟩,
        ⟨hEnd, by simp [BoundaryPiece.westAllows, hw], by simp [BoundaryPiece.eastAllows, he]⟩⟩
    | some e =>
      refine ⟨e.line.eval y - 1, e.line.eval y, by linarith, ⟨hEnd, by simp [BoundaryPiece.westAllows, hw], ?_⟩,
        ⟨hEnd, by simp [BoundaryPiece.westAllows, hw], ?_⟩⟩
      · simp [BoundaryPiece.eastAllows, he]
      · simp [BoundaryPiece.eastAllows, he]
  | some w =>
    cases he : p.east with
    | none =>
      refine ⟨w.line.eval y, w.line.eval y + 1, by linarith, ⟨hEnd, ?_, by simp [BoundaryPiece.eastAllows, he]⟩,
        ⟨hEnd, ?_, by simp [BoundaryPiece.eastAllows, he]⟩⟩
      · simp [BoundaryPiece.westAllows, hw]
      · simp [BoundaryPiece.westAllows, hw]
    | some e =>
      refine ⟨w.line.eval y, e.line.eval y, ?_, ⟨hEnd, ?_, ?_⟩, ⟨hEnd, ?_, ?_⟩⟩
      · simpa only [positiveWidthAt, hw, he] using hWidth
      · simp [BoundaryPiece.westAllows, hw]
      · simpa only [BoundaryPiece.eastAllows, he] using (show w.line.eval y < e.line.eval y by
          simpa only [positiveWidthAt, hw, he] using hWidth).le
      · simpa only [BoundaryPiece.westAllows, hw] using (show w.line.eval y < e.line.eval y by
          simpa only [positiveWidthAt, hw, he] using hWidth).le
      · simp [BoundaryPiece.eastAllows, he]

theorem strictSupport_of_separatedWeak (S : Set Lift) (u : Lift) (hOwner : u ∈ S)
    (hSlope : Set.InjOn (fun w : Lift => w.1.1) S) (y a b : ℝ) (hab : a < b)
    (hA : ∀ w ∈ S, value (a, y) w ≤ value (a, y) u)
    (hB : ∀ w ∈ S, value (b, y) w ≤ value (b, y) u) :
    StrictSupport S u ((a + b) / 2, y) := by
  intro w hw hNe
  have ha := hA w hw
  have hb := hB w hw
  have hSlopeNe : w.1.1 ≠ u.1.1 := fun h => hNe (hSlope hw hOwner h)
  unfold value at ha hb ⊢
  dsimp only at ha hb ⊢
  rcases lt_or_eq_of_le ha with ha' | ha'
  · nlinarith only [ha', hb]
  · have hb' : w.2 + w.1.1 * b + w.1.2 * y < u.2 + u.1.1 * b + u.1.2 * y := by
      refine lt_of_le_of_ne hb fun he => ?_
      have hProd : (b - a) * (w.1.1 - u.1.1) = 0 := by linear_combination he - ha'
      exact hSlopeNe (sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hab.ne')))
    nlinarith only [ha', hb']

theorem upperObservation_isSome_iff_strict {V : Type*} (picked : Option (BoundaryPiece V))
    (test : BoundaryPiece V → Bool) (y : ℝ) (S : Set Lift) (hFinite : S.Finite) (u : Lift)
    (hu : u ∈ S) (hSlope : Set.InjOn (fun w : Lift => w.1.1) S)
    (hWidth : ∀ p, picked = some p → (test p = true ↔ positiveWidthAt p y))
    (hEnd : ∀ p, picked = some p → WithinEnd p.endsAt y)
    (hExact : ∀ x, optionalSliceAllows y x picked ↔ ∀ w ∈ S, value (x, y) w ≤ value (x, y) u) :
    (picked.filter test).isSome = true ↔ ∃ x, StrictSupport S u (x, y) := by
  have hWeak (x : ℝ) (h : StrictSupport S u (x, y)) : optionalSliceAllows y x picked := by
    apply (hExact x).mpr
    intro w hw
    rcases eq_or_ne w u with rfl | hNe
    · exact le_rfl
    · exact (h w hw hNe).le
  cases picked with
  | none =>
    constructor
    · simp
    · rintro ⟨x, hx⟩
      exact False.elim (hWeak x hx)
  | some p =>
    have hTest : test p = true ↔ positiveWidthAt p y := hWidth p rfl
    have hFilter : ((some p).filter test).isSome = true ↔ test p = true := by simp
    rw [hFilter, hTest]
    constructor
    · intro h
      obtain ⟨a, b, hab, hA, hB⟩ := p.separated_of_positiveWidth y (hEnd p rfl) h
      exact ⟨_, strictSupport_of_separatedWeak S u hu hSlope y a b hab ((hExact a).mp hA) ((hExact b).mp hB)⟩
    · rintro ⟨x, hx⟩
      obtain ⟨δ, hδ, hNear⟩ := strictSupport_horizontal_near hFinite u x y hx
      have hLeft : |(x - δ / 2) - x| < δ := by
        rw [show x - δ / 2 - x = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have hRight : |(x + δ / 2) - x| < δ := by
        rw [show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      exact positiveWidth_of_separated_slice p y _ _ (hWeak _ (hNear _ hLeft)) (hWeak _ (hNear _ hRight))
        (by linarith only [hδ])

end ConvexLean.AreaEnvelope
