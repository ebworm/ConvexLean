import ConvexLean.AreaUpperObservationGeometry

/-! If the candidate has no nearby strict support, the positive-width
test discards it. This includes rows absent from the retained envelope. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

theorem upperCandidate_rejected_after {V : Type*} (picked : Option (BoundaryPiece V)) (start radius : ℝ)
    (hRadius : radius > 0) (S : Set Lift) (hFinite : S.Finite) (u : Lift) (hu : u ∈ S)
    (hSlope : Set.InjOn (fun w : Lift => w.1.1) S)
    (hEnd : ∀ p, picked = some p → ∀ y ∈ Set.Ioo start (start + radius), WithinEnd p.endsAt y)
    (hExact : ∀ y ∈ Set.Ioo start (start + radius), ∀ x,
      optionalSliceAllows y x picked ↔ ∀ w ∈ S, value (x, y) w ≤ value (x, y) u)
    (hNo : ∀ y ∈ Set.Ioo start (start + radius), ∀ x, ¬ StrictSupport S u (x, y)) :
    picked.filter (fun p => positiveWidthAfter p start) = none := by
  cases picked with
  | none => rfl
  | some p =>
    obtain ⟨r, hr, hWidth⟩ := positiveWidthAfter_spec p start
    let t := start + min r radius / 2
    have hHalf := half_pos (lt_min hr hRadius)
    have ht : t ∈ Set.Ioo start (start + r) :=
      ⟨by dsimp [t]; linarith only [hHalf], by dsimp [t]; linarith only [min_le_left r radius, hHalf]⟩
    have ht' : t ∈ Set.Ioo start (start + radius) :=
      ⟨ht.1, by dsimp [t]; linarith only [min_le_right r radius, hHalf]⟩
    have hIff := upperObservation_isSome_iff_strict (some p) (fun q => positiveWidthAfter q start)
      t S hFinite u hu hSlope (fun q he => by cases Option.some.inj he; exact hWidth t ht)
      (fun q he => hEnd q he t ht') (hExact t ht')
    cases he : positiveWidthAfter p start with
    | false => simp [Option.filter, he]
    | true =>
      obtain ⟨x, hx⟩ := hIff.mp (by simp [Option.filter, he])
      exact False.elim (hNo t ht' x hx)

theorem upperCandidate_rejected_negative {V : Type*} (picked : Option (BoundaryPiece V)) (upper : ℝ)
    (S : Set Lift) (hFinite : S.Finite) (u : Lift) (hu : u ∈ S) (hSlope : Set.InjOn (fun w : Lift => w.1.1) S)
    (hEnd : ∀ p, picked = some p → ∀ y < upper, WithinEnd p.endsAt y)
    (hExact : ∀ y < upper, ∀ x, optionalSliceAllows y x picked ↔ ∀ w ∈ S, value (x, y) w ≤ value (x, y) u)
    (hNo : ∀ y < upper, ∀ x, ¬ StrictSupport S u (x, y)) :
    picked.filter positiveWidthNegative = none := by
  cases picked with
  | none => rfl
  | some p =>
    obtain ⟨lower, hWidth⟩ := positiveWidthNegative_spec p
    let t := min lower upper - 1
    have ht : t < lower := (show t < min lower upper by dsimp [t]; linarith).trans_le (min_le_left _ _)
    have ht' : t < upper := (show t < min lower upper by dsimp [t]; linarith).trans_le (min_le_right _ _)
    have hIff := upperObservation_isSome_iff_strict (some p) positiveWidthNegative t S hFinite u hu hSlope
      (fun q he => by cases Option.some.inj he; exact hWidth t ht) (fun q he => hEnd q he t ht') (hExact t ht')
    cases he : positiveWidthNegative p with
    | false => simp [Option.filter, he]
    | true =>
      obtain ⟨x, hx⟩ := hIff.mp (by simp [Option.filter, he])
      exact False.elim (hNo t ht' x hx)

end ConvexLean.AreaEnvelope
