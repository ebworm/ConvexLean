import ConvexLean.AreaAffineNegativeOrder
import ConvexLean.AreaUpperCull

/-! The actual one-sided candidate computes the clipped slice. Its
positive-width filter preserves every strict optimizer immediately
after the marker. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open scoped Classical

theorem strictSupport_horizontal_near {S : Set Lift} (hFinite : S.Finite) (u : Lift) (x y : ℝ)
    (h : StrictSupport S u (x, y)) : ∃ δ > 0, ∀ t, |t - x| < δ → StrictSupport S u (t, y) := by
  let f (w : Lift) (t : ℝ) := value (t, y) w
  have hCont (w : Lift) : Continuous (f w) := by unfold f value; fun_prop
  have hStrict (w : Lift) (hw : w ∈ S \ {u}) : f w x < f u x := h w hw.1 hw.2
  obtain ⟨δ, hδ, hNear⟩ := finiteStrict_margin (hFinite.subset Set.sdiff_subset) f hCont u x hStrict
  exact ⟨δ, hδ, fun t ht w hw hNe => hNear t ht w ⟨hw, hNe⟩⟩

theorem positiveWidthFilter_preserves {V : Type*} (picked : Option (BoundaryPiece V)) (y : ℝ) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo y (y + δ), ∀ a b : ℝ, a < b →
      optionalSliceAllows t a picked → optionalSliceAllows t b picked →
      picked.filter (fun p => positiveWidthAfter p y) = picked := by
  cases picked with
  | none => exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ => rfl⟩
  | some p =>
    obtain ⟨δ, hδ, hNear⟩ := positiveWidthAfter_spec p y
    refine ⟨δ, hδ, fun t ht a b hLt ha hb => ?_⟩
    have hWidth := positiveWidth_of_separated_slice p t a b ha hb hLt
    have hKeeps := (hNear t ht).mpr hWidth
    simp [hKeeps]

theorem upperCandidate_strict {V : Type*} (picked : Option (BoundaryPiece V)) (center : ℝ)
    (S : Set Lift) (hFinite : S.Finite) (u : Lift) (span : ℝ) (hSpan : span > 0)
    (hOpen : ∀ t ∈ Set.Ioo center (center + span), ∀ x,
      optionalSliceAllows t x picked ↔ ∀ w ∈ S, value (x, t) w ≤ value (x, t) u) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo center (center + δ), ∀ x, StrictSupport S u (x, t) →
      optionalSliceAllows t x (picked.filter (fun p => positiveWidthAfter p center)) := by
  obtain ⟨radius, hRadius, hFilter⟩ := positiveWidthFilter_preserves picked center
  refine ⟨min span radius, lt_min hSpan hRadius, fun t ht x hx => ?_⟩
  have hT : t ∈ Set.Ioo center (center + span) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_left span radius])⟩
  have hR : t ∈ Set.Ioo center (center + radius) := ⟨ht.1, ht.2.trans_le (by linarith only [min_le_right span radius])⟩
  have hOpt (a : ℝ) (hStrict : StrictSupport S u (a, t)) : optionalSliceAllows t a picked := by
    apply (hOpen t hT a).mpr
    intro w hw
    rcases eq_or_ne w u with rfl | hNe
    · exact le_rfl
    · exact (hStrict w hw hNe).le
  obtain ⟨ε, hε, hNear⟩ := strictSupport_horizontal_near hFinite u x t hx
  let r := ε / 2
  have hRad : 0 < r := half_pos hε
  have hSmall : r < ε := half_lt_self hε
  have hA := hOpt (x - r) (hNear _ (by rw [show x - r - x = -r by ring, abs_neg, abs_of_pos hRad]; exact hSmall))
  have hB := hOpt (x + r) (hNear _ (by rw [show x + r - x = r by ring, abs_of_pos hRad]; exact hSmall))
  rw [hFilter t hR (x - r) (x + r) (by linarith only [hRad]) hA hB]
  exact hOpt x hx

end ConvexLean.AreaEnvelope
