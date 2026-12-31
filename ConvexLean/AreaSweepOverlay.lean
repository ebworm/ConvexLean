import ConvexLean.AreaSweepFragment
import ConvexLean.AreaSweepSymbolic
import ConvexLean.AreaSlabOverlay
import ConvexLean.AreaMeshInterior

/-! Retain the active affine lines of each slab as a point-location region. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

noncomputable section

def optionalBandRegion : Option SweepBand → Set Point
  | none => ∅
  | some band => band.closedRegion

theorem optionalBandRegion_closed (band : Option SweepBand) : IsClosed (optionalBandRegion band) := by
  cases band with
  | none => exact isClosed_empty
  | some band => exact band.isClosed

def overlaySweepSlab {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) : Counted (Option SweepBand) :=
  let bottom := envelopeSlabWinner lower.directory mark.1 mark.2
  let top := envelopeSlabWinner upper.directory mark.1 mark.2
  match bottom.out, top.out with
  | some i, some j =>
    let band := prepareSweepBand (-mark.2) (-mark.1) (lower.ranked.line i) (upper.ranked.line j).neg
    ⟨band.out, bottom.steps + top.steps + band.steps + 12⟩
  | _, _ => ⟨none, bottom.steps + top.steps + 12⟩

theorem overlaySweepSlab_region {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) :
    let region := optionalBandRegion (overlaySweepSlab lower upper mark).out
    let polygon := convexHull ℝ {q | q ∈ (overlaySlab lower upper mark).out}
    region ⊆ polygon ∧ interior region = interior polygon := by
  cases hL : (envelopeSlabWinner lower.directory mark.1 mark.2).out with
  | none => simp [overlaySweepSlab, overlaySlab, hL, optionalBandRegion]
  | some i =>
    cases hU : (envelopeSlabWinner upper.directory mark.1 mark.2).out with
    | none => simp [overlaySweepSlab, overlaySlab, hL, hU, optionalBandRegion]
    | some j =>
      simp only [overlaySweepSlab, overlaySlab, hL, hU]
      rw [prepareBandSlab_correct]
      cases hBand : (prepareSweepBand (-mark.2) (-mark.1) (lower.ranked.line i) (upper.ranked.line j).neg).out with
      | none => exact ⟨Set.empty_subset _, by rw [optionalBandRegion, interior_empty, prepareSweepBand_none hBand]⟩
      | some band => exact ⟨(prepareSweepBand_region hBand).le, congrArg interior (prepareSweepBand_region hBand)⟩

theorem overlaySweepSlab_steps {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (mark : ℝ × ℝ) :
    (overlaySweepSlab lower upper mark).steps ≤ (overlaySlab lower upper mark).steps + 72 := by
  cases hL : (envelopeSlabWinner lower.directory mark.1 mark.2).out with
  | none => simp [overlaySweepSlab, overlaySlab, hL]
  | some i =>
    cases hU : (envelopeSlabWinner upper.directory mark.1 mark.2).out with
    | none => simp [overlaySweepSlab, overlaySlab, hL, hU]
    | some j =>
      have h := prepareSweepBand_steps (-mark.2) (-mark.1) (lower.ranked.line i) (upper.ranked.line j).neg
      simp only [overlaySweepSlab, overlaySlab, hL, hU]
      omega

def overlaySweepFragments {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) : List (ℝ × ℝ) → Counted (List (Option SweepBand))
  | [] => ⟨[], 4⟩
  | mark :: marks =>
    let here := overlaySweepSlab lower upper mark
    let later := overlaySweepFragments lower upper marks
    ⟨here.out :: later.out, here.steps + later.steps + 8⟩

theorem overlaySweepFragments_out {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (marks : List (ℝ × ℝ)) :
    (overlaySweepFragments lower upper marks).out = marks.map fun mark => (overlaySweepSlab lower upper mark).out := by
  induction marks with
  | nil => rfl
  | cons mark marks ih => simp only [overlaySweepFragments, ih, List.map_cons]

theorem overlaySweepFragments_steps {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (marks : List (ℝ × ℝ)) :
    (overlaySweepFragments lower upper marks).steps ≤ (overlayFragments lower upper marks).steps + 72 * marks.length := by
  induction marks with
  | nil => simp [overlaySweepFragments, overlayFragments]
  | cons mark marks ih =>
    have hHere := overlaySweepSlab_steps lower upper mark
    simp only [overlaySweepFragments, overlayFragments, List.length_cons]
    omega

theorem overlaySweepFragments_interior {below above : List AffineLine} (lower : PreparedAffineLines below)
    (upper : PreparedAffineLines (above.map AffineLine.neg)) (marks : List (ℝ × ℝ)) :
    interior (⋃ o ∈ (overlaySweepFragments lower upper marks).out, optionalBandRegion o) =
      interior (⋃ vertices ∈ (overlayFragments lower upper marks).out, convexHull ℝ {q | q ∈ vertices}) := by
  rw [overlaySweepFragments_out, overlayFragments_out]
  have flatten {A B : Type} (xs : List A) (f : A → B) (regions : B → Set Point) :
      (⋃ y ∈ xs.map f, regions y) = ⋃ x ∈ xs, regions (f x) := by
    ext q
    simp only [Set.mem_iUnion, exists_prop, List.mem_map]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, h⟩
      exact ⟨x, hx, h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, h⟩
  rw [flatten, flatten]
  symm
  apply AreaPointLocation.interior_union_list_eq
  · intro mark _
    have hf : ({q | q ∈ (overlaySlab lower upper mark).out} : Set Point).Finite := by
      have he : {q | q ∈ (overlaySlab lower upper mark).out} =
          ((overlaySlab lower upper mark).out.toFinset : Set Point) := by ext q; simp
      rw [he]
      exact Finset.finite_toSet _
    exact hf.isClosed_convexHull ℝ
  · exact fun _ _ => optionalBandRegion_closed _
  · exact fun mark _ => (overlaySweepSlab_region lower upper mark).1
  · exact fun mark _ => (overlaySweepSlab_region lower upper mark).2.symm

end
end ConvexLean.AreaEnvelope
