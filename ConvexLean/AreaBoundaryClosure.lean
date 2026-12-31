import ConvexLean.AreaBoundaryFaceLabel
import ConvexLean.AreaSupport

/-! An exact open slice interval of two closed convex regions extends
to the two caps whenever there is an interior point common to them. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private theorem openSegment_strip {q middle : Point} {lo hi : ℝ}
    (hq : q.2 ∈ Set.Icc lo hi) (hm : middle.2 ∈ Set.Ioo lo hi) :
    ∀ p ∈ openSegment ℝ q middle, p.2 ∈ Set.Ioo lo hi := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have hLowA := mul_nonneg ha.le (sub_nonneg.mpr hq.1)
  have hLowB := mul_pos hb (sub_pos.mpr hm.1)
  have hHighA := mul_nonneg ha.le (sub_nonneg.mpr hq.2)
  have hHighB := mul_pos hb (sub_pos.mpr hm.2)
  have hSumLo := congrArg (fun t : ℝ => t * lo) hab
  have hSumHi := congrArg (fun t : ℝ => t * hi) hab
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Set.mem_Ioo]
  constructor
  · nlinarith only [hSumLo, hLowA, hLowB]
  · nlinarith only [hSumHi, hHighA, hHighB]

theorem closedConvexStrip_exact {A B : Set Point} (hClosedA : IsClosed A) (hClosedB : IsClosed B)
    (hConvexA : Convex ℝ A) (hConvexB : Convex ℝ B) (lo hi : ℝ)
    (middle : Point) (hm : middle.2 ∈ Set.Ioo lo hi) (hmA : middle ∈ A) (hmB : middle ∈ B)
    (hOpen : ∀ q : Point, q.2 ∈ Set.Ioo lo hi → (q ∈ A ↔ q ∈ B))
    (q : Point) (hq : q.2 ∈ Set.Icc lo hi) : q ∈ A ↔ q ∈ B := by
  have hApprox : q ∈ closure (openSegment ℝ q middle) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ q middle)
  constructor
  · intro ha
    have hSeg : openSegment ℝ q middle ⊆ B := by
      intro z hz
      exact (hOpen z (openSegment_strip hq hm z hz)).mp (hConvexA.openSegment_subset ha hmA hz)
    exact closure_minimal hSeg hClosedB hApprox
  · intro hb
    have hSeg : openSegment ℝ q middle ⊆ A := by
      intro z hz
      exact (hOpen z (openSegment_strip hq hm z hz)).mpr (hConvexB.openSegment_subset hb hmB hz)
    exact closure_minimal hSeg hClosedA hApprox

private theorem affineLine_continuous (line : AffineLine) : Continuous line.eval := by
  unfold AffineLine.eval
  fun_prop

theorem boundaryPiece_region_closed {V : Type*} (piece : BoundaryPiece V) :
    IsClosed {q : Point | piece.allows q.2 q.1} := by
  have hTop : IsClosed {q : Point | WithinEnd piece.endsAt q.2} := by
    cases he : piece.endsAt with
    | none => simp [WithinEnd]
    | some top =>
      have hC : Continuous (fun _ : Point => top) := continuous_const
      simpa only [he, WithinEnd] using isClosed_le continuous_snd hC
  have hWest : IsClosed {q : Point | piece.westAllows q.2 q.1} := by
    cases he : piece.west with
    | none => simp [he, BoundaryPiece.westAllows]
    | some bound =>
      have hC : Continuous (fun q : Point => bound.line.eval q.2) := (affineLine_continuous bound.line).comp continuous_snd
      simpa only [he, BoundaryPiece.westAllows] using isClosed_le hC continuous_fst
  have hEast : IsClosed {q : Point | piece.eastAllows q.2 q.1} := by
    cases he : piece.east with
    | none => simp [he, BoundaryPiece.eastAllows]
    | some bound =>
      have hC : Continuous (fun q : Point => bound.line.eval q.2) := (affineLine_continuous bound.line).comp continuous_snd
      simpa only [he, BoundaryPiece.eastAllows] using isClosed_le continuous_fst hC
  exact hTop.inter (hWest.inter hEast)

theorem boundaryPiece_region_convex {V : Type*} (piece : BoundaryPiece V) :
    Convex ℝ {q : Point | piece.allows q.2 q.1} := by
  intro q hq r hr a b ha hb hab
  have hAffine (line : AffineLine) : line.eval (a • q + b • r).2 = a * line.eval q.2 + b * line.eval r.2 := by
    unfold AffineLine.eval
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination -line.intercept * hab
  have hx : (a • q + b • r).1 = a * q.1 + b * r.1 := rfl
  change piece.allows q.2 q.1 at hq
  change piece.allows r.2 r.1 at hr
  refine ⟨?_, ?_, ?_⟩
  · cases he : piece.endsAt with
    | none => simp [WithinEnd]
    | some top =>
      have hQ : q.2 ≤ top := by simpa [he, WithinEnd] using hq.1
      have hR : r.2 ≤ top := by simpa [he, WithinEnd] using hr.1
      have h := add_le_add (mul_le_mul_of_nonneg_left hQ ha) (mul_le_mul_of_nonneg_left hR hb)
      simp only [WithinEnd, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rwa [← add_mul, hab, one_mul] at h
  · cases he : piece.west with
    | none => simp [he, BoundaryPiece.westAllows]
    | some bound =>
      have hQ : bound.line.eval q.2 ≤ q.1 := by simpa [he, BoundaryPiece.westAllows] using hq.2.1
      have hR : bound.line.eval r.2 ≤ r.1 := by simpa [he, BoundaryPiece.westAllows] using hr.2.1
      simp only [he, BoundaryPiece.westAllows, hAffine, hx]
      exact add_le_add (mul_le_mul_of_nonneg_left hQ ha) (mul_le_mul_of_nonneg_left hR hb)
  · cases he : piece.east with
    | none => simp [he, BoundaryPiece.eastAllows]
    | some bound =>
      have hQ : q.1 ≤ bound.line.eval q.2 := by simpa [he, BoundaryPiece.eastAllows] using hq.2.2
      have hR : r.1 ≤ bound.line.eval r.2 := by simpa [he, BoundaryPiece.eastAllows] using hr.2.2
      simp only [he, BoundaryPiece.eastAllows, hAffine, hx]
      exact add_le_add (mul_le_mul_of_nonneg_left hQ ha) (mul_le_mul_of_nonneg_left hR hb)

theorem boundaryPiece_exact_closed {V : Type*} (lift : V → Lift) (sites : Set Lift) (owner : V)
    (piece : BoundaryPiece V) (lo hi : ℝ) (middle : Point) (hMiddle : middle.2 ∈ Set.Ioo lo hi)
    (hInside : piece.allows middle.2 middle.1)
    (hOpen : ∀ y ∈ Set.Ioo lo hi, ∀ x, piece.allows y x ↔
      ∀ w ∈ sites, value (x, y) w ≤ value (x, y) (lift owner)) :
    ∀ y ∈ Set.Icc lo hi, ∀ x, piece.allows y x ↔ ∀ w ∈ sites, value (x, y) w ≤ value (x, y) (lift owner) := by
  let A := {q : Point | piece.allows q.2 q.1}
  let B := Cell Set.univ sites (lift owner)
  have hMiddleB : middle ∈ B := by
    refine ⟨trivial, ?_⟩
    simpa only [Prod.mk.eta] using (hOpen middle.2 hMiddle middle.1).mp hInside
  intro y hy x
  have h := closedConvexStrip_exact (A := A) (B := B) (boundaryPiece_region_closed piece) (cell_closed isClosed_univ sites (lift owner))
    (boundaryPiece_region_convex piece) (cell_convex convex_univ sites (lift owner)) lo hi middle hMiddle hInside hMiddleB
    (fun q hq => by simpa [A, B, Cell] using hOpen q.2 hq q.1) (x, y) hy
  simpa [A, B, Cell] using h

end ConvexLean.AreaEnvelope
