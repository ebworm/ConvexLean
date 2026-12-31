import ConvexLean.AreaSweepBand

/-! Convert a clipped affine fragment of positive area into a vertical sweep band. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

noncomputable section

private theorem positive_affine_gap (lo hi : ℝ) (lower upper : AffineLine) (hWidth : lo < hi)
    (hLeft : lower.eval lo ≤ upper.eval lo) (hRight : lower.eval hi ≤ upper.eval hi)
    (hPos : lower.eval lo < upper.eval lo ∨ lower.eval hi < upper.eval hi)
    (x : ℝ) (hx : lo < x) (hy : x < hi) : lower.eval x < upper.eval x := by
  let l := (hi - x) / (hi - lo)
  let r := (x - lo) / (hi - lo)
  have hd := sub_pos.mpr hWidth
  have hl : 0 < l := div_pos (sub_pos.mpr hy) hd
  have hr : 0 < r := div_pos (sub_pos.mpr hx) hd
  have hLinear (line : AffineLine) : line.eval x = l * line.eval lo + r * line.eval hi := by
    unfold AffineLine.eval l r
    field_simp [hd.ne']
    ring
  rw [hLinear lower, hLinear upper]
  rcases hPos with h | h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hl) (mul_le_mul_of_nonneg_left hRight hr.le)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hLeft hl.le) (mul_lt_mul_of_pos_left h hr)

def prepareSweepBand (lo hi : ℝ) (lower upper : AffineLine) : Counted (Option SweepBand) :=
  match clipBandInterval lo hi lower upper with
  | none => ⟨none, 40⟩
  | some (l, r) =>
    if h : l < r ∧ lower.eval l ≤ upper.eval l ∧ lower.eval r ≤ upper.eval r ∧
        (lower.eval l < upper.eval l ∨ lower.eval r < upper.eval r) then
      ⟨some ⟨l, r, lower, upper, h.1, positive_affine_gap l r lower upper h.1 h.2.1 h.2.2.1 h.2.2.2⟩, 72⟩
    else ⟨none, 72⟩

theorem prepareSweepBand_steps (lo hi : ℝ) (lower upper : AffineLine) :
    (prepareSweepBand lo hi lower upper).steps ≤ 72 := by
  unfold prepareSweepBand
  split
  · decide
  · split <;> exact le_rfl

private theorem band_region_clipped {lo hi l r : ℝ} {lower upper : AffineLine}
    (hClip : clipBandInterval lo hi lower upper = some (l, r)) :
    boundedBand l r lower upper = boundedBand lo hi lower upper := by
  have hAt (x : ℝ) : l ≤ x ∧ x ≤ r ↔ lo ≤ x ∧ x ≤ hi ∧ lower.eval x ≤ upper.eval x := by
    simpa only [hClip, intervalHolds] using clipBandInterval_holds lo hi lower upper x
  ext q
  constructor
  · rintro ⟨hl, hr, hLow, hUp⟩
    obtain ⟨hLo, hHi, _⟩ := (hAt q.1).mp ⟨hl, hr⟩
    exact ⟨hLo, hHi, hLow, hUp⟩
  · rintro ⟨hLo, hHi, hLow, hUp⟩
    obtain ⟨hl, hr⟩ := (hAt q.1).mpr ⟨hLo, hHi, hLow.trans hUp⟩
    exact ⟨hl, hr, hLow, hUp⟩

theorem prepareSweepBand_region {lo hi : ℝ} {lower upper : AffineLine} {band : SweepBand}
    (hSome : (prepareSweepBand lo hi lower upper).out = some band) :
    band.closedRegion = boundedBand lo hi lower upper := by
  cases he : clipBandInterval lo hi lower upper with
  | none => simp [prepareSweepBand, he] at hSome
  | some interval =>
    obtain ⟨l, r⟩ := interval
    by_cases h : l < r ∧ lower.eval l ≤ upper.eval l ∧ lower.eval r ≤ upper.eval r ∧
        (lower.eval l < upper.eval l ∨ lower.eval r < upper.eval r)
    · simp only [prepareSweepBand, he, dite_eq_left h, Option.some.injEq] at hSome
      subst band
      exact band_region_clipped he
    · simp [prepareSweepBand, he, h] at hSome

private theorem no_band_triangles {lo hi : ℝ} {lower upper : AffineLine}
    (hFirst : ¬ 0 < (hi - lo) * (upper.eval hi - lower.eval hi))
    (hSecond : ¬ 0 < (hi - lo) * (upper.eval lo - lower.eval lo)) :
    (prepareBandTriangles lo hi lower upper).out = [] := by
  obtain ⟨hRight, hLeft⟩ := bandTriangle_orientation lo hi lower upper
  change (if h : 0 < orient (lo, lower.eval lo) (hi, lower.eval hi) (hi, upper.eval hi) then
      [⟨(lo, lower.eval lo), (hi, lower.eval hi), (hi, upper.eval hi), h⟩] else []) ++
    (if h : 0 < orient (lo, lower.eval lo) (hi, upper.eval hi) (lo, upper.eval lo) then
      [⟨(lo, lower.eval lo), (hi, upper.eval hi), (lo, upper.eval lo), h⟩] else []) =
      ([] : List AreaPointLocation.Triangle)
  rw [dite_eq_right (hRight.symm ▸ hFirst), dite_eq_right (hLeft.symm ▸ hSecond)]
  rfl

theorem prepareSweepBand_none {lo hi : ℝ} {lower upper : AffineLine}
    (hNone : (prepareSweepBand lo hi lower upper).out = none) : interior (boundedBand lo hi lower upper) = ∅ := by
  cases hClip : clipBandInterval lo hi lower upper with
  | none =>
    have hEmpty : boundedBand lo hi lower upper = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨hl, hr, hLow, hUp⟩
      have hIn := (clipBandInterval_holds lo hi lower upper q.1).mpr ⟨hl, hr, hLow.trans hUp⟩
      simpa [hClip, intervalHolds] using hIn
    rw [hEmpty, interior_empty]
  | some interval =>
    obtain ⟨l, r⟩ := interval
    let vertices := (prepareBandSlab lo hi lower upper).out
    have hVertices : vertices = [(l, lower.eval l), (r, lower.eval r), (r, upper.eval r), (l, upper.eval l)] := by
      simp only [vertices, prepareBandSlab, hClip, Option.elim_some] <;> rfl
    have hL : (l, lower.eval l) ∈ boundedBand lo hi lower upper := by
      rw [← prepareBandSlab_correct]
      apply subset_convexHull
      change (l, lower.eval l) ∈ vertices
      simp [hVertices]
    have hR : (r, lower.eval r) ∈ boundedBand lo hi lower upper := by
      rw [← prepareBandSlab_correct]
      apply subset_convexHull
      change (r, lower.eval r) ∈ vertices
      simp [hVertices]
    have hBand := band_region_clipped hClip
    have hInL : (l, lower.eval l) ∈ boundedBand l r lower upper := hBand.symm ▸ hL
    have hRange : l ≤ r := hInL.2.1
    have hBelowL : lower.eval l ≤ upper.eval l := hL.2.2.2
    have hBelowR : lower.eval r ≤ upper.eval r := hR.2.2.2
    have hAbsent : ¬ (l < r ∧ lower.eval l < upper.eval l ∨ l < r ∧ lower.eval r < upper.eval r) := by
      intro h
      have hc : l < r ∧ lower.eval l ≤ upper.eval l ∧ lower.eval r ≤ upper.eval r ∧
          (lower.eval l < upper.eval l ∨ lower.eval r < upper.eval r) :=
        ⟨h.elim And.left And.left, hBelowL, hBelowR, h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)⟩
      simp [prepareSweepBand, hClip, hc] at hNone
    have hEmpty : (prepareBandTriangles l r lower upper).out = [] := by
      apply no_band_triangles
      · intro h
        exact hAbsent (Or.inr ⟨sub_pos.mp (pos_of_mul_pos_left h (sub_nonneg.mpr hBelowR)),
          sub_pos.mp (pos_of_mul_pos_right h (sub_nonneg.mpr hRange))⟩)
      · intro h
        exact hAbsent (Or.inl ⟨sub_pos.mp (pos_of_mul_pos_left h (sub_nonneg.mpr hBelowL)),
          sub_pos.mp (pos_of_mul_pos_right h (sub_nonneg.mpr hRange))⟩)
    rw [← hBand, ← prepareBandTriangles_interior l r lower upper hRange hBelowL hBelowR, hEmpty]
    simp [triangleUnion]

theorem SweepBand.mem_interior (band : SweepBand) {q : Point} : q ∈ interior band.closedRegion ↔ q ∈ band.openRegion := by
  constructor
  · intro hq
    have hX : band.closedRegion ⊆ Set.Icc band.left band.right ×ˢ (Set.univ : Set ℝ) := by
      rintro u ⟨hL, hR, hLow, hUp⟩
      exact ⟨⟨hL, hR⟩, Set.mem_univ _⟩
    have hx := interior_mono hX hq
    rw [interior_prod_eq, interior_Icc] at hx
    obtain ⟨e, he, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
    let below : Point := (q.1, q.2 - e / 2)
    let above : Point := (q.1, q.2 + e / 2)
    have hBelow : below ∈ Metric.ball q e := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [below] using he, ?_⟩
      change dist (q.2 - e / 2) q.2 < e
      rw [Real.dist_eq, show q.2 - e / 2 - q.2 = -(e / 2) by ring, abs_neg, abs_of_pos (half_pos he)]
      exact half_lt_self he
    have hAbove : above ∈ Metric.ball q e := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [above] using he, ?_⟩
      change dist (q.2 + e / 2) q.2 < e
      rw [Real.dist_eq, show q.2 + e / 2 - q.2 = e / 2 by ring, abs_of_pos (half_pos he)]
      exact half_lt_self he
    have hLow : band.lower.eval q.1 ≤ q.2 - e / 2 := ((interior_subset (hBall hBelow)) : below ∈ band.closedRegion).2.2.1
    have hHigh : q.2 + e / 2 ≤ band.upper.eval q.1 := ((interior_subset (hBall hAbove)) : above ∈ band.closedRegion).2.2.2
    exact ⟨hx.1, by linarith, by linarith⟩
  · exact fun hq => (interior_maximal band.open_in_closed band.isOpen) hq

end
end ConvexLean.AreaEnvelope
