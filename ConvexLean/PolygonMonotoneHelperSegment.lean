import ConvexLean.PolygonMonotoneEventGeometry

/-! A chord between two points of the same helper band stays within its polygon. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

noncomputable section

theorem helperBand_adjacent_union {lo mid hi : ℝ} {a b c d : Point} (hLo : lo ≤ mid) (hHi : mid ≤ hi) :
    helperBand lo hi a b c d = helperBand lo mid a b c d ∪ helperBand mid hi a b c d := by
  ext z
  constructor
  · rintro ⟨hl,hh,hLow,hHigh⟩
    rcases le_total z.1 mid with h | h
    · exact Or.inl ⟨hl,h,hLow,hHigh⟩
    · exact Or.inr ⟨h,hh,hLow,hHigh⟩
  · rintro (⟨hl,hh,hLow,hHigh⟩ | ⟨hl,hh,hLow,hHigh⟩)
    · exact ⟨hl,hh.trans hHi,hLow,hHigh⟩
    · exact ⟨hLo.trans hl,hh,hLow,hHigh⟩

theorem helperBand_sees {R : Set Point} {lo hi : ℝ} {a b c d u v : Point}
    (hBand : helperBand lo hi a b c d ⊆ R)
    (hu : u ∈ helperBand lo hi a b c d) (hv : v ∈ helperBand lo hi a b c d) : Sees R u v :=
  ((helperBand_convex lo hi a b c d).segment_subset hu hv).trans hBand

theorem helperBand_chord_between {lo hi : ℝ} {a b c d u v : Point}
    (hu : u ∈ helperBand lo hi a b c d) (hv : v ∈ helperBand lo hi a b c d) (hUV : u.1 < v.1)
    (hStrict : (height a b u.1 < u.2 ∧ u.2 < height c d u.1) ∨
      (height a b v.1 < v.2 ∧ v.2 < height c d v.1)) :
    ∀ z ∈ openSegment ℝ u v, lo < z.1 ∧ z.1 < hi ∧ height a b z.1 < z.2 ∧ z.2 < height c d z.1 := by
  rintro z ⟨s,t,hs,ht,hSum,rfl⟩
  have hx : (s • u+t • v).1 = s*u.1+t*v.1 := rfl
  have hy : (s • u+t • v).2 = s*u.2+t*v.2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx, show lo = s*lo+t*lo by rw [← add_mul,hSum,one_mul]]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.1 hs.le) (mul_lt_mul_of_pos_left (hu.1.trans_lt hUV) ht)
  · rw [hx, show hi = s*hi+t*hi by rw [← add_mul,hSum,one_mul]]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hUV.trans_le hv.2.1) hs) (mul_le_mul_of_nonneg_left hv.2.1 ht.le)
  · rw [hx,hy,height_affine _ _ _ _ _ _ hSum]
    exact hStrict.elim (fun h => add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h.1 hs)
      (mul_le_mul_of_nonneg_left hv.2.2.1 ht.le))
      (fun h => add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.2.2.1 hs.le) (mul_lt_mul_of_pos_left h.1 ht))
  · rw [hx,hy,height_affine _ _ _ _ _ _ hSum]
    exact hStrict.elim (fun h => add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h.2 hs)
      (mul_le_mul_of_nonneg_left hv.2.2.2 ht.le))
      (fun h => add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.2.2.2 hs.le) (mul_lt_mul_of_pos_left h.2 ht))

theorem helperBand_strict_diagonal {R : Set Point} {lo hi : ℝ} {a b c d u v : Point}
    (hBand : helperBand lo hi a b c d ⊆ R)
    (hu : u ∈ helperBand lo hi a b c d) (hv : v ∈ helperBand lo hi a b c d) (hUV : u.1 < v.1)
    (hStrict : (height a b u.1 < u.2 ∧ u.2 < height c d u.1) ∨
      (height a b v.1 < v.2 ∧ v.2 < height c d v.1)) : openSegment ℝ u v ⊆ interior R := by
  intro z hz
  obtain ⟨hLo,hHi,hBelow,hAbove⟩ := helperBand_chord_between hu hv hUV hStrict z hz
  exact helperBand_interior hBand hLo hHi hBelow hAbove

structure HelperChord {n : ℕ} (P : Input n) (R : Set Point) (next : Fin n → Fin n)
    (lower upper u v : Fin n) : Prop where
  increasing : (P.pt u).1 < (P.pt v).1
  active : ∀ x ∈ Set.Ioo (P.pt u).1 (P.pt v).1, spansColumn P next x lower
  band_inside : helperBand (P.pt u).1 (P.pt v).1
    (P.pt lower) (P.pt (next lower)) (P.pt upper) (P.pt (next upper)) ⊆ R
  start_in_band : P.pt u ∈ helperBand (P.pt u).1 (P.pt v).1 (P.pt lower) (P.pt (next lower)) (P.pt upper) (P.pt (next upper))
  finish_in_band : P.pt v ∈ helperBand (P.pt u).1 (P.pt v).1 (P.pt lower) (P.pt (next lower)) (P.pt upper) (P.pt (next upper))
  strict_endpoint :
    (lowerHeight P next lower (P.pt u).1 < (P.pt u).2 ∧ (P.pt u).2 < lowerHeight P next upper (P.pt u).1) ∨
    (lowerHeight P next lower (P.pt v).1 < (P.pt v).2 ∧ (P.pt v).2 < lowerHeight P next upper (P.pt v).1)

theorem HelperChord.open_inside {n : ℕ} {P : Input n} {R : Set Point} {next : Fin n → Fin n}
    {e f u v : Fin n} (h : HelperChord P R next e f u v) : openSegment ℝ (P.pt u) (P.pt v) ⊆ interior R :=
  helperBand_strict_diagonal h.band_inside h.start_in_band h.finish_in_band h.increasing h.strict_endpoint

theorem HelperChord.disjoint_of_distinct_lower {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    {e f g h u v w y : Fin n} (hNe : e ≠ g) (hFirst : HelperChord P R B.next e f u v)
    (hSecond : HelperChord P R B.next g h w y) :
    Disjoint (openSegment ℝ (P.pt u) (P.pt v)) (openSegment ℝ (P.pt w) (P.pt y)) := by
  refine Set.disjoint_left.mpr fun z hZ hW => ?_
  obtain ⟨hL1,hR1,hB1,hU1⟩ := helperBand_chord_between
    hFirst.start_in_band hFirst.finish_in_band hFirst.increasing hFirst.strict_endpoint z hZ
  obtain ⟨hL2,hR2,hB2,hU2⟩ := helperBand_chord_between
    hSecond.start_in_band hSecond.finish_in_band hSecond.increasing hSecond.strict_endpoint z hW
  have hAct1 := hFirst.active z.1 ⟨hL1,hR1⟩
  have hAct2 := hSecond.active z.1 ⟨hL2,hR2⟩
  rcases lt_or_gt_of_ne (side_heights_distinct B hGP hX hNe hAct1 hAct2) with hBelow | hAbove
  · exact Set.disjoint_left.mp disjoint_interior_frontier
      (helperBand_interior (z := (z.1, lowerHeight P B.next g z.1)) hFirst.band_inside hL1 hR1 hBelow (hB2.trans hU1))
      (S.onFrontier _ (B.outgoing g) (side_height_on_column B hX hAct2))
  · exact Set.disjoint_left.mp disjoint_interior_frontier
      (helperBand_interior (z := (z.1, lowerHeight P B.next e z.1)) hSecond.band_inside hL2 hR2 hAbove (hB1.trans hU2))
      (S.onFrontier _ (B.outgoing e) (side_height_on_column B hX hAct1))

structure HelperBandHistory {n : ℕ} (P : Input n) (R : Set Point) (next : Fin n → Fin n)
    (lower upper start : Fin n) (column : ℝ) : Prop where
  ordered : (P.pt start).1 ≤ column
  active : ∀ x ∈ Set.Ioo (P.pt start).1 column, spansColumn P next x lower
  inside : helperBand (P.pt start).1 column
    (P.pt lower) (P.pt (next lower)) (P.pt upper) (P.pt (next upper)) ⊆ R
  start_mem : P.pt start ∈ helperBand (P.pt start).1 column
    (P.pt lower) (P.pt (next lower)) (P.pt upper) (P.pt (next upper))

theorem HelperBandHistory.extend {n : ℕ} {P : Input n} {R : Set Point} {next : Fin n → Fin n}
    {e f u : Fin n} {a b : ℝ} (history : HelperBandHistory P R next e f u a) (hAB : a < b)
    (hSpans : ∀ x ∈ Set.Ico a b, spansColumn P next x e)
    (hBand : helperBand a b (P.pt e) (P.pt (next e)) (P.pt f) (P.pt (next f)) ⊆ R) :
    HelperBandHistory P R next e f u b := by
  have hUnion := helperBand_adjacent_union (a := P.pt e) (b := P.pt (next e))
    (c := P.pt f) (d := P.pt (next f)) history.ordered hAB.le
  refine ⟨history.ordered.trans hAB.le, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x < a
    · exact history.active x ⟨hx.1,h⟩
    · exact hSpans x ⟨le_of_not_gt h,hx.2⟩
  · rw [hUnion]
    exact Set.union_subset history.inside hBand
  · rw [hUnion]
    exact Or.inl history.start_mem

theorem HelperBandHistory.finish {n : ℕ} {P : Input n} {R : Set Point} {next : Fin n → Fin n}
    {e f u v : Fin n} (hHistory : HelperBandHistory P R next e f u (P.pt v).1)
    (hUV : (P.pt u).1 < (P.pt v).1)
    (hEnd : lowerHeight P next e (P.pt v).1 ≤ (P.pt v).2 ∧ (P.pt v).2 ≤ lowerHeight P next f (P.pt v).1)
    (hStrict : (lowerHeight P next e (P.pt u).1 < (P.pt u).2 ∧ (P.pt u).2 < lowerHeight P next f (P.pt u).1) ∨
      (lowerHeight P next e (P.pt v).1 < (P.pt v).2 ∧ (P.pt v).2 < lowerHeight P next f (P.pt v).1)) :
    HelperChord P R next e f u v :=
  ⟨hUV, hHistory.active, hHistory.inside, hHistory.start_mem, ⟨hUV.le,le_rfl,hEnd⟩, hStrict⟩

end
end ConvexLean.PolygonVisibility.MonotoneStatus
