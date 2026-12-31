import ConvexLean.PolygonMonotoneLowerContact

/-! A stable pair of boundary edges bounds a convex region usable by a helper diagonal. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

def helperBand (lo hi : ℝ) (p q a b : Point) : Set Point :=
  {z | lo ≤ z.1 ∧ z.1 ≤ hi ∧ height p q z.1 ≤ z.2 ∧ z.2 ≤ height a b z.1}

theorem helperBand_convex (lo hi : ℝ) (p q a b : Point) : Convex ℝ (helperBand lo hi p q a b) := by
  rintro u ⟨huLo, huHi, huLower, huUpper⟩ v ⟨hvLo, hvHi, hvLower, hvUpper⟩ r s hr hs hsum
  change lo ≤ r*u.1+s*v.1 ∧ r*u.1+s*v.1 ≤ hi ∧
    height p q (r*u.1+s*v.1) ≤ r*u.2+s*v.2 ∧ r*u.2+s*v.2 ≤ height a b (r*u.1+s*v.1)
  rw [height_affine _ _ _ _ _ _ hsum, height_affine _ _ _ _ _ _ hsum]
  refine ⟨?_, ?_, add_le_add (mul_le_mul_of_nonneg_left huLower hr) (mul_le_mul_of_nonneg_left hvLower hs),
    add_le_add (mul_le_mul_of_nonneg_left huUpper hr) (mul_le_mul_of_nonneg_left hvUpper hs)⟩
  · calc
      lo = r*lo+s*lo := by rw [← add_mul, hsum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left huLo hr) (mul_le_mul_of_nonneg_left hvLo hs)
  · calc
      _ ≤ r*hi+s*hi := add_le_add (mul_le_mul_of_nonneg_left huHi hr) (mul_le_mul_of_nonneg_left hvHi hs)
      _ = hi := by rw [← add_mul, hsum, one_mul]

theorem helperBand_subset_region (hLeft : S.LeftNeighborhood) {e : Fin n × Fin n}
    (he : e ∈ S.sides) {lo hi : ℝ} (hWidth : lo < hi) (a b : Point)
    (hLower : ∀ x ∈ Set.Ioo lo hi, (P.pt e.1).1 < x ∧ x < (P.pt e.2).1)
    (hUpper : ∀ x ∈ Set.Ioo lo hi, (x, height a b x) ∈ frontier R)
    (hGap : ∀ x ∈ Set.Ioo lo hi, height (P.pt e.1) (P.pt e.2) x < height a b x)
    (hClear : ∀ x ∈ Set.Ioo lo hi, ∀ y, height (P.pt e.1) (P.pt e.2) x < y → y < height a b x → (x,y) ∉ frontier R) :
    helperBand lo hi (P.pt e.1) (P.pt e.2) a b ⊆ R := by
  let p := P.pt e.1
  let q := P.pt e.2
  let band := helperBand lo hi p q a b
  have hFront := show frontier R ⊆ R from fun z hz => S.closed.closure_eq ▸ frontier_subset_closure hz
  have hInside (z : Point) (hz : z ∈ band) (hx : z.1 ∈ Set.Ioo lo hi) : z ∈ R := by
    have hzLower : height p q z.1 ≤ z.2 := hz.2.2.1
    have hzUpper : z.2 ≤ height a b z.1 := hz.2.2.2
    rcases lt_or_eq_of_le hzLower with hStrict | hLow
    · rcases lt_or_eq_of_le hzUpper with hHigh | hTop
      · exact interior_subset (vertical_interval_above_lower_side hLeft he (hLower _ hx).1 (hLower _ hx).2
          hStrict (fun t ht hb => hClear _ hx t ht (hb.trans_lt hHigh)))
      · exact hFront (show z ∈ frontier R from (Prod.ext rfl hTop.symm : (z.1,height a b z.1) = z) ▸ hUpper _ hx)
    · have hAX := (hLower _ hx).1
      have hXB := (hLower _ hx).2
      have hOn : (z.1,height p q z.1) ∈ segment ℝ p q :=
        vertical_section_mem (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          (hAX.trans hXB) hAX.le hXB.le
      exact hFront ((Prod.ext rfl hLow : (z.1,height p q z.1) = z) ▸ S.onFrontier e he hOn)
  let mid := (lo+hi)/2
  have hMid : mid ∈ Set.Ioo lo hi := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let z : Point := (mid,(height p q mid + height a b mid)/2)
  have hz : z ∈ band := by
    have hD := hGap mid hMid
    exact ⟨hMid.1.le, hMid.2.le, by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  intro u hu
  have hSegment : openSegment ℝ u z ⊆ R := by
    rintro v ⟨r,s,hr,hs,hSum,rfl⟩
    have hV : r • u+s • z ∈ band := helperBand_convex lo hi p q a b hu hz hr.le hs.le hSum
    apply hInside _ hV
    change lo < r*u.1+s*mid ∧ r*u.1+s*mid < hi
    have hl : lo = r*lo+s*lo := by rw [← add_mul,hSum,one_mul]
    have hh : hi = r*hi+s*hi := by rw [← add_mul,hSum,one_mul]
    exact ⟨hl.trans_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.1 hr.le) (mul_lt_mul_of_pos_left hMid.1 hs)),
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.2.1 hr.le) (mul_lt_mul_of_pos_left hMid.2 hs)).trans_eq hh.symm⟩
  exact closure_minimal hSegment S.closed (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))

end
end ConvexLean.PolygonVisibility.MonotoneStatus
