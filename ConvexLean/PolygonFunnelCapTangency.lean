import ConvexLean.PolygonFunnelRightBinary

/-! Local tangent tests determine a supporting line, and convexity
prevents the opposite cap from blocking its forward segment. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

/-- The two signed tangent tests at a reflex corner imply support for its
whole adjacent supporting wedge. -/
theorem reflex_tangent_support {a v b t w : Point}
    (hReflex : orient a v b < 0) (hIncoming : orient a v t < 0) (hOutgoing : 0 < orient v b t)
    (hFirst : orient a v w ≤ 0) (hSecond : orient v b w ≤ 0) :
    orient v t w ≤ 0 := by
  have hEq : orient v t w*(-orient a v b) =
      orient v b t*orient a v w+(-orient a v t)*orient v b w := by unfold orient; ring
  have hNonpos := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hOutgoing.le hFirst)
    (mul_nonpos_of_nonneg_of_nonpos (neg_pos.mpr hIncoming).le hSecond)
  rw [← hEq] at hNonpos
  by_contra! hBad
  exact (not_lt_of_ge hNonpos) (mul_pos hBad (neg_pos.mpr hReflex))

private theorem between_original_and_extension {y v z w : Point}
    (hv : v ∈ openSegment ℝ y z) (hw : w ∈ openSegment ℝ v z) :
    v ∈ segment ℝ y w := by
  obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hv
  obtain ⟨u,k,hu,hk,hSum',rfl⟩ := hw
  let e := u*t+k
  have hE : 0 < e := add_pos (mul_pos hu ht) hk
  have hTle : t ≤ e := by
    have hDrop := mul_nonneg hk.le (show 0 ≤ 1-t by linarith)
    dsimp only [e]
    nlinarith only [hDrop, show u*t+k*t=t by linear_combination t*hSum']
  let r := t/e
  have hr : 0 ≤ r := div_nonneg ht.le hE.le
  have hr₁ : r ≤ 1 := (div_le_one hE).mpr hTle
  have hMix : u • (s • y+t • z)+k • z = (u*s) • y+e • z := by
    rw [smul_add,smul_smul,smul_smul,add_assoc,← add_smul]
  have hMixSum : u*s+e=1 := by dsimp only [e]; linear_combination u*hSum+hSum'
  have hrE : r*e = t := div_mul_cancel₀ _ hE.ne'
  have hFirst : 1-r+r*(u*s) = s := by
    nlinarith only [hrE,hSum,show r*(u*s)+r*e=r by linear_combination r*hMixSum]
  refine ⟨1-r,r,sub_nonneg.mpr hr₁,hr,by ring,?_⟩
  rw [hMix,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul,hFirst,hrE]

/-- If a convex blocker contains a point behind the candidate but excludes
the candidate, it cannot meet the candidate's forward chord. -/
theorem convex_cap_cannot_block_after {cap : Set Point} (hConvex : Convex ℝ cap)
    {y v z : Point} (hy : y ∈ cap) (hv : v ∉ cap) (hBetween : v ∈ openSegment ℝ y z) :
    openSegment ℝ v z ⊆ capᶜ := by
  intro w hw hIn
  exact hv (hConvex.segment_subset hy hIn (between_original_and_extension hBetween hw))

end

end ConvexLean.PolygonVisibility.ParentJournal
