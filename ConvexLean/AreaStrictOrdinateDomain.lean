import ConvexLean.AreaUpperStrictClosure

/-! The projection of a retained site's strict cell is an open interval.
Its finite boundary ordinates account for activation and deactivation
markers, even when the two affine labels are unchanged. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)

def upperOrdinateDomain (S : Set Lift) (owner : Lift) : Set ℝ :=
  {y | ∃ x, StrictSupport S owner (x, y)}

theorem strictSupportRegion_open {S : Set Lift} (hFinite : S.Finite) (owner : Lift) :
    IsOpen {q : Point | StrictSupport S owner q} := by
  let other := S \ {owner}
  have hWrite : {q : Point | StrictSupport S owner q} =
      ⋂ w ∈ other, {q : Point | value q w < value q owner} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · exact fun h w hw => h w hw.1 hw.2
    · exact fun h w hw hNe => h w ⟨hw, hNe⟩
  rw [hWrite]
  have hContinuous (w : Lift) : Continuous (fun q : Point => value q w) := by unfold value; fun_prop
  exact (hFinite.subset Set.sdiff_subset).isOpen_biInter fun w _ => isOpen_lt (hContinuous w) (hContinuous owner)

theorem upperOrdinateDomain_open {S : Set Lift} (hFinite : S.Finite) (owner : Lift) :
    IsOpen (upperOrdinateDomain S owner) := by
  have hImage : upperOrdinateDomain S owner = Prod.snd '' {q : Point | StrictSupport S owner q} := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(x, y), hx, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, by simpa only [Prod.mk.eta] using (show StrictSupport S owner q from hq)⟩
  rw [hImage]
  exact isOpenMap_snd _ (strictSupportRegion_open hFinite owner)

theorem upperOrdinateDomain_convex (S : Set Lift) (owner : Lift) : Convex ℝ (upperOrdinateDomain S owner) := by
  intro y hy z hz a b ha hb hab
  obtain ⟨x, hx⟩ := hy
  obtain ⟨w, hw⟩ := hz
  have h := strictSupportRegion_convex S owner hx hw ha hb hab
  exact ⟨a * x + b * w, h⟩

theorem upperOrdinateDomain_constant_off_frontier (S : Set Lift) (owner : Lift)
    (hFinite : S.Finite) {lo hi : ℝ} (hNo : Disjoint (Set.Ioo lo hi) (frontier (upperOrdinateDomain S owner))) :
    (Set.Ioo lo hi ⊆ upperOrdinateDomain S owner) ∨ Disjoint (Set.Ioo lo hi) (upperOrdinateDomain S owner) := by
  let domain := upperOrdinateDomain S owner
  have hDis : Disjoint domain (closure domain)ᶜ := Set.disjoint_left.mpr fun y hy hn => hn (subset_closure hy)
  have hCover : Set.Ioo lo hi ⊆ domain ∪ (closure domain)ᶜ := by
    intro y hy
    by_cases h : y ∈ domain
    · exact Or.inl h
    · apply Or.inr
      intro hc
      have hFrontier : y ∈ frontier domain := ⟨hc, fun hm => h (interior_subset hm)⟩
      exact Set.disjoint_left.mp hNo hy hFrontier
  rcases isPreconnected_Ioo.subset_or_subset (upperOrdinateDomain_open hFinite owner) isClosed_closure.isOpen_compl hDis hCover with h | h
  · exact Or.inl h
  · exact Or.inr (Set.disjoint_left.mpr fun y hy hd => h hy (subset_closure hd))

private theorem openConvex_no_middle_frontier {S : Set ℝ} (hOpen : IsOpen S) (hConvex : Convex ℝ S)
    {a b c : ℝ} (ha : a ∈ frontier S) (hb : b ∈ frontier S) (hc : c ∈ frontier S)
    (hab : a < b) (hbc : b < c) : False := by
  obtain ⟨lo, hLo, hlo⟩ := mem_closure_iff_nhds.mp ha.1 (Set.Iio b) (isOpen_Iio.mem_nhds hab)
  obtain ⟨hi, hHi, hhi⟩ := mem_closure_iff_nhds.mp hc.1 (Set.Ioi b) (isOpen_Ioi.mem_nhds hbc)
  have hB : b ∈ S := hConvex.ordConnected.out hlo hhi ⟨hLo.le, hHi.le⟩
  exact hb.2 (by rwa [hOpen.interior_eq])

theorem upperOrdinateDomain_frontier_pair {S : Set Lift} (hFinite : S.Finite) (owner : Lift) :
    ∃ lower upper : ℝ, frontier (upperOrdinateDomain S owner) ⊆ {lower, upper} := by
  let domain := upperOrdinateDomain S owner
  by_cases hEmpty : frontier domain = ∅
  · exact ⟨0, 0, by simp [domain, hEmpty]⟩
  obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp hEmpty
  by_cases hSingle : frontier domain ⊆ {a}
  · exact ⟨a, a, by simpa using hSingle⟩
  have hOther : ∃ b ∈ frontier domain, b ≠ a := by
    by_contra! h
    exact hSingle (fun b hb => h b hb)
  obtain ⟨b, hb, hDiff⟩ := hOther
  let lo := min a b
  let hi := max a b
  have hEnds : lo ∈ frontier domain ∧ hi ∈ frontier domain := by
    rcases le_total a b with h | h
    · exact ⟨by simpa [lo, min_eq_left h] using ha, by simpa [hi, max_eq_right h] using hb⟩
    · exact ⟨by simpa [lo, min_eq_right h] using hb, by simpa [hi, max_eq_left h] using ha⟩
  have hOrd : lo < hi := min_lt_max.mpr hDiff.symm
  refine ⟨lo, hi, fun y hy => ?_⟩
  by_contra hNe
  have hNot (a b c : ℝ) (ha : a ∈ frontier domain) (hb : b ∈ frontier domain) (hc : c ∈ frontier domain)
      (hab : a < b) (hbc : b < c) :=
    openConvex_no_middle_frontier (upperOrdinateDomain_open hFinite owner) (upperOrdinateDomain_convex S owner) ha hb hc hab hbc
  have hDiffs : y ≠ lo ∧ y ≠ hi := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hNe
  rcases lt_or_gt_of_ne hDiffs.1 with h | h
  · exact hNot y lo hi hy hEnds.1 hEnds.2 h hOrd
  · rcases lt_or_gt_of_ne hDiffs.2 with h' | h'
    · exact hNot lo y hi hEnds.1 hy hEnds.2 h h'
    · exact hNot lo hi y hEnds.1 hEnds.2 hy hOrd h'

end ConvexLean.AreaEnvelope
