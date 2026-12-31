import ConvexLean.PolygonTravel

/-! Minimum-time routes through a separating triangulation edge. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {R : Set Point} {a b p q : Point} {T : ℝ} {f : ℝ → Point}

theorem Travel.stays_in_convex_interval (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {K : Set Point} (hConvex : Convex ℝ K) (hSubset : K ⊆ R)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hStart : f s ∈ K) (hEnd : f t ∈ K) : ∀ u ∈ Set.Icc s t, f u ∈ K := by
  intro u hu
  rcases eq_or_lt_of_le hst with he | hlt
  · rwa [show u = s by linarith [hu.1,hu.2]]
  have hSee : Sees R (f s) (f t) := (hConvex.segment_subset hStart hEnd).trans hSubset
  rw [h.affine_on_visible_interval optimal hs hlt ht hu hSee]
  let k := (u-s)/(t-s)
  have hDenom : 0 < t-s := sub_pos.mpr hlt
  have hk0 : 0 ≤ k := div_nonneg (sub_nonneg.mpr hu.1) hDenom.le
  have hk1 : k ≤ 1 := (div_le_one hDenom).mpr (sub_le_sub_right hu.2 s)
  exact hConvex hStart hEnd (sub_nonneg.mpr hk1) hk0 (by ring)

/-- If a shortest route meets a visible edge, its contact times form one closed interval. -/
theorem Travel.visible_edge_contact (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U) (hSee : Sees R p q)
    (hHit : ∃ t ∈ Set.Icc 0 T, f t ∈ segment ℝ p q) :
    ∃ entry exit, entry ∈ Set.Icc 0 T ∧ exit ∈ Set.Icc 0 T ∧ entry ≤ exit ∧
      Set.Icc 0 T ∩ f ⁻¹' segment ℝ p q = Set.Icc entry exit := by
  let contact := Set.Icc 0 T ∩ f ⁻¹' segment ℝ p q
  have hCompact : IsCompact contact :=
    isCompact_Icc.inter_right ((closed_edge_segment p q).preimage h.continuous)
  have hNonempty : contact.Nonempty := by
    obtain ⟨t,ht,hEdge⟩ := hHit
    exact ⟨t,ht,hEdge⟩
  obtain ⟨entry,hEntry,hMin⟩ := hCompact.exists_isMinOn hNonempty continuous_id.continuousOn
  obtain ⟨exit,hExit,hMax⟩ := hCompact.exists_isMaxOn hNonempty continuous_id.continuousOn
  have hOrder : entry ≤ exit := isMinOn_iff.mp hMin exit hExit
  refine ⟨entry,exit,hEntry.1,hExit.1,hOrder,Set.Subset.antisymm ?_ ?_⟩
  · intro t ht
    exact ⟨isMinOn_iff.mp hMin t ht,isMaxOn_iff.mp hMax t ht⟩
  · intro t ht
    exact ⟨⟨hEntry.1.1.trans ht.1,ht.2.trans hExit.1.2⟩,
      h.stays_in_convex_interval optimal (convex_segment p q) hSee
        hEntry.1.1 hOrder hExit.1.2 hEntry.2 hExit.2 t ht⟩

/-- Cutting a closed region along an edge gives two closed regions with that common edge. -/
structure PortalSplit (R : Set Point) (p q : Point) where
  near : Set Point
  far : Set Point
  near_closed : IsClosed near
  far_closed : IsClosed far
  cover : near ∪ far = R
  shared : near ∩ far = segment ℝ p q

namespace PortalSplit

theorem near_subset (split : PortalSplit R p q) : split.near ⊆ R := by
  intro z hz
  exact split.cover ▸ (show z ∈ split.near ∪ split.far from Or.inl hz)

theorem far_subset (split : PortalSplit R p q) : split.far ⊆ R := by
  intro z hz
  exact split.cover ▸ (show z ∈ split.near ∪ split.far from Or.inr hz)

theorem edge_visible (split : PortalSplit R p q) : Sees R p q := by
  rw [Sees,← split.shared]
  exact Set.inter_subset_left.trans split.near_subset

/-- Every route between the two sides must meet their common edge. -/
theorem meets_edge (split : PortalSplit R p q) (h : Travel R a b T f) {s t : ℝ}
    (hst : s ≤ t) (hNear : f s ∈ split.near) (hFar : f t ∈ split.far) :
    ∃ u ∈ Set.Icc s t, f u ∈ segment ℝ p q := by
  have hCover : Set.Icc s t ⊆ f ⁻¹' split.near ∪ f ⁻¹' split.far := by
    intro u _
    change f u ∈ split.near ∪ split.far
    rw [split.cover]
    exact h.stays u
  obtain ⟨u,hu,hSides⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := s) (b := t))
    (f ⁻¹' split.near) (f ⁻¹' split.far)
    (split.near_closed.preimage h.continuous) (split.far_closed.preimage h.continuous)
    hCover ⟨s,Set.left_mem_Icc.mpr hst,hNear⟩ ⟨t,Set.right_mem_Icc.mpr hst,hFar⟩
  change f u ∈ split.near ∩ split.far at hSides
  exact ⟨u,hu,split.shared ▸ hSides⟩

/-- The prefix of a minimum-time route up to its first contact stays on the near side. -/
theorem first_contact (split : PortalSplit R p q) (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    (hSource : a ∈ split.near) (hTarget : b ∈ split.far) :
    ∃ entry ∈ Set.Icc 0 T, f entry ∈ segment ℝ p q ∧
      ∀ s ∈ Set.Icc 0 entry, f s ∈ split.near := by
  have hStart : f 0 ∈ split.near := h.starts.symm ▸ hSource
  have hEnd : f T ∈ split.far := h.arrivesAt.symm ▸ hTarget
  obtain ⟨entry,exit,hEntry,_,hOrder,hContact⟩ := h.visible_edge_contact optimal
    split.edge_visible (split.meets_edge h h.time_nonneg hStart hEnd)
  have hEntryEdge : f entry ∈ segment ℝ p q :=
    (show entry ∈ Set.Icc 0 T ∩ f ⁻¹' segment ℝ p q by
      rw [hContact]
      exact Set.left_mem_Icc.mpr hOrder).2
  refine ⟨entry,hEntry,hEntryEdge,?_⟩
  intro s hs
  have hSide : f s ∈ split.near ∪ split.far := split.cover.symm ▸ h.stays s
  rcases hSide with hNear | hFar
  · exact hNear
  obtain ⟨u,hu,hEdge⟩ := split.meets_edge h hs.1 hStart hFar
  have hu' : u ∈ Set.Icc entry exit := hContact ▸
    (show u ∈ Set.Icc 0 T ∩ f ⁻¹' segment ℝ p q from
      ⟨⟨hu.1,hu.2.trans (hs.2.trans hEntry.2)⟩,hEdge⟩)
  have hEq : s = entry := le_antisymm hs.2 (hu'.1.trans hu.2)
  rw [hEq]
  have hBoth : f entry ∈ split.near ∩ split.far := split.shared.symm ▸ hEntryEdge
  exact hBoth.1

/-- Inside the target triangle, a minimum-time route has a straight suffix. Minimizing
over near-side routes and their contact points gives exactly the global optimum. -/
theorem optimal_into_convex_cell (split : PortalSplit R p q) (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    (hSource : a ∈ split.near) {cell : Set Point} (hConvex : Convex ℝ cell)
    (hCell : cell ⊆ split.far) (hEdge : segment ℝ p q ⊆ cell) (hTarget : b ∈ cell) :
    ∃ entry ∈ Set.Icc 0 T, f entry ∈ segment ℝ p q ∧
      (∃ pre, Travel split.near a (f entry) entry pre) ∧
      (∀ t ∈ Set.Icc entry T, f t ∈ cell) ∧
      T = entry + euclideanDistance (f entry) b ∧
      ∀ y ∈ segment ℝ p q, ∀ U g, Travel split.near a y U g →
        T ≤ U + euclideanDistance y b := by
  obtain ⟨entry,hEntry,hEntryEdge,hNear⟩ := split.first_contact h optimal hSource (hCell hTarget)
  have hCellSubset := hCell.trans split.far_subset
  have hEnd : f T ∈ cell := h.arrivesAt.symm ▸ hTarget
  have hSee : Sees R (f entry) (f T) :=
    (hConvex.segment_subset (hEdge hEntryEdge) hEnd).trans hCellSubset
  obtain ⟨pre,hPre⟩ := h.restrictWithin hEntry.1 hNear
  rw [h.starts,sub_zero] at hPre
  have hDuration := h.distance_eq_duration_of_visible optimal hEntry.1 hEntry.2 le_rfl hSee
  rw [h.arrivesAt] at hDuration
  refine ⟨entry,hEntry,hEntryEdge,⟨pre,hPre⟩,
    h.stays_in_convex_interval optimal hConvex hCellSubset hEntry.1 hEntry.2 le_rfl
      (hEdge hEntryEdge) hEnd,by linarith,?_⟩
  intro y hy U g hg
  have hVisible : Sees R y b := (hConvex.segment_subset (hEdge hy) hTarget).trans hCellSubset
  obtain ⟨suffix,hSuffix⟩ := travel_of_segment hVisible
  have hPrefix : Travel R a y U g :=
    ⟨hg.time_nonneg,hg.starts,hg.arrives,fun t => split.near_subset (hg.stays t),hg.speed⟩
  obtain ⟨route,hRoute⟩ := hPrefix.append hSuffix
  exact optimal _ _ hRoute

end PortalSplit

end

end ConvexLean.PolygonVisibility.ParentJournal
