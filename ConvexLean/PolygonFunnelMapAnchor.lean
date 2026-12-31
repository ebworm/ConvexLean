import ConvexLean.PolygonFunnelSharedPlan
import ConvexLean.FiniteStability

/-! The full shortest-path map uses a finite set of last-vertex anchors
even for targets in the relative interior of a boundary edge. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def RootPaths.anchorScore (F : RootPaths P R root) (v : Fin n) (x : Point) : ℝ :=
  walkDistance P root (F.paths v)+euclideanDistance (P.pt v) x

def RootPaths.IsAnchor (F : RootPaths P R root) (v : Fin n) (x : Point) : Prop :=
  Sees R (P.pt v) x ∧ ∀ u, Sees R (P.pt u) x → F.anchorScore v x ≤ F.anchorScore u x

/-- The last vertex reached by a genuine continuous shortest path is an
anchor, and its score is the optimal travel time. -/
theorem RootPaths.anchor_of_minimum_travel (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {x : Point} {T : ℝ} {f : ℝ → Point} (h : Travel R (P.pt root) x T f)
    (hOpt : ∀ U g, Travel R (P.pt root) x U g → T ≤ U) :
    ∃ v, F.IsAnchor v x ∧ F.anchorScore v x = T := by
  let hits : Set ℝ := {s | s ∈ Set.Icc 0 T ∧ f s ∈ Set.range P.pt}
  have hFinite : hits.Finite := ((Set.finite_range P.pt).subset (show f '' hits ⊆ Set.range P.pt by
    rintro _ ⟨s,hs,rfl⟩
    exact hs.2)).of_finite_image (h.injectiveOn_time hOpt |>.mono (fun _ hs => hs.1))
  have hNonempty : hits.Nonempty := ⟨0,⟨le_rfl,h.time_nonneg⟩,root,h.starts.symm⟩
  obtain ⟨s,hs,hLast⟩ := hFinite.isCompact.exists_isMaxOn hNonempty continuous_id.continuousOn
  obtain ⟨v,hv⟩ := hs.2
  have hNonvertex : ∀ u ∈ Set.Ioo s T, ∀ w, f u ≠ P.pt w := by
    intro u hu w he
    have hIn : u ∈ hits := ⟨⟨hs.1.1.trans hu.1.le,hu.2.le⟩,w,he.symm⟩
    exact (not_lt_of_ge (hLast hIn)) hu.1
  have hSee : Sees R (P.pt v) x := by
    rcases lt_or_eq_of_le hs.1.2 with hStrict | hEq
    · have hVis := travel_visible_between_bends S hLeft h hOpt hs.1.1 hStrict le_rfl hNonvertex
      rwa [← hv,h.arrivesAt] at hVis
    · rw [hEq,h.arrivesAt] at hv
      rw [hv,Sees,segment_same]
      exact Set.singleton_subset_iff.mpr (h.arrivesAt ▸ h.stays T)
  have hDuration : euclideanDistance (P.pt v) x = T-s := by
    have hLocalSee : Sees R (f s) (f T) := by rwa [← hv,h.arrivesAt]
    have he := h.distance_eq_duration_of_visible hOpt hs.1.1 hs.1.2 le_rfl hLocalSee
    rwa [← hv,h.arrivesAt] at he
  obtain ⟨pre,hPre⟩ := h.restrict (s := 0) hs.1.1
  rw [h.starts,← hv,sub_zero] at hPre
  obtain ⟨last,hSuffix⟩ := travel_of_segment hSee
  have hOptPre (U : ℝ) (g : ℝ → Point) (hG : Travel R (P.pt root) (P.pt v) U g) : s ≤ U := by
    obtain ⟨w,hw⟩ := hG.append hSuffix
    exact (show s ≤ U by linarith only [hOpt _ _ hw,hDuration])
  obtain ⟨path,hPath,hLen⟩ := vertexWalk_of_minimum_travel S hLeft hPre hOptPre
  have hCost₁ := (F.shortest v path hPath).trans_eq hLen
  have hRootIn : P.pt root ∈ R := h.starts ▸ h.stays 0
  obtain ⟨g,hG,_,_⟩ := F.minimum_route_visits_support S hLeft hCompact v hRootIn
  have hCost₂ := hOptPre _ g hG
  have hScore : F.anchorScore v x = T := by unfold RootPaths.anchorScore; linarith only [hCost₁,hCost₂,hDuration]
  refine ⟨v,⟨hSee,?_⟩,hScore⟩
  intro u hu
  obtain ⟨uPath,huPath,_,_⟩ := F.minimum_route_visits_support S hLeft hCompact u hRootIn
  obtain ⟨uLast,huLast⟩ := travel_of_segment hu
  obtain ⟨route,hRoute⟩ := huPath.append huLast
  rw [hScore]
  exact hOpt _ _ hRoute

theorem RootPaths.anchor_exists (F : RootPaths P R root) (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) {x : Point} {U : ℝ} {g : ℝ → Point}
    (hReach : Travel R (P.pt root) x U g) : ∃ v, F.IsAnchor v x := by
  obtain ⟨T,f,hOpt,hMinimum⟩ := travel_exists_minimum hCompact hReach
  obtain ⟨v,hAnchor,_⟩ := F.anchor_of_minimum_travel S hLeft hCompact hOpt hMinimum
  exact ⟨v,hAnchor⟩

theorem sees_from_closed (hR : IsClosed R) (a : Point) : IsClosed {x | Sees R a x} := by
  let A : Set Point := ⋂ k : Set.Icc (0 : ℝ) 1, {x | (1-k.val) • a+k.val • x ∈ R}
  have hA : {x | Sees R a x} = A := by
    ext x
    constructor
    · intro h
      apply Set.mem_iInter.mpr
      intro k
      exact h ⟨1-k.val,k.val,sub_nonneg.mpr k.property.2,k.property.1,by ring,rfl⟩
    · intro h y hy
      obtain ⟨u,v,hu,hv,hSum,rfl⟩ := hy
      have hVal : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv,by linarith⟩
      have hh := Set.mem_iInter.mp h (⟨v,hVal⟩ : Set.Icc (0 : ℝ) 1)
      change (1-v) • a+v • x ∈ R at hh
      rwa [show 1-v = u by linarith] at hh
  rw [hA]
  apply isClosed_iInter
  intro k
  exact hR.preimage (by fun_prop : Continuous (fun x : Point => (1-k.val) • a+k.val • x))

theorem RootPaths.anchorScore_continuous (F : RootPaths P R root) (v : Fin n) :
    Continuous (F.anchorScore v) := by
  unfold RootPaths.anchorScore euclideanDistance
  fun_prop

def RootPaths.IsStrictAnchor (F : RootPaths P R root) (v : Fin n) (x : Point) : Prop :=
  Sees R (P.pt v) x ∧ ∀ u, u ≠ v → Sees R (P.pt u) x → F.anchorScore v x < F.anchorScore u x

/-- Score comparisons at a strict anchor remain valid nearby. The only
additional condition is that the same anchor still sees the query point. -/
theorem RootPaths.strict_anchor_stable (F : RootPaths P R root) (hClosed : IsClosed R)
    {a : Fin n} {x : Point} (h : F.IsStrictAnchor a x) :
    ∀ᶠ y in 𝓝 x, Sees R (P.pt a) y → F.IsStrictAnchor a y := by
  have near (u : Fin n) :
      ∀ᶠ y in 𝓝 x, u ≠ a → Sees R (P.pt u) y → F.anchorScore a y < F.anchorScore u y := by
    by_cases hNe : u = a
    · exact Filter.Eventually.of_forall (fun _ hg => (hg hNe).elim)
    by_cases hVisible : Sees R (P.pt u) x
    · have hEvent : {y | F.anchorScore a y < F.anchorScore u y} ∈ 𝓝 x :=
        (isOpen_lt (F.anchorScore_continuous a) (F.anchorScore_continuous u)).mem_nhds (h.2 _ hNe hVisible)
      filter_upwards [hEvent] with y hy
      exact fun _ _ => hy
    · have hEvent : {y | Sees R (P.pt u) y}ᶜ ∈ 𝓝 x :=
        (sees_from_closed hClosed (P.pt u)).isOpen_compl.mem_nhds hVisible
      filter_upwards [hEvent] with y hy
      exact fun _ hSeen => (hy hSeen).elim
  exact (finite_eventually Finset.univ
    (fun u y => u ≠ a → Sees R (P.pt u) y → F.anchorScore a y < F.anchorScore u y)
    (fun u _ => near u)).mono (fun y hy hSeen => ⟨hSeen,fun u => hy u (Finset.mem_univ _)⟩)

/-- The anchor score is a lower bound for every feasible continuous
route to its query point. -/
theorem RootPaths.anchor_lower_bound (F : RootPaths P R root) (S : PolygonSides P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {a : Fin n} {x : Point} (h : F.IsAnchor a x) {U : ℝ} {g : ℝ → Point}
    (hRoute : Travel R (P.pt root) x U g) : F.anchorScore a x ≤ U := by
  obtain ⟨T,f,hF,hMin⟩ := travel_exists_minimum hCompact hRoute
  obtain ⟨b,hAnchor,hScore⟩ := F.anchor_of_minimum_travel S hLeft hCompact hF hMin
  exact ((h.2 b hAnchor.1).trans_eq hScore).trans (hMin U g hRoute)

end

end ConvexLean.PolygonVisibility.ParentJournal
