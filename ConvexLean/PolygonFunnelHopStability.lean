import ConvexLean.PolygonFunnelHopWindows

/-! A single branch label persists locally along visible motion unless
different anchored routes already tie at the current point. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

theorem RootPaths.route_through_visible_anchor (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {a : Fin n} {x : Point} (hSee : Sees R (P.pt a) x) :
    ∃ f, Travel R (P.pt root) x (F.anchorScore a x) f := by
  have hRoot : P.pt root ∈ R := by
    simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices root)
  obtain ⟨pre,hPre,_,_⟩ := F.minimum_route_visits_support S hLeft hCompact a hRoot
  obtain ⟨last,hLast⟩ := travel_of_segment hSee
  exact hPre.append hLast

theorem RootPaths.anchor_on_visible_side (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {x : Point} (hx : x ∈ segment ℝ (P.pt e.1) (P.pt e.2)) :
    ∃ a, F.IsAnchor a x := by
  have hSide : segment ℝ (P.pt e.1) (P.pt e.2) ⊆ R := by
    refine (S.onFrontier _ he).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hSee : Sees R (P.pt e.1) x :=
    ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hx).trans hSide
  obtain ⟨f,hF⟩ := F.route_through_visible_anchor S hLeft hCompact hSee
  exact F.anchor_exists S hLeft hCompact hF

/-- A finite family containing every anchor at the current point also
contains every anchor after sufficiently short visible motion. -/
theorem RootPaths.anchors_stay_in_local_family (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {x : Point} {a : Fin n} (ha : F.IsAnchor a x)
    {allowed : Fin n → Prop} (hFamily : ∀ b, F.IsAnchor b x → allowed b) :
    ∀ᶠ y in 𝓝 x, Sees R x y → ∀ b, F.IsAnchor b y → allowed b := by
  obtain ⟨pre,hPre⟩ := F.route_through_visible_anchor S hLeft hCompact ha.1
  have hLocal (b : Fin n) :
      ∀ᶠ y in 𝓝 x, Sees R x y → F.IsAnchor b y → allowed b := by
    by_cases hAllowed : allowed b
    · exact Filter.Eventually.of_forall (fun _ _ _ => hAllowed)
    by_cases hSeen : Sees R (P.pt b) x
    · have hStrict : F.anchorScore a x < F.anchorScore b x := by
        apply lt_of_le_of_ne (ha.2 b hSeen)
        intro he
        exact hAllowed (hFamily b ⟨hSeen,fun c hc => he ▸ ha.2 c hc⟩)
      have hCont : Continuous (fun y => F.anchorScore a x+euclideanDistance x y) := by
        unfold euclideanDistance
        fun_prop
      have hGap : {y | F.anchorScore a x+euclideanDistance x y < F.anchorScore b y} ∈ 𝓝 x :=
        (isOpen_lt hCont (F.anchorScore_continuous b)).mem_nhds
          (by simpa [euclideanDistance] using hStrict)
      filter_upwards [hGap] with y hy hSee hAnchor
      obtain ⟨last,hLast⟩ := travel_of_segment hSee
      obtain ⟨route,hRoute⟩ := hPre.append hLast
      exact ((not_lt_of_ge (F.anchor_lower_bound S hLeft hCompact hAnchor hRoute)) hy).elim
    · have hGap : {y | Sees R (P.pt b) y}ᶜ ∈ 𝓝 x :=
        (sees_from_closed S.closed (P.pt b)).isOpen_compl.mem_nhds hSeen
      filter_upwards [hGap] with y hy _ hAnchor
      exact (hy hAnchor.1).elim
  exact (finite_eventually Finset.univ
    (fun b y => Sees R x y → F.IsAnchor b y → allowed b)
    (fun b _ => hLocal b)).mono (fun y hy hSee b hAnchor => hy b (Finset.mem_univ _) hSee hAnchor)

/-- Following any sufficiently short visible motion, the anchor hop
cannot change to a different branch without a tie at the current point. -/
theorem RootPaths.anchorHop_stable_near (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {x : Point} {a : Fin n} (ha : F.IsAnchor a x)
    (hConsensus : ∀ b, F.IsAnchor b x → F.anchorHop b = F.anchorHop a) :
    ∀ᶠ y in 𝓝 x, Sees R x y → ∀ b, F.IsAnchor b y → F.anchorHop b = F.anchorHop a :=
  F.anchors_stay_in_local_family S hLeft hCompact ha hConsensus

end

end ConvexLean.PolygonVisibility.ParentJournal
