import ConvexLean.PolygonFunnelWindowCandidate

/-! In an event-free side interval visibility cannot change. Reaching a
tested intersection while maintaining the old state certifies an event. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem RootPaths.visible_along_event_free_prefix {v : Fin n} (F : RootPaths P R v)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo hi start : ℝ}
    (hLo : 0 ≤ lo) (hHi : hi ≤ 1) (hStart : start ∈ Set.Ioo lo hi)
    (hVisible : Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) start))
    (hNo : ∀ r ∈ Set.Ioo lo hi,
      ¬ F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r)) :
    ∀ r ∈ Set.Icc lo hi, Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) r) := by
  let p := P.pt e.1
  let q := P.pt e.2
  let point := sideParameterPoint p q
  let I := Set.Ioo lo hi
  let visible : Set ℝ := {r | Sees R (P.pt v) (point r)}
  let U := I ∩ visible
  let V := I ∩ visibleᶜ
  have hPoint : Continuous point := by unfold point sideParameterPoint; fun_prop
  have hClosed : IsClosed visible := (sees_from_closed S.closed (P.pt v)).preimage hPoint
  have hSide : segment ℝ p q ⊆ R := by
    refine (S.onFrontier e he).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hOn (r : ℝ) (hr : r ∈ I) : point r ∈ openSegment ℝ p q :=
    ⟨1-r,r,sub_pos.mpr (hr.2.trans_le hHi),hLo.trans_lt hr.1,by ring,rfl⟩
  have hUOpen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro r ⟨hr,hSeen⟩
    have hFront := S.onFrontier e he (openSegment_subset_segment ℝ _ _ (hOn r hr))
    have hNew : point r ∉ Set.range P.pt := by
      rintro ⟨w,hw⟩
      exact VisibilityTest.openSegment_nonvertex hGP (S.distinctEndpoints e he) (hOn r hr) w hw.symm
    have hNear : ∀ᶠ y in 𝓝 (point r), Sees R (point r) y → Sees R (P.pt v) y := by
      by_contra hBad
      exact hNo r hr ⟨hNew,hFront,hSeen,hBad⟩
    have hDomain : I ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    have hPull := hPoint.continuousAt.eventually hNear
    filter_upwards [hDomain,hPull] with s hs hEvent
    have hMove := ((convex_segment p q).segment_subset
      (openSegment_subset_segment ℝ _ _ (hOn r hr))
      (openSegment_subset_segment ℝ _ _ (hOn s hs))).trans hSide
    exact ⟨hs,hEvent hMove⟩
  have hVOpen : IsOpen V := isOpen_Ioo.inter hClosed.isOpen_compl
  have hDisjoint : Disjoint U V := Set.disjoint_left.mpr (by rintro r ⟨_,hU⟩ ⟨_,hV⟩; exact hV hU)
  have hCover : I ⊆ U ∪ V := by
    intro r hr
    by_cases hMem : r ∈ visible
    · exact Or.inl ⟨hr,hMem⟩
    · exact Or.inr ⟨hr,hMem⟩
  have hAll : I ⊆ visible := by
    rcases isPreconnected_Ioo.subset_or_subset hUOpen hVOpen hDisjoint hCover with hYes | hNever
    · exact fun r hr => (hYes hr).2
    · exact (Set.disjoint_left.mp hDisjoint ⟨hStart,hVisible⟩ (hNever hStart)).elim
  have hCoverClosed := closure_minimal hAll hClosed
  have hClosure : closure I = Set.Icc lo hi := closure_Ioo (hStart.1.trans hStart.2).ne
  exact hClosure ▸ hCoverClosed

/-- A gain candidate cannot be spurious before the next event of its
currently visible blocker. -/
theorem gain_candidate_is_event_at_prefix_end {v a : Fin n} (F : RootPaths P R v) (A : RootPaths P R a)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P) {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hX : (P.pt a).1 ≠ (P.pt v).1) {lo hi start s : ℝ} (hLo : 0 ≤ lo) (hHi : hi ≤ 1)
    (hStart : start ∈ Set.Ioo lo hi) (hTargetBlocker : Sees R (P.pt v) (P.pt a))
    (hVisible : Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) start))
    (hNo : ∀ r ∈ Set.Ioo lo hi,
      ¬ A.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r))
    (hHit : (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (hi,s)) :
    F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) hi) :=
  raySideIntersection_is_visibility_event S F he hX hHit hTargetBlocker
    (A.visible_along_event_free_prefix S hGP he hLo hHi hStart hVisible hNo hi
      ⟨(hStart.1.trans hStart.2).le,le_rfl⟩) hGP

/-- A loss candidate cannot be spurious before the next event of its
currently visible target. The directed target–blocker segment is certified
by lying inside the old visibility segment at the limiting position. -/
theorem loss_candidate_is_event_at_prefix_end {v a : Fin n} (F : RootPaths P R v)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P) {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hX : (P.pt a).1 ≠ (P.pt v).1) {lo hi start s : ℝ} (hLo : 0 ≤ lo) (hHi : hi ≤ 1)
    (hStart : start ∈ Set.Ioo lo hi)
    (hVisible : Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) start))
    (hNo : ∀ r ∈ Set.Ioo lo hi,
      ¬ F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r))
    (hHit : (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (hi,s)) :
    F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) hi) := by
  let x := sideParameterPoint (P.pt e.1) (P.pt e.2) hi
  have hAt : Sees R (P.pt v) x := F.visible_along_event_free_prefix S hGP he hLo hHi hStart hVisible hNo hi
    ⟨(hStart.1.trans hStart.2).le,le_rfl⟩
  obtain ⟨_,hS,hRay,_⟩ := (raySideIntersection_exact hX).mp hHit
  have hRayX : x = outwardRay (P.pt v) (P.pt a) s := hRay
  have hBlock : P.pt a ∈ segment ℝ (P.pt v) x := by
    rw [hRayX]
    exact ray_base_between hS.le
  have hLeft : Sees R (P.pt v) (P.pt a) :=
    ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hBlock).trans hAt
  have hRight : Sees R (P.pt a) x :=
    ((convex_segment _ _).segment_subset hBlock (right_mem_segment ℝ _ _)).trans hAt
  exact raySideIntersection_is_visibility_event S F he hX hHit hLeft hRight hGP

end

end ConvexLean.PolygonVisibility.ParentJournal
