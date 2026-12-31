import ConvexLean.PolygonFunnelFanOrder
import ConvexLean.PolygonFunnelLossAdjacency
import ConvexLean.PolygonFunnelKineticIntervals
import ConvexLean.PolygonFunnelSideAgenda

/-! Any first event on a side is present either in a visible blocker's
child index or in an adjacent pair of the current visible fan. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem fan_membership_at_stable_time (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start t : ℝ} (hLo : 0 ≤ lo) (hHi : hi ≤ 1) (hStart : start ∈ Set.Ioo lo hi) (ht : t ∈ Set.Ioo lo hi)
    (active : List (Fin n)) (hActive : ∀ v, v ∈ active ↔ Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) start))
    (hNo : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r)) :
    ∀ v, v ∈ active ↔ Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) t) := by
  intro v
  rw [hActive]
  exact ⟨fun h => (trees v).visible_along_event_free_prefix S hGP he hLo hHi hStart h (hNo v) t ⟨ht.1.le,ht.2.le⟩,
    fun h => (trees v).visible_along_event_free_prefix S hGP he hLo hHi ht h (hNo v) start ⟨hStart.1.le,hStart.2.le⟩⟩

private theorem source_suffix_has_positive_turn {a p q : Point} {lo : ℝ} (hLo : lo < 1)
    (hTurn : 0 < orient a p q) : 0 < orient a (sideParameterPoint p q lo) q := by
  have hOrientation : orient a (sideParameterPoint p q lo) q = (1-lo)*orient a p q := by
    unfold sideParameterPoint orient
    change ((1-lo)*p.1+lo*q.1-a.1)*(q.2-a.2)-((1-lo)*p.2+lo*q.2-a.2)*(q.1-a.1) = _
    ring
  rw [hOrientation]
  exact mul_pos (sub_pos.mpr hLo) hTurn

theorem first_side_event_has_gain_or_adjacent_loss_candidate (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start : ℝ} (hLo : 0 ≤ lo) (hHi : hi ∈ Set.Ioo (0 : ℝ) 1) (hStart : start ∈ Set.Ioo lo hi)
    (active : List (Fin n)) (parents : ParentMap n)
    (hActive : ∀ v, v ∈ active ↔ Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) start))
    (hParents : ∀ v, ∃ a, (trees v).IsAnchor a (sideParameterPoint (P.pt e.1) (P.pt e.2) start) ∧
      (trees v).anchorHop a = parents v)
    (hSorted : active.Pairwise (fun u v =>
      visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) start) u <
        visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) start) v))
    (hNo : ∀ w r, r ∈ Set.Ioo lo hi → ¬ (trees w).BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r))
    {v : Fin n} (hEvent : (trees v).BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) hi)) :
    ∃ a s, v ≠ a ∧
      (raySideIntersection (P.pt v) (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) lo) (P.pt e.2)).out =
        some ((hi-lo)/(1-lo),s) ∧
      ((a ∈ active ∧ parents v = some a ∧
          0 < orient (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) lo) (P.pt e.2)) ∨
        ((v,a) ∈ MeetingTree.neighbors active ∨ (a,v) ∈ MeetingTree.neighbors active)) := by
  let p := P.pt e.1
  let q := P.pt e.2
  let point := sideParameterPoint p q
  obtain ⟨a,hVA,hPath,s,hHit,hReached⟩ := (boundaryVisibilityEvent_iff_reached_ray_candidate (trees v) S hLeft
    hCompact hOutside hGP hX he hHi).mp hEvent
  have hVX : (P.pt a).1 ≠ (P.pt v).1 := fun h => hVA (hX h).symm
  obtain ⟨_,hs,hRay,_⟩ := (raySideIntersection_exact hVX).mp hHit
  have hRay' : point hi = outwardRay (P.pt v) (P.pt a) s := hRay
  have hReached' : Sees R (P.pt a) (outwardRay (P.pt v) (P.pt a) s) := hRay' ▸ hReached
  have hTarget := (trees v).visible_of_first_hop (u := a) (r := a) (by simp [RootPaths.anchorHop,hPath])
  have hOpen : point hi ∈ openSegment ℝ p q := ⟨1-hi,hi,sub_pos.mpr hHi.2,hHi.1,by ring,rfl⟩
  have hTurnA : 0 < orient (P.pt a) p q := reached_ray_hit_has_positive_side_turn S hLeft he hVX hHit hReached
  have hHeightA : 0 < orient p q (P.pt a) := by rwa [← orient_cycle]
  have hHeightV : 0 < orient p q (P.pt v) := by
    have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hOpen)
    rw [hRay',height_outward] at hZero
    by_contra! hBad
    have hPos := add_pos hHeightA (mul_pos hs (sub_pos.mpr (hBad.trans_lt hHeightA)))
    exact hPos.ne' hZero
  have hU : v ≠ e.1 ∧ v ≠ e.2 := by
    constructor
    · intro h
      rw [h] at hHeightV
      simp [p,q,orient] at hHeightV
    · intro h
      rw [h] at hHeightV
      simp [p,q,orient,mul_comm] at hHeightV
  have hV : a ≠ e.1 ∧ a ≠ e.2 := by
    constructor
    · intro h
      rw [h] at hHeightA
      simp [p,q,orient] at hHeightA
    · intro h
      rw [h] at hHeightA
      simp [p,q,orient,mul_comm] at hHeightA
  have hSuffix := side_ray_hit_restrict_suffix hVX (hStart.1.trans hStart.2) hHi.2 hHit
  refine ⟨a,s,hVA,hSuffix,?_⟩
  have hNo' (w : Fin n) (r : ℝ) (hr : r ∈ Set.Ioo lo hi) : ¬ (trees w).BoundaryVisibilityEvent (point r) := hNo w r hr
  have hSeenVHi : Sees R (P.pt v) (point hi) := hEvent.2.2.1
  have hURev : Sees R (point hi) (P.pt v) := by rw [Sees,segment_symm]; exact hSeenVHi
  have hVRev : Sees R (point hi) (P.pt a) := by rw [Sees,segment_symm]; exact hReached
  have hNearLoss := loss_pair_adjacent_near_event S hLeft hGP hX hVA he hU hV hs hRay' hOpen hURev hVRev
  have hNearA := (trees a).blocker_stays_visible S hLeft hCompact hGP hVA hs hReached'
  have hNearA' : ∀ᶠ y in 𝓝 (point hi), Sees R (point hi) y → Sees R (P.pt a) y := by rw [hRay']; exact hNearA
  have hCont : Continuous point := by unfold point sideParameterPoint; fun_prop
  have hNearHop := (trees v).first_hop_around_window S hLeft B hGP hX hCompact hOutside hVA he hHit hTarget hReached
  have hNearVisible := (windowVisibilityAfter_verified S hLeft B hGP hX hVA he hHit hTarget hReached).2
  have hAll := ((hCont.continuousAt.eventually hNearLoss).and (hCont.continuousAt.eventually hNearA')).and
    (hNearHop.and hNearVisible)
  have hCl : hi ∈ closure (Set.Ioo lo hi) := by
    rw [closure_Ioo (hStart.1.trans hStart.2).ne]
    exact ⟨(hStart.1.trans hStart.2).le,le_rfl⟩
  obtain ⟨r,⟨⟨hAdj,hBlocker⟩,hHop,hVis⟩,hr⟩ := mem_closure_iff_nhds.mp hCl _ hAll
  have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hLo.trans_lt hr.1,hr.2.trans hHi.2⟩
  have hRopen : point r ∈ openSegment ℝ p q := ⟨1-r,r,sub_pos.mpr hr'.2,hr'.1,by ring,rfl⟩
  have hSide : segment ℝ p q ⊆ R := by
    refine (S.onFrontier _ he).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hMove : Sees R (point hi) (point r) :=
    ((convex_segment p q).segment_subset (openSegment_subset_segment ℝ _ _ hOpen)
      (openSegment_subset_segment ℝ _ _ hRopen)).trans hSide
  have hActiveR := fan_membership_at_stable_time trees S hGP he hLo hHi.2.le hStart hr active hActive hNo
  have hSeenA : Sees R (P.pt a) (point r) := hBlocker hMove
  have haActive := (hActiveR a).mpr hSeenA
  let after := (windowVisibilityAfter B v a q).out
  cases hDecision : after with
  | false =>
    have hBefore : Sees R (P.pt v) (point r) := (hVis hr' hr.2.ne).mpr (Or.inr ⟨hr.2,hDecision⟩)
    have hvActive := (hActiveR v).mpr hBefore
    have hSortedR := visible_fan_order_stays_sorted trees S hLeft hGP hX he hLo hHi.2.le hStart hr active
      (fun w hw => (hActive w).mp hw) (fun w _ => hNo w) hSorted
    have hNoCollinear : orient (point r) (P.pt v) (P.pt a) ≠ 0 := by
      rw [orient_cycle]
      exact side_ray_transverse_at_other_parameter hVX hHit hr.2.ne
    exact Or.inr (hAdj hRopen hNoCollinear active hSortedR
      (fun w hw => by rw [Sees,segment_symm]; exact (hActiveR w).mp hw) hvActive haActive)
  | true =>
    obtain ⟨w,hw⟩ := (trees v).anchor_on_visible_side S hLeft hCompact he (openSegment_subset_segment ℝ _ _ hRopen)
    obtain ⟨u,hu,huParent⟩ := hParents v
    have hStable := (trees v).first_hop_constant_between_visibility_events S hLeft hCompact hOutside hGP hX he
      hLo hHi.2.le hStart hr (hNo' v) hu hw
    have hPre : (trees v).anchorHop w = some a := by
      have hHopW := hHop hr' hr.2.ne w hw
      have hDecision' : (windowVisibilityAfter B v a (P.pt e.2)).out = true := hDecision
      simpa only [ite_eq_left hr.2,hDecision',ite_true] using hHopW
    have hParent : parents v = some a := huParent.symm.trans (hStable.trans hPre)
    exact Or.inl ⟨haActive,hParent,source_suffix_has_positive_turn (hStart.1.trans (hStart.2.trans hHi.2)) hTurnA⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
