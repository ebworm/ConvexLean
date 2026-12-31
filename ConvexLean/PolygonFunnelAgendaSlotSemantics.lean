import ConvexLean.PolygonFunnelAgendaTransition
import ConvexLean.PolygonFunnelFanBefore
import ConvexLean.PolygonFunnelAgendaExactCoverage

/-! At the first event time, geometry identifies the gain slot or the
earlier ray of the adjacent loss pair. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Topology

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem visibleSuccessor_split {active : List (Fin n)} {u v : Fin n}
    (h : visibleSuccessor u active = some v) : ∃ before after, active = before++u::v::after := by
  induction active with
  | nil => cases h
  | cons a tail ih =>
    by_cases he : u = a
    · subst a
      rw [visibleSuccessor,ite_eq_left rfl] at h
      cases tail with
      | nil => cases h
      | cons b tail =>
        have hb : b = v := Option.some.inj h
        subst b
        exact ⟨[],tail,rfl⟩
    · rw [visibleSuccessor,ite_eq_right he] at h
      obtain ⟨before,after,hSplit⟩ := ih h
      exact ⟨a::before,after,congrArg (a::·) hSplit⟩

private theorem window_old_parent {v : Fin n} (F : RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start : ℝ} (hLo : 0 ≤ lo) (hHi : hi < 1) (hStart : start ∈ Set.Ioo lo hi)
    (hNo : ∀ r ∈ Set.Ioo lo hi, ¬ F.BoundaryVisibilityEvent (boundarySidePoint P e r))
    {w a : Fin n} (hAnchor : F.IsAnchor w (boundarySidePoint P e start)) (hNe : v ≠ a) {s : ℝ}
    (hHit : (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (hi,s))
    (hArc : Sees R (P.pt v) (P.pt a)) (hReach : Sees R (P.pt a) (boundarySidePoint P e hi)) :
    F.anchorHop w = if (windowVisibilityAfter B v a (P.pt e.2)).out then some a else none := by
  have hNear := F.first_hop_around_window S hLeft B hGP hX hCompact hOutside hNe he hHit hArc hReach
  dsimp only at hNear
  have hCl : hi ∈ closure (Set.Ioo lo hi) := by
    rw [closure_Ioo (hStart.1.trans hStart.2).ne]
    exact ⟨(hStart.1.trans hStart.2).le,le_rfl⟩
  obtain ⟨r,hNearHop,hr⟩ := mem_closure_iff_nhds.mp hCl _ hNear
  have hDomain : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hLo.trans_lt hr.1,hr.2.trans hHi⟩
  have hSegment : boundarySidePoint P e r ∈ segment ℝ (P.pt e.1) (P.pt e.2) :=
    ⟨1-r,r,sub_nonneg.mpr hDomain.2.le,hDomain.1.le,by ring,rfl⟩
  obtain ⟨b,hb⟩ := F.anchor_on_visible_side S hLeft hCompact he hSegment
  have hHop := hNearHop hDomain hr.2.ne b hb
  rw [ite_eq_left hr.2] at hHop
  exact (F.first_hop_constant_between_visibility_events S hLeft hCompact hOutside hGP hX he hLo hHi.le
    hStart hr hNo hAnchor hb).trans hHop

private theorem reached_hit_positive_heights (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {v a : Fin n} (hNe : v ≠ a) {time s : ℝ}
    (hHit : (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (time,s))
    (hReach : Sees R (P.pt a) (boundarySidePoint P e time)) :
    0 < orient (P.pt e.1) (P.pt e.2) (P.pt v) ∧ 0 < orient (P.pt e.1) (P.pt e.2) (P.pt a) := by
  have hDX : (P.pt a).1 ≠ (P.pt v).1 := fun he => hNe (hX he).symm
  have hA : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt a) := by
    rw [← orient_cycle]
    exact reached_ray_hit_has_positive_side_turn S hLeft he hDX hHit hReach
  obtain ⟨hTime,hS,hRay,_⟩ := (raySideIntersection_exact hDX).mp hHit
  have hOpen : boundarySidePoint P e time ∈ segment ℝ (P.pt e.1) (P.pt e.2) :=
    ⟨1-time,time,sub_nonneg.mpr hTime.2.le,hTime.1.le,by ring,rfl⟩
  have hZero := segment_collinear hOpen
  change orient (P.pt e.1) (P.pt e.2) (sideParameterPoint (P.pt e.1) (P.pt e.2) time) = 0 at hZero
  rw [hRay,height_outward] at hZero
  refine ⟨?_,hA⟩
  by_contra! hV
  exact (add_pos hA (mul_pos hS (sub_pos.mpr (hV.trans_lt hA)))).ne' hZero

private theorem positive_height_inner {e : Fin n × Fin n} {u : Fin n}
    (h : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt u)) : u ≠ e.1 ∧ u ≠ e.2 := by
  constructor
  · intro he
    rw [he] at h
    simp [orient] at h
  · intro he
    rw [he] at h
    simp [orient,mul_comm] at h

private theorem lossEventSlot_from_successor (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start : ℝ} (hLo : 0 ≤ lo) (hHi : hi < 1) (hStart : start ∈ Set.Ioo lo hi)
    {active : List (Fin n)} (hActive : ∀ v ∈ active, Sees R (P.pt v) (boundarySidePoint P e start))
    (hSorted : active.Pairwise (fun u v => visibleFanDirectionKey P e (boundarySidePoint P e start) u <
      visibleFanDirectionKey P e (boundarySidePoint P e start) v))
    (hNo : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    {u v : Fin n} (hNext : visibleSuccessor u active = some v) {hit : MovingWindowEvent n}
    (hRole : hit.target = u ∧ hit.blocker = v ∨ hit.target = v ∧ hit.blocker = u)
    (hNe : hit.target ≠ hit.blocker) (hTime : hit.time = hi)
    (hHit : (raySideIntersection (P.pt hit.target) (P.pt hit.blocker) (P.pt e.1) (P.pt e.2)).out =
      some (hi,hit.rayParameter)) (hSeen : Sees R (P.pt hit.blocker) (boundarySidePoint P e hi)) :
    n+u.val = lossEventSlot P e hit := by
  obtain ⟨hHeightT,hHeightA⟩ := reached_hit_positive_heights S hLeft hX he hNe hHit hSeen
  obtain ⟨ε,hε,hTest⟩ := movingFanComparisonBefore_inner_verified hGP hX (S.distinctEndpoints e he)
    (positive_height_inner hHeightT) (positive_height_inner hHeightA) hHeightT hHeightA
    (hLo.trans_lt (hStart.1.trans hStart.2)) hHi.le
  let d := min ε (hi-lo)/2
  have hMin := lt_min hε (sub_pos.mpr (hStart.1.trans hStart.2))
  have hd : 0 < d := half_pos hMin
  have hLess : d < ε := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hDist : d < hi-lo := (half_lt_self hMin).trans_le (min_le_right _ _)
  have hR : hi-d ∈ Set.Ioo lo hi := ⟨by linarith,sub_lt_self _ hd⟩
  have hOrder := visible_fan_order_stays_sorted trees S hLeft hGP hX he hLo hHi.le hStart hR active hActive
    (fun a _ => hNo a) hSorted
  obtain ⟨before,after,hSplit⟩ := visibleSuccessor_split hNext
  rw [hSplit] at hOrder
  have hUV := (List.pairwise_cons.mp (List.pairwise_append.mp hOrder).2.1).1 v List.mem_cons_self
  have hBefore := hTest d hd hLess
  dsimp only at hBefore
  unfold lossEventSlot
  rw [hTime]
  rcases hRole with ⟨hTarget,hBlock⟩ | ⟨hTarget,hBlock⟩
  · have hKey := hBefore.mpr (by simpa only [hTarget,hBlock] using hUV)
    rw [hKey,ite_eq_left (show true = true from rfl),hTarget]
  · have hKey : (movingFanComparisonBefore P e hi hit.target hit.blocker).out = false := by
      apply Bool.eq_false_iff.mpr
      intro hTrue
      have hWrong := hBefore.mp hTrue
      rw [hTarget,hBlock] at hWrong
      exact hUV.not_gt hWrong
    rw [hKey,ite_eq_right (show false ≠ true by decide),hBlock]

theorem side_agenda_locates_first_batch_slot_of_hit (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start : ℝ} (hLo : 0 ≤ lo) (hHi : hi < 1) (hStart : start ∈ Set.Ioo lo hi)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hDistinct : active.Nodup)
    (hActive : ∀ v ∈ active, Sees R (P.pt v) (boundarySidePoint P e start) ∧ state.parent.get v = none)
    (hParents : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧ (trees v).anchorHop w = state.parent.get v)
    (hSorted : active.Pairwise (fun u v => visibleFanDirectionKey P e (boundarySidePoint P e start) u <
      visibleFanDirectionKey P e (boundarySidePoint P e start) v))
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e lo active agenda)
    (hNo : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    {j : ℕ} (hj : j < 2^(sideAgendaDepth n)) {hit : MovingWindowEvent n}
    (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) (hTime : hit.time = hi)
    (hNe : hit.target ≠ hit.blocker)
    (hRay : (raySideIntersection (P.pt hit.target) (P.pt hit.blocker) (P.pt e.1) (P.pt e.2)).out =
      some (hi,hit.rayParameter))
    (hArc : Sees R (P.pt hit.target) (P.pt hit.blocker)) (hReach : Sees R (P.pt hit.blocker) (boundarySidePoint P e hi)) :
    j = eventSlot P e hit (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out := by
  classical
  obtain ⟨w,hw,hHop⟩ := hParents hit.target
  have hOld := window_old_parent (trees hit.target) S hLeft B hCompact hOutside hGP hX he hLo hHi hStart
    (hNo hit.target) hw hNe hRay hArc hReach
  rw [hHop] at hOld
  have hListed : ∃ u ∈ active, j = u.val ∨ j = n+u.val := by
    by_contra hMissing
    have hUnlisted (u : Fin n) (hu : u ∈ active) : j ≠ u.val ∧ j ≠ n+u.val :=
      ⟨fun he => hMissing ⟨u,hu,Or.inl he⟩,fun he => hMissing ⟨u,hu,Or.inr he⟩⟩
    rw [hAgenda.unlisted j hj hUnlisted] at hRead
    cases hRead
  obtain ⟨u,hu,hIndex | hIndex⟩ := hListed
  · rw [hIndex,(hAgenda.listed u hu).1] at hRead
    have hTurn : 0 < orient (P.pt u) (P.pt e.1) (P.pt e.2) := by
      by_contra! hBad
      rw [gainSuffixEntry_empty_outside_half P state e ((hStart.1.trans hStart.2).trans hHi) u hBad] at hRead
      cases hRead
    obtain ⟨hBlocker,hParent,_,_⟩ :=
      (gainSuffixEntry_absolute_verified hState hX e hLo ((hStart.1.trans hStart.2).trans hHi) u
        (hActive u hu).2 hTurn).1 hit hRead
    have hGain : (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out = true := by
      cases hG : (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out
      · have hImpossible : state.parent.get hit.target = none := by simpa [hG] using hOld
        rw [hParent] at hImpossible
        cases hImpossible
      · rfl
    rw [hIndex,hGain]
    exact congrArg Fin.val hBlocker.symm
  · rw [hIndex,(hAgenda.listed u hu).2] at hRead
    cases hNext : visibleSuccessor u active with
    | none => simp [hNext,lossSuffixEntry] at hRead
    | some v =>
      have hPairNe := visibleSuccessor_ne_of_nodup hDistinct hNext
      obtain ⟨before,after,hSplit⟩ := visibleSuccessor_split hNext
      have hv : v ∈ active := by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hNext] at hRead
      obtain ⟨hRole,_,_⟩ :=
        (lossSuffixEntry_absolute_verified hX hPairNe e hLo ((hStart.1.trans hStart.2).trans hHi)).1 hit hRead
      have hTargetLive : hit.target ∈ active := by
        rcases hRole with ⟨hTarget,_⟩ | ⟨hTarget,_⟩
        · exact hTarget.symm ▸ hu
        · exact hTarget.symm ▸ hv
      have hLoss : (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out = false := by
        cases hG : (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out
        · rfl
        · have hImpossible : state.parent.get hit.target = some hit.blocker := by simpa [hG] using hOld
          rw [(hActive hit.target hTargetLive).2] at hImpossible
          cases hImpossible
      rw [hIndex,hLoss]
      exact lossEventSlot_from_successor trees S hLeft hGP hX he hLo hHi hStart (fun a ha => (hActive a ha).1)
        hSorted hNo hNext hRole hNe hTime hRay hReach

theorem side_agenda_locates_first_batch_slot (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start : ℝ} (hLo : 0 ≤ lo) (hHi : hi < 1) (hStart : start ∈ Set.Ioo lo hi)
    {state : MovingChildren n} (hState : state.Valid P) {active : List (Fin n)} (hDistinct : active.Nodup)
    (hActive : ∀ v ∈ active, Sees R (P.pt v) (boundarySidePoint P e start) ∧ state.parent.get v = none)
    (hParents : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧ (trees v).anchorHop w = state.parent.get v)
    (hSorted : active.Pairwise (fun u v => visibleFanDirectionKey P e (boundarySidePoint P e start) u <
      visibleFanDirectionKey P e (boundarySidePoint P e start) v))
    {agenda : SideAgenda n} (hAgenda : SideAgenda.Matches P state e lo active agenda)
    (hNo : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    {j : ℕ} (hj : j < 2^(sideAgendaDepth n)) {hit : MovingWindowEvent n}
    (hRead : agenda.get (WindowAgenda.slotAt (sideAgendaDepth n) j).out = some hit) (hTime : hit.time = hi) :
    j = eventSlot P e hit (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out := by
  obtain ⟨_,hNe,hHit,hArc,hReach,_⟩ := side_agenda_slot_is_actual_until_limit trees S hGP hX he hLo hHi.le hStart
    hState hDistinct hActive hParents hAgenda hNo hj hRead hTime.le
  exact side_agenda_locates_first_batch_slot_of_hit trees S hLeft B hCompact hOutside hGP hX he hLo hHi hStart
    hState hDistinct hActive hParents hSorted hAgenda hNo hj hRead hTime hNe (hTime ▸ hHit) hArc (hTime ▸ hReach)

end

end ConvexLean.PolygonVisibility.ParentJournal
