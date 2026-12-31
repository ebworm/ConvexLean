import ConvexLean.PolygonFunnelAgendaExactCoverage
import ConvexLean.FiniteStability

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology Classical

noncomputable section

variable {n : Nat} {P : Input n} {R : Set Point}

/-- At a common point after a complete batch, every event has its
    measured new visibility and first hop. Other targets retain theirs. -/
theorem realized_batch_has_semantic_after (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {lo hi start upper : ℝ} (hLo : 0 ≤ lo) (hStart : start ∈ Set.Ioo lo hi) (hAfter : hi < upper) (hUpper : upper ≤ 1)
    (oldParent : ParentMap n)
    (hParents : ∀ v, ∃ w, (trees v).IsAnchor w (boundarySidePoint P e start) ∧ (trees v).anchorHop w = oldParent v)
    (events : List (MovingWindowEvent n)) (hRealized : ∀ hit ∈ events,
      hit.target ≠ hit.blocker ∧
        (raySideIntersection (P.pt hit.target) (P.pt hit.blocker) (P.pt e.1) (P.pt e.2)).out = some (hi,hit.rayParameter) ∧
        Sees R (P.pt hit.target) (P.pt hit.blocker) ∧ Sees R (P.pt hit.blocker) (boundarySidePoint P e hi))
    (hCover : ∀ v, (trees v).BoundaryVisibilityEvent (boundarySidePoint P e hi) → ∃ hit ∈ events, hit.target = v)
    (hNoBefore : ∀ v t, t ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e t))
    (hNoAfter : ∀ v t, t ∈ Set.Ioo hi upper → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e t)) :
    ∃ after ∈ Set.Ioo hi upper,
      (∀ hit ∈ events,
        let visible := (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out
        oldParent hit.target = (if visible then some hit.blocker else none) ∧
        (Sees R (P.pt hit.target) (boundarySidePoint P e after) ↔ visible = true) ∧
        ∃ w, (trees hit.target).IsAnchor w (boundarySidePoint P e after) ∧
          (trees hit.target).anchorHop w = (if visible then none else some hit.blocker)) ∧
      (∀ v, (∀ hit ∈ events, hit.target ≠ v) →
        (Sees R (P.pt v) (boundarySidePoint P e after) ↔ Sees R (P.pt v) (boundarySidePoint P e start)) ∧
        ∃ w, (trees v).IsAnchor w (boundarySidePoint P e after) ∧ (trees v).anchorHop w = oldParent v) := by
  let point := boundarySidePoint P e
  let visible (hit : MovingWindowEvent n) := (windowVisibilityAfter B hit.target hit.blocker (P.pt e.2)).out
  let pred (hit : MovingWindowEvent n) (t : ℝ) : Prop :=
    t ∈ Set.Ioo (0 : ℝ) 1 → t ≠ hi →
      (Sees R (P.pt hit.target) (point t) ↔ (hi < t ∧ visible hit = true) ∨ (t < hi ∧ visible hit = false)) ∧
      ∀ w, (trees hit.target).IsAnchor w (point t) →
        (trees hit.target).anchorHop w = (if t < hi then (if visible hit then some hit.blocker else none)
          else (if visible hit then none else some hit.blocker))
  have hNear : ∀ᶠ t in 𝓝 hi, ∀ hit ∈ events.toFinset, pred hit t := by
    apply finite_eventually events.toFinset pred
    intro hit hMem
    obtain ⟨hNe,hRay,hArc,hReach⟩ := hRealized hit (List.mem_toFinset.mp hMem)
    have hHop := (trees hit.target).first_hop_around_window S hLeft B hGP hX hCompact hOutside hNe he hRay hArc hReach
    have hVis := (windowVisibilityAfter_verified S hLeft B hGP hX hNe he hRay hArc hReach).2
    filter_upwards [hHop,hVis] with t hHopT hVisT ht htNe
    exact ⟨hVisT ht htNe,hHopT ht htNe⟩
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff.mp hNear
  let left := min δ (hi-lo)/2
  let right := min δ (upper-hi)/2
  have hLeftPos : 0 < left := half_pos (lt_min hδ (sub_pos.mpr (hStart.1.trans hStart.2)))
  have hRightPos : 0 < right := half_pos (lt_min hδ (sub_pos.mpr hAfter))
  have hLeftSmall : left < min δ (hi-lo) := half_lt_self (lt_min hδ (sub_pos.mpr (hStart.1.trans hStart.2)))
  have hRightSmall : right < min δ (upper-hi) := half_lt_self (lt_min hδ (sub_pos.mpr hAfter))
  let before := hi-left
  let after := hi+right
  have hPre : before ∈ Set.Ioo lo hi := by
    obtain ⟨_,hb⟩ := lt_min_iff.mp hLeftSmall
    exact ⟨by dsimp [before]; linarith,sub_lt_self _ hLeftPos⟩
  have hPost : after ∈ Set.Ioo hi upper := by
    obtain ⟨_,hb⟩ := lt_min_iff.mp hRightSmall
    exact ⟨lt_add_of_pos_right _ hRightPos,by dsimp [after]; linarith⟩
  have hClosePre : before ∈ Metric.ball hi δ := by
    simpa [Real.dist_eq,before,sub_sub_cancel_left,abs_neg,abs_of_pos hLeftPos] using (lt_min_iff.mp hLeftSmall).1
  have hClosePost : after ∈ Metric.ball hi δ := by
    simpa [Real.dist_eq,after,abs_of_pos hRightPos] using (lt_min_iff.mp hRightSmall).1
  have hPreUnit : before ∈ Set.Ioo (0 : ℝ) 1 := ⟨hLo.trans_lt hPre.1,hPre.2.trans (hAfter.trans_le hUpper)⟩
  have hPostUnit : after ∈ Set.Ioo (0 : ℝ) 1 := ⟨((hLo.trans_lt hStart.1).trans hStart.2).trans hPost.1,hPost.2.trans_le hUpper⟩
  have anchor_at (v : Fin n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ∃ w, (trees v).IsAnchor w (point t) := by
    have hOn : point t ∈ segment ℝ (P.pt e.1) (P.pt e.2) :=
      ⟨1-t,t,sub_nonneg.mpr ht.2.le,ht.1.le,by ring,rfl⟩
    exact (trees v).anchor_on_visible_side S hLeft hCompact he hOn
  refine ⟨after,hPost,?_,?_⟩
  · intro hit hMem
    have hFin := List.mem_toFinset.mpr hMem
    obtain ⟨a,ha,hA⟩ := hParents hit.target
    obtain ⟨b,hb⟩ := anchor_at hit.target hPreUnit
    obtain ⟨w,hw⟩ := anchor_at hit.target hPostUnit
    have hBefore := (hBall hClosePre hit hFin) hPreUnit hPre.2.ne
    have hAfterHere := (hBall hClosePost hit hFin) hPostUnit hPost.1.ne'
    have hOld := (trees hit.target).first_hop_constant_between_visibility_events S hLeft hCompact hOutside hGP hX he
      hLo (hAfter.trans_le hUpper).le hStart hPre (hNoBefore hit.target) ha hb
    refine ⟨hA.symm.trans (hOld.trans ?_),?_,w,hw,?_⟩
    · have hHop := hBefore.2 b hb
      change (trees hit.target).anchorHop b = (if before < hi then (if visible hit then some hit.blocker else none)
        else (if visible hit then none else some hit.blocker)) at hHop
      rw [ite_eq_left hPre.2] at hHop
      exact hHop
    · have hVis := hAfterHere.1
      change Sees R (P.pt hit.target) (point after) ↔ (hi < after ∧ visible hit = true) ∨
        (after < hi ∧ visible hit = false) at hVis
      simp only [hPost.1,true_and,hPost.1.not_gt,false_and,or_false] at hVis
      exact hVis
    · have hHop := hAfterHere.2 w hw
      change (trees hit.target).anchorHop w = (if after < hi then (if visible hit then some hit.blocker else none)
        else (if visible hit then none else some hit.blocker)) at hHop
      rw [ite_eq_right hPost.1.not_gt] at hHop
      exact hHop
  · intro v hv
    have hQuiet (t : ℝ) (ht : t ∈ Set.Ioo lo upper) : ¬ (trees v).BoundaryVisibilityEvent (point t) := by
      rcases lt_trichotomy t hi with h | rfl | h
      · exact hNoBefore v t ⟨ht.1,h⟩
      · intro hEvent
        obtain ⟨hit,hm,hv'⟩ := hCover v hEvent
        exact hv hit hm hv'
      · exact hNoAfter v t ⟨h,ht.2⟩
    have hOldTime : start ∈ Set.Ioo lo upper := ⟨hStart.1,hStart.2.trans hAfter⟩
    have hNewTime : after ∈ Set.Ioo lo upper := ⟨(hStart.1.trans hStart.2).trans hPost.1,hPost.2⟩
    have hVisible : Sees R (P.pt v) (point after) ↔ Sees R (P.pt v) (point start) := by
      constructor
      · intro hf
        exact (trees v).visible_along_event_free_prefix S hGP he hLo hUpper hNewTime hf hQuiet start
          ⟨hOldTime.1.le,hOldTime.2.le⟩
      · intro hf
        exact (trees v).visible_along_event_free_prefix S hGP he hLo hUpper hOldTime hf hQuiet after
          ⟨hNewTime.1.le,hNewTime.2.le⟩
    obtain ⟨a,ha,hHop⟩ := hParents v
    obtain ⟨b,hb⟩ := anchor_at v hPostUnit
    exact ⟨hVisible,b,hb,((trees v).first_hop_constant_between_visibility_events S hLeft hCompact hOutside hGP hX he
      hLo hUpper hNewTime hOldTime hQuiet hb ha).trans hHop⟩

end
end ConvexLean.PolygonVisibility.ParentJournal
