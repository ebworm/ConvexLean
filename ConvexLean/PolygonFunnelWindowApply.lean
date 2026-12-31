import ConvexLean.PolygonFunnelVertexSweep
import ConvexLean.PolygonFunnelMovingChildren

/-! Replay a reached visibility event by changing one parent and one
angular child tree. The direction test identifies the exact new parent. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology
open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem side_ray_transverse_at_other_parameter {v a p q : Point} (hX : a.1 ≠ v.1)
    {t s u : ℝ} (hHit : (raySideIntersection v a p q).out = some (t,s)) (hu : u ≠ t) :
    orient v a (sideParameterPoint p q u) ≠ 0 := by
  obtain ⟨_,_,hRay,hOff⟩ := (raySideIntersection_exact hX).mp hHit
  have hAt : orient v a (sideParameterPoint p q t) = 0 := by
    rw [hRay]
    unfold outwardRay orient
    change (a.1-v.1)*(a.2+s*(a.2-v.2)-v.2)-(a.2-v.2)*(a.1+s*(a.1-v.1)-v.1) = 0
    ring
  intro hBad
  unfold sideParameterPoint at hAt hBad
  rw [orientation_combination _ _ _ _ (by ring)] at hAt hBad
  have hProd : (u-t)*(orient v a q-orient v a p) = 0 := by linear_combination hBad-hAt
  have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hu))
  rw [hEq,← add_mul,sub_add_cancel,one_mul] at hAt
  exact hOff ⟨hAt,hEq.trans hAt⟩

theorem RootPaths.first_hop_around_window (F : RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    {a : Fin n} (hVA : v ≠ a) {e : Fin n × Fin n} (he : e ∈ S.sides) {t s : ℝ}
    (hHit : (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (t,s))
    (hTarget : Sees R (P.pt v) (P.pt a)) (hReached : Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) t)) :
    let after := (windowVisibilityAfter B v a (P.pt e.2)).out
    ∀ᶠ u in 𝓝 t, u ∈ Set.Ioo (0 : ℝ) 1 → u ≠ t →
      ∀ w, F.IsAnchor w (sideParameterPoint (P.pt e.1) (P.pt e.2) u) →
        F.anchorHop w = (if u < t then (if after then some a else none) else (if after then none else some a)) := by
  classical
  let p := P.pt e.1
  let q := P.pt e.2
  let point := sideParameterPoint p q
  let after := (windowVisibilityAfter B v a q).out
  have hVX : (P.pt a).1 ≠ (P.pt v).1 := fun h => hVA (hX h).symm
  obtain ⟨hT,hs,hRay,_⟩ := (raySideIntersection_exact hVX).mp hHit
  have hOpen : point t ∈ openSegment ℝ p q := ⟨1-t,t,sub_pos.mpr hT.2,hT.1,by ring,rfl⟩
  have hRay' : point t = outwardRay (P.pt v) (P.pt a) s := hRay
  have hNew : point t ∉ Set.range P.pt := by
    rintro ⟨w,hw⟩
    exact VisibilityTest.openSegment_nonvertex hGP (S.distinctEndpoints e he) hOpen w hw.symm
  have hTimes : s ∈ VisibleRayTimes R (P.pt v) (P.pt a) := ⟨hs.le,hRay' ▸ hReached⟩
  have hPath := F.visible_has_single_edge_path hVA hTarget
  have hAt := F.source_is_anchor_when_visible (visible_ray_from_base hTarget hTimes)
  have hFamily := F.child_window_anchors S hLeft hCompact hOutside hGP hVA hPath hs hTimes (hRay' ▸ hNew)
  have hNear := F.anchors_stay_in_local_family S hLeft hCompact hAt hFamily
  have hNear' : ∀ᶠ y in 𝓝 (point t), Sees R (point t) y → ∀ w, F.IsAnchor w y → w = v ∨ w = a := by
    rw [hRay']
    exact hNear
  have hCont : Continuous point := by unfold point sideParameterPoint; fun_prop
  have hDirection := (windowVisibilityAfter_verified S hLeft B hGP hX hVA he hHit hTarget hReached).2
  have hSide : segment ℝ p q ⊆ R := by
    refine (S.onFrontier _ he).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  filter_upwards [hCont.continuousAt.eventually hNear',hDirection] with u hNearU hVis hu huNe w hw
  have hOn : point u ∈ segment ℝ p q := ⟨1-u,u,sub_nonneg.mpr hu.2.le,hu.1.le,by ring,rfl⟩
  have hMove := ((convex_segment p q).segment_subset (openSegment_subset_segment ℝ _ _ hOpen) hOn).trans hSide
  have hVisibility : Sees R (P.pt v) (point u) ↔ (t < u ∧ after = true) ∨ (u < t ∧ after = false) := hVis hu huNe
  have hHop : F.anchorHop w = if Sees R (P.pt v) (point u) then none else some a := by
    rcases hNearU hMove w hw with hW | hW
    · have hSeeW : Sees R (P.pt v) (point u) := by simpa only [hW] using hw.1
      simp [hW,RootPaths.anchorHop,F.root_path_nil,hSeeW]
    · have hwA : F.IsAnchor a (point u) := by simpa only [hW] using hw
      have hInvisible : ¬ Sees R (P.pt v) (point u) := by
        intro hSeen
        have hOff : orient (P.pt v) (point u) (P.pt a) ≠ 0 := by
          rw [orient_swap_last]
          exact neg_ne_zero.mpr (side_ray_transverse_at_other_parameter hVX hHit huNe)
        have hStrict := strict_triangle_of_noncollinear hOff
        have hLeast := hwA.2 v hSeen
        have hLower := (F.feasible a).distance_le
        simp only [RootPaths.anchorScore,F.root_path_nil,walkDistance,zero_add] at hLeast
        exact (by linarith only [hStrict,hLower,hLeast] : False)
      simp [hW,RootPaths.anchorHop,hPath,hInvisible]
  rw [hHop]
  change (if Sees R (P.pt v) (point u) then none else some a) =
    (if u < t then (if after then some a else none) else (if after then none else some a))
  rw [hVisibility]
  rcases lt_or_gt_of_ne huNe with hBefore | hAfter
  · cases hDecision : after <;> simp [hBefore,hBefore.not_gt,hDecision]
  · cases hDecision : after <;> simp [hAfter,hAfter.not_gt,hDecision]

def applyMovingWindow (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary)
    (state : MovingChildren n) (v a : Fin n) (endPoint : Point) : Counted (MovingChildren n) :=
  let visibility := windowVisibilityAfter B v a endPoint
  let changed := if visibility.out then gainMovingVisibility P state v a else loseMovingVisibility P state v a
  ⟨changed.out,visibility.steps+changed.steps+8⟩

theorem applyMovingWindow_verified {S : PolygonSides P R} (B : S.CyclicBoundary)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun w => (P.pt w).1) {state : MovingChildren n}
    (h : state.Valid P) {v a : Fin n} (hVA : v ≠ a) (endPoint : Point)
    (hOld : state.parent.get v = if (windowVisibilityAfter B v a endPoint).out then some a else none) :
    let result := applyMovingWindow P B state v a endPoint
    result.out.Valid P ∧
    (∀ u, result.out.parent.get u = if u = v then (if (windowVisibilityAfter B v a endPoint).out then none else some a)
      else state.parent.get u) ∧ result.steps ≤ 640*n.log2+500 := by
  cases hTest : (windowVisibilityAfter B v a endPoint).out
  · have hParent : state.parent.get v = none := by simpa only [hTest,Bool.false_eq_true,ite_false] using hOld
    obtain ⟨hState,hParent',hSteps⟩ := loseMovingVisibility_verified h hGP hX hVA hParent
    refine ⟨?_,?_,?_⟩
    · simpa only [applyMovingWindow,hTest,Bool.false_eq_true,ite_false] using hState
    · simpa only [applyMovingWindow,hTest,Bool.false_eq_true,ite_false] using hParent'
    · change 64+(if (windowVisibilityAfter B v a endPoint).out then gainMovingVisibility P state v a
          else loseMovingVisibility P state v a).steps+8 ≤ _
      simp only [hTest,Bool.false_eq_true,ite_false]
      omega
  · have hParent : state.parent.get v = some a := by simpa only [hTest,ite_true] using hOld
    obtain ⟨hState,hParent',hSteps⟩ := gainMovingVisibility_verified h hParent
    refine ⟨?_,?_,?_⟩
    · simpa only [applyMovingWindow,hTest,ite_true] using hState
    · simpa only [applyMovingWindow,hTest,ite_true] using hParent'
    · change 64+(if (windowVisibilityAfter B v a endPoint).out then gainMovingVisibility P state v a
          else loseMovingVisibility P state v a).steps+8 ≤ _
      simp only [hTest,ite_true]
      omega

theorem applyMovingWindow_other_bucket {S : PolygonSides P R} (B : S.CyclicBoundary)
    (state : MovingChildren n) (v a b : Fin n) (endPoint : Point) (hNe : b ≠ a) :
    (applyMovingWindow P B state v a endPoint).out.children.get b = state.children.get b := by
  have hIndex : a.val ≠ b.val := fun he => hNe (Fin.ext he.symm)
  cases hTest : (windowVisibilityAfter B v a endPoint).out
  · simp only [applyMovingWindow,hTest,Bool.false_eq_true,ite_false,loseMovingVisibility]
    change (state.children.set a.val _ a.isLt)[b.val] = state.children[b.val]
    exact Vector.getElem_set_ne a.isLt b.isLt hIndex
  · simp only [applyMovingWindow,hTest,ite_true,gainMovingVisibility]
    change (state.children.set a.val _ a.isLt)[b.val] = state.children[b.val]
    exact Vector.getElem_set_ne a.isLt b.isLt hIndex

end

end ConvexLean.PolygonVisibility.ParentJournal
