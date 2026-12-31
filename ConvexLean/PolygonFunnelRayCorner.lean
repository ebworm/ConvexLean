import ConvexLean.PolygonFunnelRayBatch
import ConvexLean.PolygonShear

/-! An internal vertex of a visible straight segment is reflex. Both
incident neighbors of that blocker are weakly on the same side of the
event line, and general position makes one of the signs strict. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem opposite_along_outward (p q x a : Point) (s : ℝ) (hLine : orient p q a = 0) :
    orient p q (outwardRay x a s) = -s*orient p q x := by
  unfold orient outwardRay at *
  change (q.1-p.1)*(a.2+s*(a.2-x.2)-p.2)-(q.2-p.2)*(a.1+s*(a.1-x.1)-p.1) = _
  linear_combination (1+s)*hLine

theorem oriented_filled_angle_in_direction (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {a : Fin n} {x : Point}
    (hVis : Sees R (P.pt a) x) :
    if 0 < orient (P.pt (B.next.symm a)) (P.pt a) (P.pt (B.next a)) then
      0 ≤ orient (P.pt (B.next.symm a)) (P.pt a) x ∧ 0 ≤ orient (P.pt a) (P.pt (B.next a)) x
    else 0 ≤ orient (P.pt (B.next.symm a)) (P.pt a) x ∨ 0 ≤ orient (P.pt a) (P.pt (B.next a)) x := by
  obtain ⟨r,hr,hBall⟩ := S.vertex_filled_ball hLeft hGP (B.incoming a) (B.outgoing a)
    (B.distinctNeighbors a) (B.incident a)
  have hCl : P.pt a ∈ closure (openSegment ℝ (P.pt a) x) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨z,hNear,hOpen⟩ := mem_closure_iff_nhds.mp hCl _ (Metric.ball_mem_nhds _ hr)
  have hFilled := (hBall z hNear).mp (hVis (openSegment_subset_segment ℝ _ _ hOpen))
  obtain ⟨u,t,_,ht,hSum,rfl⟩ := hOpen
  have hPrev : orient (P.pt (B.next.symm a)) (P.pt a) (u • P.pt a+t • x) =
      t*orient (P.pt (B.next.symm a)) (P.pt a) x := by
    rw [orientation_combination _ _ _ _ hSum,show orient (P.pt (B.next.symm a)) (P.pt a) (P.pt a) = 0 by unfold orient; ring,
      mul_zero,zero_add]
  have hNext : orient (P.pt a) (P.pt (B.next a)) (u • P.pt a+t • x) =
      t*orient (P.pt a) (P.pt (B.next a)) x := by
    rw [orientation_combination _ _ _ _ hSum,show orient (P.pt a) (P.pt (B.next a)) (P.pt a) = 0 by simp [orient],
      mul_zero,zero_add]
  simpa only [hPrev,hNext,mul_nonneg_iff_of_pos_left ht] using hFilled

theorem oriented_filled_angle_has_entry (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {a : Fin n} {x : Point}
    (hDirection : if 0 < orient (P.pt (B.next.symm a)) (P.pt a) (P.pt (B.next a)) then
      0 ≤ orient (P.pt (B.next.symm a)) (P.pt a) x ∧ 0 ≤ orient (P.pt a) (P.pt (B.next a)) x
    else 0 ≤ orient (P.pt (B.next.symm a)) (P.pt a) x ∨ 0 ≤ orient (P.pt a) (P.pt (B.next a)) x) :
    ∃ z ∈ openSegment ℝ (P.pt a) x, z ∈ R := by
  obtain ⟨r,hr,hBall⟩ := S.vertex_filled_ball hLeft hGP (B.incoming a) (B.outgoing a)
    (B.distinctNeighbors a) (B.incident a)
  have hCl : P.pt a ∈ closure (openSegment ℝ (P.pt a) x) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨z,hNear,hOpen⟩ := mem_closure_iff_nhds.mp hCl _ (Metric.ball_mem_nhds _ hr)
  refine ⟨z,hOpen,(hBall z hNear).mpr ?_⟩
  obtain ⟨u,t,_,ht,hSum,rfl⟩ := hOpen
  have hPrev : orient (P.pt (B.next.symm a)) (P.pt a) (u • P.pt a+t • x) =
      t*orient (P.pt (B.next.symm a)) (P.pt a) x := by
    rw [orientation_combination _ _ _ _ hSum,show orient (P.pt (B.next.symm a)) (P.pt a) (P.pt a) = 0 by unfold orient; ring,
      mul_zero,zero_add]
  have hNext : orient (P.pt a) (P.pt (B.next a)) (u • P.pt a+t • x) =
      t*orient (P.pt a) (P.pt (B.next a)) x := by
    rw [orientation_combination _ _ _ _ hSum,show orient (P.pt a) (P.pt (B.next a)) (P.pt a) = 0 by simp [orient],
      mul_zero,zero_add]
  simpa only [hPrev,hNext,mul_nonneg_iff_of_pos_left ht] using hDirection

theorem reached_ray_blocker_reflex_same_side (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {v a : Fin n} (hNe : v ≠ a) {s : ℝ}
    (hs : 0 < s) (hTarget : Sees R (P.pt v) (P.pt a))
    (hReached : Sees R (P.pt a) (outwardRay (P.pt v) (P.pt a) s)) :
    orient (P.pt (B.next.symm a)) (P.pt a) (P.pt (B.next a)) < 0 ∧
      ((orient (P.pt v) (P.pt a) (P.pt (B.next.symm a)) ≤ 0 ∧
          orient (P.pt v) (P.pt a) (P.pt (B.next a)) < 0) ∨
        (orient (P.pt v) (P.pt a) (P.pt (B.next.symm a)) < 0 ∧
          orient (P.pt v) (P.pt a) (P.pt (B.next a)) ≤ 0) ∨
        (0 ≤ orient (P.pt v) (P.pt a) (P.pt (B.next.symm a)) ∧
          0 < orient (P.pt v) (P.pt a) (P.pt (B.next a))) ∨
        (0 < orient (P.pt v) (P.pt a) (P.pt (B.next.symm a)) ∧
          0 ≤ orient (P.pt v) (P.pt a) (P.pt (B.next a)))) := by
  let previous := B.next.symm a
  let next := B.next a
  let h := orient (P.pt previous) (P.pt a) (P.pt next)
  let l := orient (P.pt v) (P.pt a) (P.pt previous)
  let r := orient (P.pt v) (P.pt a) (P.pt next)
  have hPrevNe : previous ≠ a := S.distinctEndpoints _ (B.incoming a)
  have hNextNe : a ≠ next := S.distinctEndpoints _ (B.outgoing a)
  have hNeighbors : previous ≠ next := B.distinctNeighbors a
  have hTurn : h ≠ 0 := hGP previous a next hPrevNe hNeighbors hNextNe
  have hReverse : Sees R (P.pt a) (P.pt v) := by rwa [Sees,segment_symm]
  have hIn := oriented_filled_angle_in_direction S hLeft B hGP hReverse
  have hOut := oriented_filled_angle_in_direction S hLeft B hGP hReached
  have hPrev : orient (P.pt previous) (P.pt a) (P.pt v) = -l := by
    unfold l orient
    ring
  have hNext : orient (P.pt a) (P.pt next) (P.pt v) = r := by
    rw [← orient_cycle (P.pt v) (P.pt a) (P.pt next)]
  have hRayPrev : orient (P.pt previous) (P.pt a) (outwardRay (P.pt v) (P.pt a) s) = s*l := by
    rw [opposite_along_outward _ _ _ _ _ (by unfold orient; ring),hPrev]
    ring
  have hRayNext : orient (P.pt a) (P.pt next) (outwardRay (P.pt v) (P.pt a) s) = -s*r := by
    rw [opposite_along_outward _ _ _ _ _ (by simp [orient]),hNext]
  change (if 0 < h then 0 ≤ orient (P.pt previous) (P.pt a) (P.pt v) ∧ orient (P.pt a) (P.pt next) (P.pt v) ≥ 0
    else 0 ≤ orient (P.pt previous) (P.pt a) (P.pt v) ∨ orient (P.pt a) (P.pt next) (P.pt v) ≥ 0) at hIn
  change (if 0 < h then 0 ≤ orient (P.pt previous) (P.pt a) (outwardRay (P.pt v) (P.pt a) s) ∧
      0 ≤ orient (P.pt a) (P.pt next) (outwardRay (P.pt v) (P.pt a) s)
    else 0 ≤ orient (P.pt previous) (P.pt a) (outwardRay (P.pt v) (P.pt a) s) ∨
      0 ≤ orient (P.pt a) (P.pt next) (outwardRay (P.pt v) (P.pt a) s)) at hOut
  rw [hPrev,hNext] at hIn
  rw [hRayPrev,hRayNext,show -s*r = s*(-r) by ring] at hOut
  simp only [mul_nonneg_iff_of_pos_left hs,neg_nonneg] at hIn hOut
  have hNotBoth : ¬ (l = 0 ∧ r = 0) := by
    rintro ⟨hL,hR⟩
    have hL' := vertex_or_endpoint hGP hNe hL
    have hR' := vertex_or_endpoint hGP hNe hR
    rcases hL' with hp | hp <;> rcases hR' with hq | hq
    · exact hNeighbors (hp.trans hq.symm)
    · exact hNextNe hq.symm
    · exact hPrevNe hp
    · exact hPrevNe hp
  have hReflex : h < 0 := by
    by_contra! hBad
    have hConvex : 0 < h := lt_of_le_of_ne hBad hTurn.symm
    rw [ite_eq_left hConvex] at hIn hOut
    exact hNotBoth ⟨hIn.1.antisymm hOut.1,hOut.2.antisymm hIn.2⟩
  rw [ite_eq_right hReflex.not_gt] at hIn hOut
  change h < 0 ∧ ((l ≤ 0 ∧ r < 0) ∨ (l < 0 ∧ r ≤ 0) ∨ (0 ≤ l ∧ 0 < r) ∨ (0 < l ∧ 0 ≤ r))
  refine ⟨hReflex,?_⟩
  rcases lt_trichotomy l 0 with hL | hL | hL
  · exact Or.inr (Or.inl ⟨hL,hOut.resolve_left hL.not_ge⟩)
  · rcases lt_or_gt_of_ne (fun he => hNotBoth ⟨hL,he⟩) with hR | hR
    · exact Or.inl ⟨hL.le,hR⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hL.ge,hR⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hL,hIn.resolve_left hL.not_ge⟩))

end

end ConvexLean.PolygonVisibility.ParentJournal
