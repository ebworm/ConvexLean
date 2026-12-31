import ConvexLean.PolygonFunnelWindowSideSigns

/-! Moving away from the two blocker-side crossings preserves entry at
the target vertex, including a window whose target and blocker are neighbors. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def windowClearDirection {S : PolygonSides P R} (B : S.CyclicBoundary) (v a : Fin n) (y : Point) : Prop :=
  orient (P.pt v) (P.pt a) y*orient (P.pt v) (P.pt a) (P.pt (B.next.symm a)) ≤ 0 ∧
    orient (P.pt v) (P.pt a) y*orient (P.pt v) (P.pt a) (P.pt (B.next a)) ≤ 0

private theorem ray_event_only_target_blocker_collinear (hGP : Projection.GeneralPosition P)
    {v a w : Fin n} (hVA : v ≠ a) (hWV : w ≠ v) {s : ℝ} (hS : 0 < s)
    (hZero : orient (P.pt v) (outwardRay (P.pt v) (P.pt a) s) (P.pt w) = 0) : w = a := by
  rw [ray_event_orientation_scale] at hZero
  have hLine := (mul_eq_zero.mp hZero).resolve_left (by linarith : 1+s ≠ 0)
  exact (vertex_or_endpoint hGP hVA hLine).resolve_left hWV

theorem clear_window_direction_preserves_entry (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {v a : Fin n} (hVA : v ≠ a) {s : ℝ}
    (hs : 0 < s) (hTarget : Sees R (P.pt v) (P.pt a))
    (hReached : Sees R (P.pt a) (outwardRay (P.pt v) (P.pt a) s)) :
    ∀ᶠ y in 𝓝 (outwardRay (P.pt v) (P.pt a) s), windowClearDirection B v a y →
      ∃ z ∈ openSegment ℝ (P.pt v) y, z ∈ R := by
  let x := outwardRay (P.pt v) (P.pt a) s
  let prev := B.next.symm v
  let next := B.next v
  have hReflex := (reached_ray_blocker_reflex_same_side S hLeft B hGP hVA hs hTarget hReached).1
  have hSeen : Sees R (P.pt v) x := visible_ray_from_base hTarget ⟨hs.le,hReached⟩
  have hAngle := oriented_filled_angle_in_direction S hLeft B hGP hSeen
  change (if 0 < orient (P.pt prev) (P.pt v) (P.pt next) then
      0 ≤ orient (P.pt prev) (P.pt v) x ∧ 0 ≤ orient (P.pt v) (P.pt next) x
    else 0 ≤ orient (P.pt prev) (P.pt v) x ∨ 0 ≤ orient (P.pt v) (P.pt next) x) at hAngle
  have hIncoming (hIn : 0 ≤ orient (P.pt prev) (P.pt v) x) :
      ∀ᶠ y in 𝓝 x, windowClearDirection B v a y → 0 ≤ orient (P.pt prev) (P.pt v) y := by
    rcases hIn.eq_or_lt with hZero | hPositive
    · have hPrev : prev = a := by
        apply ray_event_only_target_blocker_collinear hGP hVA (S.distinctEndpoints _ (B.incoming v)) hs
        rw [← orient_cycle (P.pt prev) (P.pt v) x]
        exact hZero.symm
      have hNextA : B.next a = v := by rw [← hPrev]; exact B.next.apply_symm_apply v
      have hOpposite : 0 < orient (P.pt v) (P.pt a) (P.pt (B.next.symm a)) := by
        rw [hNextA] at hReflex
        have hFlip : orient (P.pt (B.next.symm a)) (P.pt a) (P.pt v) =
            -orient (P.pt v) (P.pt a) (P.pt (B.next.symm a)) := by unfold orient; ring
        rw [hFlip] at hReflex
        exact neg_lt_zero.mp hReflex
      filter_upwards [] with y hy
      rw [hPrev,orient_swap (P.pt a) (P.pt v),neg_nonneg]
      exact le_of_not_gt (fun h => hy.1.not_gt (mul_pos h hOpposite))
    · have hCont : Continuous (orient (P.pt prev) (P.pt v)) := by unfold orient; fun_prop
      filter_upwards [hCont.continuousAt.eventually (Ioi_mem_nhds hPositive)] with y hy _
      exact hy.le
  have hOutgoing (hOut : 0 ≤ orient (P.pt v) (P.pt next) x) :
      ∀ᶠ y in 𝓝 x, windowClearDirection B v a y → 0 ≤ orient (P.pt v) (P.pt next) y := by
    rcases hOut.eq_or_lt with hZero | hPositive
    · have hNext : next = a := by
        apply ray_event_only_target_blocker_collinear hGP hVA (S.distinctEndpoints _ (B.outgoing v)).symm hs
        rw [orient_swap_last (P.pt v) x (P.pt next),← hZero,neg_zero]
      have hPrevA : B.next.symm a = v := by rw [← hNext]; exact B.next.symm_apply_apply v
      have hOpposite : orient (P.pt v) (P.pt a) (P.pt (B.next a)) < 0 := by rwa [hPrevA] at hReflex
      filter_upwards [] with y hy
      rw [hNext]
      exact le_of_not_gt (fun h => hy.2.not_gt (mul_pos_of_neg_of_neg h hOpposite))
    · have hCont : Continuous (orient (P.pt v) (P.pt next)) := by unfold orient; fun_prop
      filter_upwards [hCont.continuousAt.eventually (Ioi_mem_nhds hPositive)] with y hy _
      exact hy.le
  by_cases hConvex : 0 < orient (P.pt prev) (P.pt v) (P.pt next)
  · have hAt : 0 ≤ orient (P.pt prev) (P.pt v) x ∧ 0 ≤ orient (P.pt v) (P.pt next) x := by
      simpa only [ite_eq_left hConvex] using hAngle
    filter_upwards [hIncoming hAt.1,hOutgoing hAt.2] with y hIn hOut hClear
    apply oriented_filled_angle_has_entry S hLeft B hGP
    have hConvex' : 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v)) := hConvex
    rw [ite_eq_left hConvex']
    exact ⟨hIn hClear,hOut hClear⟩
  · have hAt : 0 ≤ orient (P.pt prev) (P.pt v) x ∨ 0 ≤ orient (P.pt v) (P.pt next) x := by
      simpa only [ite_eq_right hConvex] using hAngle
    have hConvex' : ¬ 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v)) := hConvex
    rcases hAt with hAt | hAt
    · filter_upwards [hIncoming hAt] with y hIn hClear
      apply oriented_filled_angle_has_entry S hLeft B hGP
      rw [ite_eq_right hConvex']
      exact Or.inl (hIn hClear)
    · filter_upwards [hOutgoing hAt] with y hOut hClear
      apply oriented_filled_angle_has_entry S hLeft B hGP
      rw [ite_eq_right hConvex']
      exact Or.inr (hOut hClear)

end

end ConvexLean.PolygonVisibility.ParentJournal
