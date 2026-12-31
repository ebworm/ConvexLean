import ConvexLean.PolygonFunnelQuerySight

/-! Near a proper window endpoint, only sides incident to its blocker
can become proper crossings of the perturbed sightline. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem ray_event_orientation_scale (v a w : Point) (s : ℝ) :
    orient v (outwardRay v a s) w = (1+s)*orient v a w := by
  unfold outwardRay orient
  change (a.1+s*(a.1-v.1)-v.1)*(w.2-v.2)-(a.2+s*(a.2-v.2)-v.2)*(w.1-v.1) = _
  ring

theorem ray_event_orientation_at_blocker (v a w : Point) (s : ℝ) :
    orient a w (outwardRay v a s) = -s*orient a w v := by
  unfold outwardRay orient
  change (w.1-a.1)*(a.2+s*(a.2-v.2)-a.2)-(w.2-a.2)*(a.1+s*(a.1-v.1)-a.1) = _
  ring

theorem crosses_swap_side (v x a b : Point) : VisibilityTest.Crosses v x b a ↔ VisibilityTest.Crosses v x a b := by
  simp only [VisibilityTest.Crosses,orient_swap b a,neg_mul_neg]
  rw [mul_comm (orient v x b) (orient v x a)]

theorem window_blocker_side_crosses_near (hGP : Projection.GeneralPosition P)
    {v a w : Fin n} (hVA : v ≠ a) (hVW : v ≠ w) (hAW : a ≠ w) {s : ℝ} (hS : 0 < s) :
    ∀ᶠ y in 𝓝 (outwardRay (P.pt v) (P.pt a) s),
      VisibilityTest.Crosses (P.pt v) y (P.pt a) (P.pt w) ↔
        0 < orient (P.pt v) (P.pt a) y * orient (P.pt v) (P.pt a) (P.pt w) := by
  let δ := orient (P.pt v) (P.pt a) (P.pt w)
  let x := outwardRay (P.pt v) (P.pt a) s
  have hDelta : δ ≠ 0 := hGP v a w hVA hVW hAW
  have hX : orient (P.pt v) x (P.pt w) = (1+s)*δ := ray_event_orientation_scale _ _ _ _
  let crossEnd := fun y : Point => orient (P.pt a) (P.pt w) (P.pt v) * orient (P.pt a) (P.pt w) y
  have hEnd : crossEnd x < 0 := by
    change orient (P.pt a) (P.pt w) (P.pt v) * orient (P.pt a) (P.pt w) x < 0
    rw [ray_event_orientation_at_blocker,← orient_cycle (P.pt v) (P.pt a) (P.pt w)]
    have hEq : δ*(-s*δ) = -s*δ^2 := by ring
    rw [hEq]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hS) (sq_pos_of_ne_zero hDelta)
  have hCont : Continuous crossEnd := by unfold crossEnd orient; fun_prop
  have hNearEnd := hCont.continuousAt.eventually (Iio_mem_nhds hEnd)
  have hContFirst : Continuous (fun y => orient (P.pt v) y (P.pt w)) := by unfold orient; fun_prop
  rcases lt_or_gt_of_ne hDelta with hDelta | hDelta
  · have hAt : orient (P.pt v) x (P.pt w) < 0 := by rw [hX]; exact mul_neg_of_pos_of_neg (by linarith) hDelta
    have hNearFirst := hContFirst.continuousAt.eventually (Iio_mem_nhds hAt)
    filter_upwards [hNearEnd,hNearFirst] with y hEnd' hFirst
    change (orient (P.pt v) y (P.pt a)*orient (P.pt v) y (P.pt w) < 0 ∧ crossEnd y < 0) ↔
      0 < orient (P.pt v) (P.pt a) y*δ
    simp [hEnd',orient_swap_last (P.pt v) y (P.pt a),mul_pos_iff,hFirst,hFirst.not_gt,hDelta,hDelta.not_gt]
  · have hAt : 0 < orient (P.pt v) x (P.pt w) := by rw [hX]; exact mul_pos (by linarith) hDelta
    have hNearFirst := hContFirst.continuousAt.eventually (Ioi_mem_nhds hAt)
    filter_upwards [hNearEnd,hNearFirst] with y hEnd' hFirst
    change (orient (P.pt v) y (P.pt a)*orient (P.pt v) y (P.pt w) < 0 ∧ crossEnd y < 0) ↔
      0 < orient (P.pt v) (P.pt a) y*δ
    simp [hEnd',orient_swap_last (P.pt v) y (P.pt a),hFirst,hDelta]

theorem unrelated_side_stays_clear_near_window (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {v a : Fin n} (hVA : v ≠ a) {x : Point} {s : ℝ} (hS : 0 < s)
    (hRay : x = outwardRay (P.pt v) (P.pt a) s) (hSeen : Sees R (P.pt v) x)
    (hNew : x ∉ Set.range P.pt) {e f : Fin n × Fin n} (he : e ∈ S.sides) (hf : f ∈ S.sides)
    (hPoint : x ∈ segment ℝ (P.pt e.1) (P.pt e.2)) (hDifferent : f ≠ e)
    (hV₁ : v ≠ f.1) (hV₂ : v ≠ f.2) (hA₁ : a ≠ f.1) (hA₂ : a ≠ f.2) :
    ∀ᶠ y in 𝓝 x, ¬ VisibilityTest.Crosses (P.pt v) y (P.pt f.1) (P.pt f.2) := by
  let front := fun y : Point => orient (P.pt v) y (P.pt f.1) * orient (P.pt v) y (P.pt f.2)
  let back := fun y : Point => orient (P.pt f.1) (P.pt f.2) (P.pt v) * orient (P.pt f.1) (P.pt f.2) y
  have hNot : front x ≠ 0 := by
    unfold front
    rw [hRay,ray_event_orientation_scale,ray_event_orientation_scale]
    exact mul_ne_zero (mul_ne_zero (by linarith) (hGP _ _ _ hVA hV₁ hA₁))
      (mul_ne_zero (by linarith) (hGP _ _ _ hVA hV₂ hA₂))
  rcases lt_or_gt_of_ne hNot with hCross | hClear
  · have hV := hGP f.1 f.2 v (S.distinctEndpoints f hf) hV₁.symm hV₂.symm
    have hBack : back x ≠ 0 := by
      apply mul_ne_zero hV
      intro hZero
      have hOther : x ∈ openSegment ℝ (P.pt f.1) (P.pt f.2) :=
        VisibilityTest.mem_openSegment_of_crossing_lines hCross (by unfold orient; ring) hZero
      exact hDifferent (S.uniqueSide f hf e he x (fun u h => hNew ⟨u,h.symm⟩)
        (openSegment_subset_segment ℝ _ _ hOther) hPoint)
    have hPos : 0 < back x := lt_of_le_of_ne
      (le_of_not_gt (fun h => visible_query_no_crossing S hGP hSeen hf ⟨hCross,h⟩)) hBack.symm
    have hCont : Continuous back := by unfold back orient; fun_prop
    filter_upwards [hCont.continuousAt.eventually (Ioi_mem_nhds hPos)] with y hy hBad
    exact hy.not_gt hBad.2
  · have hCont : Continuous front := by unfold front orient; fun_prop
    filter_upwards [hCont.continuousAt.eventually (Ioi_mem_nhds hClear)] with y hy hBad
    exact hy.not_gt hBad.1

end

end ConvexLean.PolygonVisibility.ParentJournal
