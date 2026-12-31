import ConvexLean.PolygonFunnelWindowEntry
import ConvexLean.FiniteStability

/-! A proper reached window has a visible side and an invisible side.
The side is determined by the two incident edges at the blocker. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology
open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem window_visibility_near_iff_clear_direction (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) {v a : Fin n} (hVA : v ≠ a) {s : ℝ} (hs : 0 < s)
    (hTarget : Sees R (P.pt v) (P.pt a)) (hReached : Sees R (P.pt a) (outwardRay (P.pt v) (P.pt a) s))
    {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hPoint : outwardRay (P.pt v) (P.pt a) s ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) :
    ∀ᶠ y in 𝓝 (outwardRay (P.pt v) (P.pt a) s),
      y ∈ segment ℝ (P.pt e.1) (P.pt e.2) → orient (P.pt v) (P.pt a) y ≠ 0 →
        (Sees R (P.pt v) y ↔ windowClearDirection B v a y) := by
  let x := outwardRay (P.pt v) (P.pt a) s
  let previous := B.next.symm a
  let next := B.next a
  have hSeen : Sees R (P.pt v) x := visible_ray_from_base hTarget ⟨hs.le,hReached⟩
  have hNew : x ∉ Set.range P.pt := by
    rintro ⟨w,hw⟩
    exact VisibilityTest.openSegment_nonvertex hGP (S.distinctEndpoints e he) hPoint w hw.symm
  have hP := S.distinctEndpoints _ (B.incoming a)
  have hN := S.distinctEndpoints _ (B.outgoing a)
  have hCross (w : Fin n) (hAW : a ≠ w) : ∀ᶠ y in 𝓝 x,
      VisibilityTest.Crosses (P.pt v) y (P.pt a) (P.pt w) ↔
        0 < orient (P.pt v) (P.pt a) y * orient (P.pt v) (P.pt a) (P.pt w) := by
    by_cases hVW : v = w
    · subst w
      filter_upwards [] with y
      simp [VisibilityTest.Crosses,orient]
    · exact window_blocker_side_crosses_near hGP hVA hVW hAW hs
  let otherSides := S.sides.filter fun f => f ≠ e ∧ v ≠ f.1 ∧ v ≠ f.2 ∧ a ≠ f.1 ∧ a ≠ f.2
  have hOther := finite_eventually otherSides
    (fun f y => ¬ VisibilityTest.Crosses (P.pt v) y (P.pt f.1) (P.pt f.2)) (l := 𝓝 x) (by
      intro f hf
      obtain ⟨hfSide,hfNe,hv1,hv2,ha1,ha2⟩ := Finset.mem_filter.mp hf
      exact unrelated_side_stays_clear_near_window S hGP hVA hs rfl hSeen hNew he hfSide
        (openSegment_subset_segment ℝ _ _ hPoint) hfNe hv1 hv2 ha1 ha2)
  let otherVertices := (Finset.univ.erase v).erase a
  have hGeneric := finite_eventually otherVertices (fun w y => orient (P.pt v) y (P.pt w) ≠ 0) (l := 𝓝 x) (by
    intro w hw
    have hWN : w ≠ a ∧ w ≠ v ∧ w ∈ (Finset.univ : Finset (Fin n)) := by
      simpa only [otherVertices,Finset.mem_erase] using hw
    have hNonzero : orient (P.pt v) x (P.pt w) ≠ 0 := by
      change orient (P.pt v) (outwardRay (P.pt v) (P.pt a) s) (P.pt w) ≠ 0
      rw [ray_event_orientation_scale]
      exact mul_ne_zero (by linarith) (hGP _ _ _ hVA hWN.2.1.symm hWN.1.symm)
    have hCont : Continuous (fun y => orient (P.pt v) y (P.pt w)) := by unfold orient; fun_prop
    exact hCont.continuousAt.eventually (isOpen_ne.mem_nhds hNonzero))
  have hEntry := clear_window_direction_preserves_entry S hLeft B hGP hVA hs hTarget hReached
  filter_upwards [hCross previous hP.symm,hCross next hN,hOther,hGeneric,hEntry] with y hPrev hNext hOther hGeneric hEntry hy hTransverse
  have hPrev' : VisibilityTest.Crosses (P.pt v) y (P.pt previous) (P.pt a) ↔
      0 < orient (P.pt v) (P.pt a) y*orient (P.pt v) (P.pt a) (P.pt previous) :=
    (crosses_swap_side (P.pt v) y (P.pt a) (P.pt previous)).trans hPrev
  constructor
  · intro hVis
    refine ⟨le_of_not_gt fun h => ?_,le_of_not_gt fun h => ?_⟩
    · exact visible_query_no_crossing S hGP hVis (B.incoming a) (hPrev'.mpr h)
    · exact visible_query_no_crossing S hGP hVis (B.outgoing a) (hNext.mpr h)
  · intro hClear
    apply visible_query_of_no_crossing S hX
    · have hFront := S.onFrontier e he hy
      simpa only [S.closed.closure_eq] using frontier_subset_closure hFront
    · intro w hWV
      by_cases hWA : w = a
      · subst w
        rwa [orient_swap_last (P.pt v) y (P.pt a),neg_ne_zero]
      · exact hGeneric w (by simp [otherVertices,hWV,hWA])
    · exact hEntry hClear
    · intro f hf hBad
      by_cases hfE : f = e
      · subst f
        have hZero := segment_collinear hy
        have hCrossing := hBad.2
        rw [hZero,mul_zero] at hCrossing
        exact (lt_irrefl _ hCrossing)
      by_cases hV : v = f.1 ∨ v = f.2
      · have hZero : orient (P.pt f.1) (P.pt f.2) (P.pt v) = 0 := by
          rcases hV with hV | hV <;> rw [hV] <;> unfold orient <;> ring
        have hCrossing := hBad.2
        rw [hZero,zero_mul] at hCrossing
        exact (lt_irrefl _ hCrossing)
      by_cases hA : a = f.1 ∨ a = f.2
      · rcases B.incident a f hf (hA.imp Eq.symm Eq.symm) with hfA | hfA
        · rw [hfA] at hBad
          exact hClear.1.not_gt (hPrev'.mp hBad)
        · rw [hfA] at hBad
          exact hClear.2.not_gt (hNext.mp hBad)
      exact hOther f (Finset.mem_filter.mpr ⟨hf,hfE,(not_or.mp hV).1,(not_or.mp hV).2,
        (not_or.mp hA).1,(not_or.mp hA).2⟩) hBad

def windowObstacleSide {S : PolygonSides P R} (B : S.CyclicBoundary) (v a : Fin n) : ℝ :=
  orient (P.pt v) (P.pt a) (P.pt (B.next.symm a)) + orient (P.pt v) (P.pt a) (P.pt (B.next a))

private theorem window_obstacle_signs {S : PolygonSides P R} (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {v a : Fin n} (hVA : v ≠ a) {s : ℝ} (hs : 0 < s)
    (hTarget : Sees R (P.pt v) (P.pt a)) (hReached : Sees R (P.pt a) (outwardRay (P.pt v) (P.pt a) s)) :
    let left := orient (P.pt v) (P.pt a) (P.pt (B.next.symm a))
    let right := orient (P.pt v) (P.pt a) (P.pt (B.next a))
    (left ≤ 0 ∧ right ≤ 0 ∧ windowObstacleSide B v a < 0) ∨
    (0 ≤ left ∧ 0 ≤ right ∧ 0 < windowObstacleSide B v a) := by
  rcases (reached_ray_blocker_reflex_same_side S hLeft B hGP hVA hs hTarget hReached).2 with
    h | h | h | h
  · exact Or.inl ⟨h.1,h.2.le,add_neg_of_nonpos_of_neg h.1 h.2⟩
  · exact Or.inl ⟨h.1.le,h.2,add_neg_of_neg_of_nonpos h.1 h.2⟩
  · exact Or.inr ⟨h.1,h.2.le,add_pos_of_nonneg_of_pos h.1 h.2⟩
  · exact Or.inr ⟨h.1.le,h.2,add_pos_of_pos_of_nonneg h.1 h.2⟩

private theorem clear_direction_iff_product_negative {S : PolygonSides P R} (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {v a : Fin n} (hVA : v ≠ a) {s : ℝ} (hs : 0 < s)
    (hTarget : Sees R (P.pt v) (P.pt a)) (hReached : Sees R (P.pt a) (outwardRay (P.pt v) (P.pt a) s))
    {y : Point} (hy : orient (P.pt v) (P.pt a) y ≠ 0) :
    windowClearDirection B v a y ↔ orient (P.pt v) (P.pt a) y*windowObstacleSide B v a < 0 := by
  let f := orient (P.pt v) (P.pt a) y
  let l := orient (P.pt v) (P.pt a) (P.pt (B.next.symm a))
  let r := orient (P.pt v) (P.pt a) (P.pt (B.next a))
  have hSign := window_obstacle_signs hLeft B hGP hVA hs hTarget hReached
  change f*l ≤ 0 ∧ f*r ≤ 0 ↔ f*(l+r) < 0
  have hSum : l+r ≠ 0 := hSign.elim (fun h => h.2.2.ne) (fun h => h.2.2.ne')
  constructor
  · rintro ⟨hL,hR⟩
    exact lt_of_le_of_ne (by rw [mul_add]; exact add_nonpos hL hR) (mul_ne_zero hy hSum)
  · intro hProduct
    rcases hSign with ⟨hL,hR,hSum⟩ | ⟨hL,hR,hSum⟩
    · have hF : 0 < f := ((mul_neg_iff.mp hProduct).resolve_right (fun h => hSum.not_gt h.2)).1
      exact ⟨mul_nonpos_of_nonneg_of_nonpos hF.le hL,mul_nonpos_of_nonneg_of_nonpos hF.le hR⟩
    · have hF : f < 0 := ((mul_neg_iff.mp hProduct).resolve_left (fun h => hSum.not_gt h.2)).1
      exact ⟨mul_nonpos_of_nonpos_of_nonneg hF.le hL,mul_nonpos_of_nonpos_of_nonneg hF.le hR⟩

/-- Evaluate the visibility state just after passing the window, using
the outgoing direction and the two incident sides at its blocker. -/
def windowVisibilityAfter {S : PolygonSides P R} (B : S.CyclicBoundary) (v a : Fin n) (endPoint : Point) :
    Counted Bool := ⟨decide (orient (P.pt v) (P.pt a) endPoint*windowObstacleSide B v a < 0),64⟩

theorem windowVisibilityAfter_verified (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) {v a : Fin n} (hVA : v ≠ a)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {t s : ℝ}
    (hHit : (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (t,s))
    (hTarget : Sees R (P.pt v) (P.pt a))
    (hReached : Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) t)) :
    let decision := windowVisibilityAfter B v a (P.pt e.2)
    decision.steps = 64 ∧ ∀ᶠ u in 𝓝 t, u ∈ Set.Ioo (0 : ℝ) 1 → u ≠ t →
      (Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) u) ↔
        (t < u ∧ decision.out = true) ∨ (u < t ∧ decision.out = false)) := by
  refine ⟨rfl,?_⟩
  let p := P.pt e.1
  let q := P.pt e.2
  let point := sideParameterPoint p q
  let top := orient (P.pt v) (P.pt a) q
  let obstacle := windowObstacleSide B v a
  have hVX : (P.pt a).1 ≠ (P.pt v).1 := fun h => hVA (hX h).symm
  obtain ⟨hT,hs,hRay,_⟩ := (raySideIntersection_exact hVX).mp hHit
  have hRay' : point t = outwardRay (P.pt v) (P.pt a) s := hRay
  have hReached' : Sees R (P.pt a) (outwardRay (P.pt v) (P.pt a) s) := hRay' ▸ hReached
  have hOpen : point t ∈ openSegment ℝ p q := ⟨1-t,t,sub_pos.mpr hT.2,hT.1,by ring,rfl⟩
  have hTop : 0 < top := ((raySideIntersection_exists_iff_cone hVX
    (reached_ray_hit_has_positive_side_turn S hLeft he hVX hHit hReached)).mp ⟨t,s,hHit⟩).2
  have hObstacle : obstacle ≠ 0 := (window_obstacle_signs hLeft B hGP hVA hs hTarget hReached').elim
    (fun h => h.2.2.ne) (fun h => h.2.2.ne')
  have hAt : orient (P.pt v) (P.pt a) (point t) = 0 := by
    rw [hRay']
    unfold outwardRay orient
    change ((P.pt a).1-(P.pt v).1)*((P.pt a).2+s*((P.pt a).2-(P.pt v).2)-(P.pt v).2)-
      ((P.pt a).2-(P.pt v).2)*((P.pt a).1+s*((P.pt a).1-(P.pt v).1)-(P.pt v).1) = 0
    ring
  have hEval (u : ℝ) : orient (P.pt v) (P.pt a) (point u) = ((u-t)/(1-t))*top := by
    let bottom := orient (P.pt v) (P.pt a) p
    have hMix (r : ℝ) : orient (P.pt v) (P.pt a) (point r) = (1-r)*bottom+r*top :=
      orientation_combination _ _ _ _ (by ring)
    rw [hMix t] at hAt
    rw [hMix u]
    field_simp [sub_ne_zero.mpr hT.2.ne']
    linear_combination (1-u)*hAt
  have hLocal := window_visibility_near_iff_clear_direction S hLeft B hGP hX hVA hs hTarget hReached' he
    (hRay' ▸ hOpen)
  have hContinuous : Continuous point := by unfold point sideParameterPoint; fun_prop
  have hLocal' : ∀ᶠ y in 𝓝 (point t), y ∈ segment ℝ p q → orient (P.pt v) (P.pt a) y ≠ 0 →
      (Sees R (P.pt v) y ↔ windowClearDirection B v a y) := by rw [hRay']; exact hLocal
  have hNearby := hContinuous.continuousAt.eventually hLocal'
  filter_upwards [hNearby] with u hNear hu hDifferent
  have hOn : point u ∈ segment ℝ p q := ⟨1-u,u,sub_nonneg.mpr hu.2.le,hu.1.le,by ring,rfl⟩
  have hMove : orient (P.pt v) (P.pt a) (point u) ≠ 0 := by
    rw [hEval]
    exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hDifferent) (sub_pos.mpr hT.2).ne') hTop.ne'
  rw [show sideParameterPoint p q u = point u from rfl,hNear hOn hMove,
    clear_direction_iff_product_negative hLeft B hGP hVA hs hTarget hReached' hMove,hEval]
  change ((u-t)/(1-t))*top*obstacle < 0 ↔
    (t < u ∧ decide (top*obstacle < 0) = true) ∨ (u < t ∧ decide (top*obstacle < 0) = false)
  rw [mul_assoc]
  rcases lt_or_gt_of_ne hDifferent with hBefore | hAfter
  · have hCoefficient : (u-t)/(1-t) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hBefore) (sub_pos.mpr hT.2)
    have hProduct : top*obstacle ≠ 0 := mul_ne_zero hTop.ne' hObstacle
    have hPositive : 0 < top*obstacle ↔ ¬ top*obstacle < 0 :=
      ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (le_of_not_gt h) hProduct.symm⟩
    simp only [mul_neg_iff,hCoefficient,hCoefficient.not_gt,false_and,true_and,false_or,hBefore,
      hBefore.not_gt,decide_eq_false_iff_not]
    simpa only [mul_neg_iff] using hPositive
  · have hCoefficient : 0 < (u-t)/(1-t) := div_pos (sub_pos.mpr hAfter) (sub_pos.mpr hT.2)
    simp [mul_neg_iff,hCoefficient,hCoefficient.not_gt,hAfter,hAfter.not_gt]

end

end ConvexLean.PolygonVisibility.ParentJournal
