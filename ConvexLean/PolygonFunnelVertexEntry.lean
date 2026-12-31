import ConvexLean.PolygonFunnelVertexSweep

/-! The initial active set on an outgoing side is exactly the visible
neighbors at the starting vertex on the filled side of that line. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem vertex_side_turn_positive {v p q x : Point} (hHeight : 0 < orient p q v)
    (hPoint : x ∈ openSegment ℝ p q) : 0 < orient v p x := by
  obtain ⟨u,t,_,ht,hSum,rfl⟩ := hPoint
  rw [orientation_combination _ _ _ _ hSum,show orient v p p = 0 by unfold orient; ring,
    mul_zero,zero_add,orient_cycle v p q]
  exact mul_pos ht hHeight

private theorem visible_target_entry_after_vertex (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {r v : Fin n} (hVR : v ≠ r)
    (hNext : v ≠ B.next r) (hSeen : Sees R (P.pt v) (P.pt r))
    (hHeight : 0 < orient (P.pt r) (P.pt (B.next r)) (P.pt v)) :
    ∀ᶠ y in 𝓝 (P.pt r), y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) →
      ∃ z ∈ openSegment ℝ (P.pt v) y, z ∈ R := by
  let prev := B.next.symm v
  let next := B.next v
  have hPrev : prev ≠ r := by
    intro hEq
    have hCancel : B.next prev = B.next r := congrArg B.next hEq
    exact hNext ((B.next.apply_symm_apply v).symm.trans hCancel)
  have hPrevNonzero : orient (P.pt prev) (P.pt v) (P.pt r) ≠ 0 :=
    hGP prev v r (S.distinctEndpoints _ (B.incoming v)) hPrev hVR
  have hAngle := oriented_filled_angle_in_direction S hLeft B hGP hSeen
  change (if 0 < orient (P.pt prev) (P.pt v) (P.pt next) then
    0 ≤ orient (P.pt prev) (P.pt v) (P.pt r) ∧ 0 ≤ orient (P.pt v) (P.pt next) (P.pt r)
    else 0 ≤ orient (P.pt prev) (P.pt v) (P.pt r) ∨ 0 ≤ orient (P.pt v) (P.pt next) (P.pt r)) at hAngle
  have hLeftNear (hAt : 0 ≤ orient (P.pt prev) (P.pt v) (P.pt r)) :
      ∀ᶠ y in 𝓝 (P.pt r), 0 ≤ orient (P.pt prev) (P.pt v) y := by
    have hCont : Continuous (orient (P.pt prev) (P.pt v)) := by unfold orient; fun_prop
    have hStrict := lt_of_le_of_ne hAt hPrevNonzero.symm
    filter_upwards [hCont.continuousAt.eventually (Ioi_mem_nhds hStrict)] with y hy
    exact hy.le
  have hRightNear (hAt : 0 ≤ orient (P.pt v) (P.pt next) (P.pt r)) :
      ∀ᶠ y in 𝓝 (P.pt r), y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) → 0 ≤ orient (P.pt v) (P.pt next) y := by
    by_cases hEq : next = r
    · filter_upwards [] with y hy
      rw [hEq]
      exact (vertex_side_turn_positive hHeight hy).le
    · have hNonzero := hGP v next r (S.distinctEndpoints _ (B.outgoing v)) hVR hEq
      have hCont : Continuous (orient (P.pt v) (P.pt next)) := by unfold orient; fun_prop
      have hStrict := lt_of_le_of_ne hAt hNonzero.symm
      filter_upwards [hCont.continuousAt.eventually (Ioi_mem_nhds hStrict)] with y hy _
      exact hy.le
  by_cases hConvex : 0 < orient (P.pt prev) (P.pt v) (P.pt next)
  · have hAt : 0 ≤ orient (P.pt prev) (P.pt v) (P.pt r) ∧ 0 ≤ orient (P.pt v) (P.pt next) (P.pt r) := by
      simpa only [ite_eq_left hConvex] using hAngle
    have hConvex' : 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v)) := hConvex
    filter_upwards [hLeftNear hAt.1,hRightNear hAt.2] with y hL hR hy
    apply oriented_filled_angle_has_entry S hLeft B hGP
    rw [ite_eq_left hConvex']
    exact ⟨hL,hR hy⟩
  · have hAt : 0 ≤ orient (P.pt prev) (P.pt v) (P.pt r) ∨ 0 ≤ orient (P.pt v) (P.pt next) (P.pt r) := by
      simpa only [ite_eq_right hConvex] using hAngle
    have hConvex' : ¬ 0 < orient (P.pt (B.next.symm v)) (P.pt v) (P.pt (B.next v)) := hConvex
    rcases hAt with hAt | hAt
    · filter_upwards [hLeftNear hAt] with y hL _
      apply oriented_filled_angle_has_entry S hLeft B hGP
      rw [ite_eq_right hConvex']
      exact Or.inl hL
    · filter_upwards [hRightNear hAt] with y hR hy
      apply oriented_filled_angle_has_entry S hLeft B hGP
      rw [ite_eq_right hConvex']
      exact Or.inr (hR hy)

private theorem unrelated_side_stays_clear_after_vertex (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {v r : Fin n} (hVR : v ≠ r) (hSeen : Sees R (P.pt v) (P.pt r)) {f : Fin n × Fin n} (hf : f ∈ S.sides)
    (hV₁ : v ≠ f.1) (hV₂ : v ≠ f.2) (hR₁ : r ≠ f.1) (hR₂ : r ≠ f.2) :
    ∀ᶠ y in 𝓝 (P.pt r), ¬ VisibilityTest.Crosses (P.pt v) y (P.pt f.1) (P.pt f.2) := by
  let first := fun y => orient (P.pt v) y (P.pt f.1)*orient (P.pt v) y (P.pt f.2)
  let second := fun y => orient (P.pt f.1) (P.pt f.2) (P.pt v)*orient (P.pt f.1) (P.pt f.2) y
  have hFirst : first (P.pt r) ≠ 0 := mul_ne_zero (hGP v r f.1 hVR hV₁ hR₁) (hGP v r f.2 hVR hV₂ hR₂)
  have hSecond : second (P.pt r) ≠ 0 :=
    mul_ne_zero (hGP f.1 f.2 v (S.distinctEndpoints f hf) hV₁.symm hV₂.symm)
      (hGP f.1 f.2 r (S.distinctEndpoints f hf) hR₁.symm hR₂.symm)
  rcases lt_or_gt_of_ne hFirst with hBad | hGood
  · have hGood' : 0 < second (P.pt r) := lt_of_le_of_ne
      (le_of_not_gt fun h => visible_query_no_crossing S hGP hSeen hf ⟨hBad,h⟩) hSecond.symm
    have hCont : Continuous second := by unfold second orient; fun_prop
    filter_upwards [hCont.continuousAt.eventually (Ioi_mem_nhds hGood')] with y hy hCross
    exact hy.not_gt hCross.2
  · have hCont : Continuous first := by unfold first orient; fun_prop
    filter_upwards [hCont.continuousAt.eventually (Ioi_mem_nhds hGood)] with y hy hCross
    exact hy.not_gt hCross.1

private theorem incoming_side_clear_after_vertex (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) {r v : Fin n} (hSeen : Sees R (P.pt v) (P.pt r))
    (hHeight : 0 < orient (P.pt r) (P.pt (B.next r)) (P.pt v)) {y : Point}
    (hy : y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r))) :
    ¬ VisibilityTest.Crosses (P.pt v) y (P.pt (B.next.symm r)) (P.pt r) := by
  let a := P.pt (B.next.symm r)
  let p := P.pt r
  let q := P.pt (B.next r)
  have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hy)
  have hReverse : Sees R (P.pt r) (P.pt v) := by rwa [Sees,segment_symm]
  have hAngle := oriented_filled_angle_in_direction S hLeft B hGP hReverse
  change (if 0 < orient a p q then 0 ≤ orient a p (P.pt v) ∧ 0 ≤ orient p q (P.pt v)
    else 0 ≤ orient a p (P.pt v) ∨ 0 ≤ orient p q (P.pt v)) at hAngle
  intro hCross
  by_cases hConvex : 0 < orient a p q
  · rw [ite_eq_left hConvex] at hAngle
    have hY : 0 ≤ orient a p y := by
      obtain ⟨u,t,_,ht,hSum,rfl⟩ := hy
      rw [orientation_combination _ _ _ _ hSum,show orient a p p = 0 by unfold orient; ring,mul_zero,zero_add]
      exact mul_nonneg ht.le hConvex.le
    exact (mul_nonneg hAngle.1 hY).not_gt hCross.2
  · have hNonzero := hGP (B.next.symm r) r (B.next r) (S.distinctEndpoints _ (B.incoming r))
        (B.distinctNeighbors r) (S.distinctEndpoints _ (B.outgoing r))
    have hReflex : orient a p q < 0 := lt_of_le_of_ne (le_of_not_gt hConvex) hNonzero
    obtain ⟨z,hFirst,hSecond⟩ := hCross.intersection
    have hUpper : 0 < orient p q z := by
      obtain ⟨u,t,hu,_,hSum,rfl⟩ := hFirst
      rw [orientation_combination _ _ _ _ hSum,hZero,mul_zero,add_zero]
      exact mul_pos hu hHeight
    have hLower : orient p q z < 0 := by
      obtain ⟨u,t,hu,_,hSum,rfl⟩ := hSecond
      rw [orientation_combination _ _ _ _ hSum,show orient p q p = 0 by simp [orient],mul_zero,add_zero,
        ← orient_cycle a p q]
      exact mul_neg_of_pos_of_neg hu hReflex
    exact hUpper.not_gt hLower

private theorem visible_left_target_stays_visible_after_vertex (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun w => (P.pt w).1)
    {r v : Fin n} (hVR : v ≠ r) (hVQ : v ≠ B.next r) (hSeen : Sees R (P.pt v) (P.pt r))
    (hHeight : 0 < orient (P.pt r) (P.pt (B.next r)) (P.pt v)) :
    ∀ᶠ y in 𝓝 (P.pt r), y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) → Sees R (P.pt v) y := by
  have hEntry := visible_target_entry_after_vertex S hLeft B hGP hVR hVQ hSeen hHeight
  let otherSides := S.sides.filter fun f => v ≠ f.1 ∧ v ≠ f.2 ∧ r ≠ f.1 ∧ r ≠ f.2
  have hOther := finite_eventually otherSides
    (fun f y => ¬ VisibilityTest.Crosses (P.pt v) y (P.pt f.1) (P.pt f.2)) (l := 𝓝 (P.pt r)) (by
      intro f hf
      obtain ⟨hfSide,hv1,hv2,hr1,hr2⟩ := Finset.mem_filter.mp hf
      exact unrelated_side_stays_clear_after_vertex S hGP hVR hSeen hfSide hv1 hv2 hr1 hr2)
  let otherVertices := (Finset.univ.erase v).erase r
  have hGeneric := finite_eventually otherVertices (fun w y => orient (P.pt v) y (P.pt w) ≠ 0) (l := 𝓝 (P.pt r)) (by
    intro w hw
    have hWN : w ≠ r ∧ w ≠ v ∧ w ∈ (Finset.univ : Finset (Fin n)) := by
      simpa only [otherVertices,Finset.mem_erase] using hw
    have hNonzero := hGP v r w hVR hWN.2.1.symm hWN.1.symm
    have hCont : Continuous (fun y => orient (P.pt v) y (P.pt w)) := by unfold orient; fun_prop
    exact hCont.continuousAt.eventually (isOpen_ne.mem_nhds hNonzero))
  filter_upwards [hEntry,hOther,hGeneric] with y hIn hRest hGeneric hy
  apply visible_query_of_no_crossing S hX
  · have hFront := S.onFrontier _ (B.outgoing r) (openSegment_subset_segment ℝ _ _ hy)
    simpa only [S.closed.closure_eq] using frontier_subset_closure hFront
  · intro w hWV
    by_cases hWR : w = r
    · subst w
      rw [orient_swap_last (P.pt v) y (P.pt r),neg_ne_zero]
      exact (vertex_side_turn_positive hHeight hy).ne'
    · exact hGeneric w (by simp [otherVertices,hWV,hWR])
  · exact hIn hy
  · intro f hf hBad
    by_cases hIncV : v = f.1 ∨ v = f.2
    · have hZero : orient (P.pt f.1) (P.pt f.2) (P.pt v) = 0 := by
        rcases hIncV with h | h <;> rw [h] <;> unfold orient <;> ring
      have hProd := hBad.2
      rw [hZero,zero_mul] at hProd
      exact lt_irrefl _ hProd
    by_cases hIncR : r = f.1 ∨ r = f.2
    · rcases B.incident r f hf (hIncR.imp Eq.symm Eq.symm) with hIncoming | hOutgoing
      · rw [hIncoming] at hBad
        exact incoming_side_clear_after_vertex S hLeft B hGP hSeen hHeight hy hBad
      · rw [hOutgoing] at hBad
        have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hy)
        have hProd := hBad.2
        rw [hZero,mul_zero] at hProd
        exact lt_irrefl _ hProd
    exact hRest f (Finset.mem_filter.mpr ⟨hf,(not_or.mp hIncV).1,(not_or.mp hIncV).2,
      (not_or.mp hIncR).1,(not_or.mp hIncR).2⟩) hBad

/-- A single orientation comparison filters the visible endpoint list
to the initial active list of the outgoing side. -/
theorem active_near_outgoing_side_iff (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (B : S.CyclicBoundary) (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun w => (P.pt w).1)
    (r v : Fin n) :
    ∀ᶠ y in 𝓝 (P.pt r), y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) →
      (Sees R (P.pt v) y ↔ Sees R (P.pt v) (P.pt r) ∧ 0 ≤ orient (P.pt r) (P.pt (B.next r)) (P.pt v)) := by
  have hSide : segment ℝ (P.pt r) (P.pt (B.next r)) ⊆ R := by
    refine (S.onFrontier _ (B.outgoing r)).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  by_cases hVR : v = r
  · subst v
    filter_upwards [] with y hy
    have hVisible := ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
      (openSegment_subset_segment ℝ _ _ hy)).trans hSide
    have hSelf : Sees R (P.pt r) (P.pt r) := by
      simpa [Sees] using hSide (left_mem_segment ℝ (P.pt r) (P.pt (B.next r)))
    exact ⟨fun _ => ⟨hSelf,by simp [orient]⟩,fun _ => hVisible⟩
  by_cases hVQ : v = B.next r
  · subst v
    filter_upwards [] with y hy
    have hVisible := ((convex_segment _ _).segment_subset (right_mem_segment ℝ _ _)
      (openSegment_subset_segment ℝ _ _ hy)).trans hSide
    have hSeen : Sees R (P.pt (B.next r)) (P.pt r) := by rw [Sees,segment_symm]; exact hSide
    exact ⟨fun _ => ⟨hSeen,by simp [orient,mul_comm]⟩,fun _ => hVisible⟩
  by_cases hSeen : Sees R (P.pt v) (P.pt r)
  · by_cases hHeight : 0 < orient (P.pt r) (P.pt (B.next r)) (P.pt v)
    · have hNear := visible_left_target_stays_visible_after_vertex S hLeft B hGP hX hVR hVQ hSeen hHeight
      filter_upwards [hNear] with y hy hOn
      exact ⟨fun _ => ⟨hSeen,hHeight.le⟩,fun _ => hy hOn⟩
    · have hNonzero := hGP r (B.next r) v (S.distinctEndpoints _ (B.outgoing r)) (Ne.symm hVR) (Ne.symm hVQ)
      have hNeg := lt_of_le_of_ne (le_of_not_gt hHeight) hNonzero
      filter_upwards [] with y hy
      constructor
      · intro hV
        have hReverse : Sees R y (P.pt v) := by rwa [Sees,segment_symm]
        exact (hNeg.not_ge (side_visible_point_in_left_half S hLeft (B.outgoing r) hy hReverse)).elim
      · exact fun h => (hNeg.not_ge h.2).elim
  · have hClosed := sees_from_closed S.closed (P.pt v)
    have hNear : ∀ᶠ y in 𝓝 (P.pt r), ¬ Sees R (P.pt v) y := hClosed.isOpen_compl.mem_nhds hSeen
    filter_upwards [hNear] with y hy _
    exact ⟨fun h => (hy h).elim,fun h => (hSeen h.1).elim⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
