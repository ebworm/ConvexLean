import ConvexLean.PolygonFunnelWindowToggle
import ConvexLean.PolygonFunnelKineticPrefix

/-! The moving source's visible directions occupy one half-turn along
an open boundary side. Their order cannot change before another event. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem side_visible_point_in_left_half (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {x y : Point}
    (hx : x ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) (hSeen : Sees R x y) :
    0 ≤ orient (P.pt e.1) (P.pt e.2) y := by
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hx)
  by_contra! hBad
  obtain ⟨r,hr,hBall⟩ := hLeft e he x hx
  have hCl : x ∈ closure (openSegment ℝ x y) := segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨z,hNear,hInside⟩ := mem_closure_iff_nhds.mp hCl _ (Metric.ball_mem_nhds _ hr)
  have hIn : z ∈ R := hSeen (openSegment_subset_segment ℝ _ _ hInside)
  have hOutside : orient (P.pt e.1) (P.pt e.2) z < 0 := by
    obtain ⟨u,t,_,ht,hSum,rfl⟩ := hInside
    rw [orientation_combination _ _ _ _ hSum,hLine,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg ht hBad
  exact (hBall z hNear).2 hOutside hIn

theorem side_visible_vertex_has_positive_height (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) {e : Fin n × Fin n} (he : e ∈ S.sides) {x : Point}
    (hx : x ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) {v : Fin n} (hSeen : Sees R x (P.pt v))
    (hv₁ : v ≠ e.1) (hv₂ : v ≠ e.2) : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt v) :=
  lt_of_le_of_ne (side_visible_point_in_left_half S hLeft he hx hSeen)
    (hGP e.1 e.2 v (S.distinctEndpoints e he) hv₁.symm hv₂.symm).symm

theorem height_outward (p q v a : Point) (s : ℝ) :
    orient p q (outwardRay v a s) = orient p q a+s*(orient p q a-orient p q v) := by
  unfold outwardRay orient
  change (q.1-p.1)*(a.2+s*(a.2-v.2)-p.2)-(q.2-p.2)*(a.1+s*(a.1-v.1)-p.1) = _
  ring

private theorem visible_pair_alignment_event {v a : Fin n} (F : RootPaths P R v)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P) {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hX : (P.pt a).1 ≠ (P.pt v).1) {t : ℝ} (hT : t ∈ Set.Ioo (0 : ℝ) 1)
    (hHeight : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt a))
    (hFurther : orient (P.pt e.1) (P.pt e.2) (P.pt a) < orient (P.pt e.1) (P.pt e.2) (P.pt v))
    (hAligned : orient (sideParameterPoint (P.pt e.1) (P.pt e.2) t) (P.pt v) (P.pt a) = 0)
    (hSeenV : Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) t))
    (hSeenA : Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) t)) :
    F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) t) := by
  let p := P.pt e.1
  let q := P.pt e.2
  let x := sideParameterPoint p q t
  let s := (x.1-(P.pt a).1)/((P.pt a).1-(P.pt v).1)
  have hAligned' : orient (P.pt v) (P.pt a) x = 0 := by rw [← orient_cycle x (P.pt v) (P.pt a)]; exact hAligned
  have hRay : x = outwardRay (P.pt v) (P.pt a) s := point_on_ray_of_orientation_zero hX hAligned'
  have hOn : x ∈ segment ℝ p q := ⟨1-t,t,sub_nonneg.mpr hT.2.le,hT.1.le,by ring,rfl⟩
  have hZero := segment_collinear hOn
  rw [hRay,height_outward] at hZero
  have hSigned : s*(orient p q (P.pt a)-orient p q (P.pt v)) < 0 := by linarith only [hHeight,hZero]
  have hS : 0 < s := ((mul_neg_iff.mp hSigned).resolve_right (fun h => (sub_neg.mpr hFurther).not_gt h.2)).1
  have hTurn : 0 < orient (P.pt a) p q := by rwa [orient_cycle]
  have hOff : ¬ (orient (P.pt v) (P.pt a) p = 0 ∧ orient (P.pt v) (P.pt a) q = 0) := by
    rintro ⟨hStart,_⟩
    have hFactor := (ray_side_orientation_factors hRay).1
    rw [hStart,mul_zero] at hFactor
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hT.1) hTurn).ne hFactor.symm
  have hHit := (raySideIntersection_exact hX).mpr ⟨hT,hS,hRay,hOff⟩
  have hBetween : P.pt a ∈ segment ℝ (P.pt v) x := by rw [hRay]; exact ray_base_between hS.le
  have hArc := ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hBetween).trans hSeenV
  exact raySideIntersection_is_visibility_event S F he hX hHit hArc hSeenA hGP

theorem two_visible_directions_align_only_at_event {v a : Fin n} (F : RootPaths P R v) (A : RootPaths P R a)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) (hVA : v ≠ a)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {t : ℝ} (hT : t ∈ Set.Ioo (0 : ℝ) 1)
    (hVE : v ≠ e.1 ∧ v ≠ e.2) (hAE : a ≠ e.1 ∧ a ≠ e.2)
    (hSeenV : Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) t))
    (hSeenA : Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) t))
    (hAligned : orient (sideParameterPoint (P.pt e.1) (P.pt e.2) t) (P.pt v) (P.pt a) = 0) :
    F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) t) ∨
      A.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) t) := by
  let p := P.pt e.1
  let q := P.pt e.2
  let x := sideParameterPoint p q t
  have hOpen : x ∈ openSegment ℝ p q := ⟨1-t,t,sub_pos.mpr hT.2,hT.1,by ring,rfl⟩
  have hv : Sees R x (P.pt v) := by rw [Sees,segment_symm]; exact hSeenV
  have ha : Sees R x (P.pt a) := by rw [Sees,segment_symm]; exact hSeenA
  have hHeightV := side_visible_vertex_has_positive_height S hLeft hGP he hOpen hv hVE.1 hVE.2
  have hHeightA := side_visible_vertex_has_positive_height S hLeft hGP he hOpen ha hAE.1 hAE.2
  have hX' : (P.pt a).1 ≠ (P.pt v).1 := fun h => hVA (hX h).symm
  have hDifferent : orient p q (P.pt a) ≠ orient p q (P.pt v) := by
    intro hEqual
    have hAligned' : orient (P.pt v) (P.pt a) x = 0 := by rw [← orient_cycle x (P.pt v) (P.pt a)]; exact hAligned
    have hRay := point_on_ray_of_orientation_zero hX' hAligned'
    have hZero := segment_collinear (openSegment_subset_segment ℝ _ _ hOpen)
    rw [hRay,height_outward,hEqual,sub_self,mul_zero,add_zero] at hZero
    exact hHeightV.ne' hZero
  rcases lt_or_gt_of_ne hDifferent with hFurther | hFurther
  · exact Or.inl (visible_pair_alignment_event F S hGP he hX' hT hHeightA hFurther hAligned hSeenV hSeenA)
  · have hReverse : orient x (P.pt a) (P.pt v) = 0 := by
      rw [orient_swap_last,show orient x (P.pt v) (P.pt a) = 0 from hAligned,neg_zero]
    exact Or.inr (visible_pair_alignment_event A S hGP he hX'.symm hT hHeightV hFurther hReverse hSeenA hSeenV)

/-- The strict radial comparison of two active nonendpoint vertices is
constant until some visibility event occurs on the boundary side. -/
theorem visible_fan_order_constant_between_events {v a : Fin n} (F : RootPaths P R v) (A : RootPaths P R a)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun w => (P.pt w).1) (hVA : v ≠ a)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo hi s t : ℝ} (hLo : 0 ≤ lo) (hHi : hi ≤ 1)
    (hs : s ∈ Set.Ioo lo hi) (ht : t ∈ Set.Ioo lo hi)
    (hVE : v ≠ e.1 ∧ v ≠ e.2) (hAE : a ≠ e.1 ∧ a ≠ e.2)
    (hSeenV : Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) s))
    (hSeenA : Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) s))
    (hNoV : ∀ r ∈ Set.Ioo lo hi, ¬ F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r))
    (hNoA : ∀ r ∈ Set.Ioo lo hi, ¬ A.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r)) :
    (0 < orient (sideParameterPoint (P.pt e.1) (P.pt e.2) s) (P.pt v) (P.pt a)) ↔
      0 < orient (sideParameterPoint (P.pt e.1) (P.pt e.2) t) (P.pt v) (P.pt a) := by
  let point := sideParameterPoint (P.pt e.1) (P.pt e.2)
  let turn := fun r => orient (point r) (P.pt v) (P.pt a)
  let I := Set.Ioo lo hi
  have hCont : Continuous turn := by unfold turn point sideParameterPoint orient; fun_prop
  have hNoZero (r : ℝ) (hr : r ∈ I) : turn r ≠ 0 := by
    intro hZero
    have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hLo.trans_lt hr.1,hr.2.trans_le hHi⟩
    have hV := F.visible_along_event_free_prefix S hGP he hLo hHi hs hSeenV hNoV r ⟨hr.1.le,hr.2.le⟩
    have hA := A.visible_along_event_free_prefix S hGP he hLo hHi hs hSeenA hNoA r ⟨hr.1.le,hr.2.le⟩
    exact (two_visible_directions_align_only_at_event F A S hLeft hGP hX hVA he hr' hVE hAE hV hA hZero).elim
      (hNoV r hr) (hNoA r hr)
  let U := {r | 0 < turn r}
  let V := {r | turn r < 0}
  have hU : IsOpen U := by
    change IsOpen (turn ⁻¹' Set.Ioi (0 : ℝ))
    exact isOpen_Ioi.preimage hCont
  have hV : IsOpen V := by
    change IsOpen (turn ⁻¹' Set.Iio (0 : ℝ))
    exact isOpen_Iio.preimage hCont
  have hDisjoint : Disjoint U V := Set.disjoint_left.mpr (fun r hrU hrV =>
    (show 0 < turn r from hrU).not_gt (show turn r < 0 from hrV))
  have hCover : I ⊆ U ∪ V := by
    intro r hr
    rcases lt_or_gt_of_ne (hNoZero r hr) with hNeg | hPos
    · exact Or.inr hNeg
    · exact Or.inl hPos
  change (0 < turn s) ↔ 0 < turn t
  rcases isPreconnected_Ioo.subset_or_subset hU hV hDisjoint hCover with hAll | hAll
  · exact ⟨fun _ => hAll ht,fun _ => hAll hs⟩
  · exact ⟨fun h => ((hAll hs : turn s < 0).not_gt h).elim,
      fun h => ((hAll ht : turn t < 0).not_gt h).elim⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
