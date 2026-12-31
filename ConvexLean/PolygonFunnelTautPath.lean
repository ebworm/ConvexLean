import ConvexLean.PolygonFunnelCorridor
import ConvexLean.PolygonFunnelFirstFace

/-! Tautness of the contact sequence through a triangulated corridor. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List

noncomputable section

variable {R : Set Point} {a b : Point} {T : ℝ} {f : ℝ → Point}

/-- Every time interval in a minimum-time route gives a minimum-time subroute. -/
theorem Travel.minimum_subroute (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∃ g, Travel R (f s) (f t) (t-s) g ∧ ∀ U w, Travel R (f s) (f t) U w → t-s ≤ U := by
  obtain ⟨middle,hMiddle⟩ := h.restrict hst
  refine ⟨middle,hMiddle,?_⟩
  intro U w hw
  obtain ⟨pre,hPre⟩ := h.restrict hs
  obtain ⟨post,hPost⟩ := h.restrict ht
  rw [h.starts,sub_zero] at hPre
  rw [h.arrivesAt] at hPost
  obtain ⟨suffix,hSuffix⟩ := hw.append hPost
  obtain ⟨route,hRoute⟩ := hPre.append hSuffix
  have hLower := optimal _ _ hRoute
  linarith

/-- Two consecutive visible legs of a minimum-time route do not form an angle
at a point in the region's interior. -/
theorem Travel.interior_contact_collinear (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T)
    (hLeft : Sees R (f s) (f r)) (hRight : Sees R (f r) (f t)) (hInside : f r ∈ interior R) :
    orient (f r) (f s) (f t) = 0 := by
  by_contra hTurn
  obtain ⟨path,hPath,hShort⟩ := interior_corner_shorter hLeft hRight hInside hTurn
  have hBefore := h.distance_eq_duration_of_visible optimal hs hsr (hrt.trans ht) hLeft
  have hAfter := h.distance_eq_duration_of_visible optimal (hs.trans hsr) hrt ht hRight
  obtain ⟨_,_,hMinimum⟩ := h.minimum_subroute optimal hs (hsr.trans hrt) ht
  obtain ⟨route,hRoute⟩ := travel_of_pointWalk hPath (h.stays s)
  have hLower := hMinimum _ _ hRoute
  linarith

private theorem point_mem_line_of_zero_orientation {u v x : Point}
    (hNe : u ≠ v) (hZero : orient u v x = 0) :
    x ∈ Set.range (AffineMap.lineMap u v : ℝ → Point) := by
  by_cases hX : u.1 = v.1
  · have hY : v.2-u.2 ≠ 0 := sub_ne_zero.mpr (fun he => hNe (Prod.ext hX he.symm))
    have hVert := hZero
    unfold orient at hVert
    rw [← hX,sub_self,zero_mul,zero_sub,neg_eq_zero] at hVert
    have hEqX := sub_eq_zero.mp ((mul_eq_zero.mp hVert).resolve_left hY)
    let k := (x.2-u.2)/(v.2-u.2)
    have hScale : k*(v.2-u.2) = x.2-u.2 := div_mul_cancel₀ _ hY
    refine ⟨k,?_⟩
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext
    · change k*(v.1-u.1)+u.1 = x.1
      rw [← hX,sub_self,mul_zero,zero_add,hEqX]
    · change k*(v.2-u.2)+u.2 = x.2
      rw [hScale,sub_add_cancel]
  · have hDenom : v.1-u.1 ≠ 0 := sub_ne_zero.mpr (fun he => hX he.symm)
    let k := (x.1-u.1)/(v.1-u.1)
    have hScale : k*(v.1-u.1) = x.1-u.1 := div_mul_cancel₀ _ hDenom
    have hCoord : (v.1-u.1)*(x.2-u.2) = (v.2-u.2)*(x.1-u.1) := sub_eq_zero.mp hZero
    refine ⟨k,?_⟩
    rw [AffineMap.lineMap_apply_module']
    apply Prod.ext
    · change k*(v.1-u.1)+u.1 = x.1
      rw [hScale,sub_add_cancel]
    · change k*(v.2-u.2)+u.2 = x.2
      apply mul_left_cancel₀ hDenom
      calc
        (v.1-u.1)*(k*(v.2-u.2)+u.2) = (k*(v.1-u.1))*(v.2-u.2)+(v.1-u.1)*u.2 := by ring
        _ = (v.1-u.1)*x.2 := by
          rw [hScale,mul_comm (x.1-u.1),← hCoord]
          ring

/-- An interior contact between consecutive visible legs can be removed. The
whole straight replacement lies in the region. -/
theorem Travel.interior_contact_visible (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T)
    (hLeft : Sees R (f s) (f r)) (hRight : Sees R (f r) (f t)) (hInside : f r ∈ interior R) :
    Sees R (f s) (f t) := by
  by_cases hEqual : f s = f t
  · rw [hEqual,Sees,segment_same]
    exact Set.singleton_subset_iff.mpr (h.stays t)
  have hStraight := h.interior_contact_collinear optimal hs hsr hrt ht hLeft hRight hInside
  have hLine := point_mem_line_of_zero_orientation hEqual
    (show orient (f s) (f t) (f r) = 0 from by rwa [← orient_cycle (f r) (f s) (f t)])
  exact sees_through_line_point hLine hLeft hRight

/-- An open portal contact creates no bend at a minimum. Only the two portal
endpoints can change the direction between consecutive visible samples. -/
theorem Travel.portal_contact_eliminable (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T)
    {p q : Point} (hContact : f r ∈ segment ℝ p q)
    (hInside : openSegment ℝ p q ⊆ interior R)
    (hLeft : Sees R (f s) (f r)) (hRight : Sees R (f r) (f t)) :
    f r = p ∨ f r = q ∨ Sees R (f s) (f t) := by
  by_cases hp : f r = p
  · exact Or.inl hp
  by_cases hq : f r = q
  · exact Or.inr (Or.inl hq)
  have hOpen := mem_openSegment_of_ne_left_right (Ne.symm hp) (Ne.symm hq) hContact
  exact Or.inr (Or.inr (h.interior_contact_visible optimal hs hsr hrt ht hLeft hRight (hInside hOpen)))

/-- A route crossing a corridor edge either turns at an endpoint or proceeds
straight between its neighboring visible samples. -/
theorem Travel.portal_contact_taut (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T)
    {p q : Point} (hContact : f r ∈ segment ℝ p q)
    (hInside : openSegment ℝ p q ⊆ interior R)
    (hOpposite : orient p q (f s) * orient p q (f t) < 0)
    (hLeft : Sees R (f s) (f r)) (hRight : Sees R (f r) (f t)) :
    f r = p ∨ f r = q ∨ f r ∈ openSegment ℝ (f s) (f t) := by
  by_cases hp : f r = p
  · exact Or.inl hp
  by_cases hq : f r = q
  · exact Or.inr (Or.inl hq)
  have hOpen : f r ∈ openSegment ℝ p q :=
    mem_openSegment_of_ne_left_right (Ne.symm hp) (Ne.symm hq) hContact
  have hStraight := h.interior_contact_collinear optimal hs hsr hrt ht hLeft hRight (hInside hOpen)
  exact Or.inr (Or.inr (VisibilityTest.mem_openSegment_of_crossing_lines hOpposite
    (segment_collinear hContact) (by rwa [← orient_cycle (f r) (f s) (f t)])))

/-- The visibility relation on time samples of a route. -/
def VisibleSample (R : Set Point) (f : ℝ → Point) (T s t : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧ Sees R (f s) (f t)

/-- In a finite visible itinerary along an optimal route, interior samples can
be erased until only samples from the prescribed turn set remain. -/
theorem Travel.erase_interior_samples (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U) (turns : Set Point)
    {s t : ℝ} {samples : List ℝ} (hItinerary : PathRepresentation.Walk (VisibleSample R f T) s t samples)
    (hTurnOrInterior : ∀ r ∈ samples.dropLast, f r ∈ turns ∨ f r ∈ interior R) :
    ∃ kept, kept <+ samples ∧ PathRepresentation.Walk (VisibleSample R f T) s t kept ∧
      ∀ r ∈ kept.dropLast, f r ∈ turns := by
  induction hItinerary with
  | nil => exact ⟨[],.slnil,.nil _,by simp⟩
  | @cons u v w rest hFirst hRest ih =>
    by_cases hEmpty : rest = []
    · subst rest
      cases hRest
      exact ⟨[v],List.Sublist.refl _,.cons hFirst (.nil _),by simp⟩
    have hClass : ∀ r ∈ rest.dropLast, f r ∈ turns ∨ f r ∈ interior R := by
      intro r hr
      apply hTurnOrInterior r
      rw [List.dropLast_cons_of_ne_nil hEmpty]
      exact List.mem_cons_of_mem _ hr
    obtain ⟨kept,hSubset,hKept,hAllowed⟩ := ih hClass
    cases kept with
    | nil =>
      cases hKept
      exact ⟨[v],List.singleton_sublist.mpr List.mem_cons_self,.cons hFirst (.nil _),by simp⟩
    | cons z tail =>
      have hv := hTurnOrInterior v (by rw [List.dropLast_cons_of_ne_nil hEmpty]; exact List.mem_cons_self)
      rcases hv with hTurn | hInside
      · refine ⟨v :: z :: tail,.cons_cons _ hSubset,.cons hFirst hKept,?_⟩
        rw [List.dropLast_cons_cons]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hTurn
        · exact hAllowed r hr
      · cases hKept with
        | cons hSecond hAfter =>
          obtain ⟨hu,huv,_,hLeft⟩ := hFirst
          obtain ⟨_,hvz,hz,hRight⟩ := hSecond
          have hSee := h.interior_contact_visible optimal hu huv hvz hz hLeft hRight hInside
          exact ⟨z :: tail,.cons _ hSubset,.cons ⟨hu,huv.trans hvz,hz,hSee⟩ hAfter,hAllowed⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
