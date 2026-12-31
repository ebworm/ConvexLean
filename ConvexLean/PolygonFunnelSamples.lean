import ConvexLean.PolygonFunnelTautPath

/-! A taut path through a finite corridor bends only at its portal endpoints. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {R : Set Point} {a b : Point} {T : ℝ} {f : ℝ → Point}

/-- Ordered contacts in successive convex cells give a visible itinerary.
The source and target legs lie in the first and last cells respectively. -/
theorem CorridorPortal.visible_itinerary (portals : List (CorridorPortal R))
    (hAdjacent : portals.IsChain fun late early => ∀ x ∈ early.edge, ∀ y ∈ late.edge, Sees R x y)
    (hSource : ∀ portal, portals.getLast? = some portal → ∀ x ∈ portal.edge, Sees R (f 0) x)
    {endTime : ℝ} (hEndNonneg : 0 ≤ endTime) (hEnd : endTime ≤ T)
    (hTarget : ∀ portal, portals.head? = some portal → ∀ x ∈ portal.edge, Sees R x (f endTime))
    (hEmpty : portals = [] → Sees R (f 0) (f endTime))
    {contacts : List ℝ} (hHits : ReverseHits f endTime portals contacts) :
    PathRepresentation.Walk (VisibleSample R f T) 0 endTime (contacts.reverse ++ [endTime]) := by
  induction portals generalizing endTime contacts with
  | nil =>
    cases contacts with
    | nil => exact .cons ⟨le_rfl,hEndNonneg,hEnd,hEmpty rfl⟩ (.nil _)
    | cons hit rest => exact False.elim hHits
  | cons portal portals ih =>
    cases contacts with
    | nil => exact False.elim hHits
    | cons hit previous =>
      obtain ⟨hHitNonneg,hHit,hOnEdge,hPrevious⟩ := hHits
      have hToEnd : VisibleSample R f T hit endTime :=
        ⟨hHitNonneg,hHit,hEnd,hTarget portal rfl (f hit) hOnEdge⟩
      have hFromStart : ∀ previousPortal, portals.getLast? = some previousPortal →
          ∀ x ∈ previousPortal.edge, Sees R (f 0) x := by
        intro previousPortal hLast x hx
        apply hSource previousPortal _ x hx
        cases portals with
        | nil => simp at hLast
        | cons first tail => simpa only [List.getLast?_cons_cons] using hLast
      have hToHit : ∀ previousPortal, portals.head? = some previousPortal →
          ∀ x ∈ previousPortal.edge, Sees R x (f hit) := by
        intro previousPortal hFirst x hx
        obtain ⟨tail,hTail⟩ := List.head?_eq_some_iff.mp hFirst
        rw [hTail] at hAdjacent
        exact (List.isChain_cons_cons.mp hAdjacent).1 x hx (f hit) hOnEdge
      have hEmptyTail : portals = [] → Sees R (f 0) (f hit) := by
        intro he
        exact hSource portal (by simp [he]) (f hit) hOnEdge
      have hTravel := ih hAdjacent.tail hFromStart hHitNonneg (hHit.trans hEnd)
        hToHit hEmptyTail hPrevious
      simpa only [List.reverse_cons,List.append_assoc] using
        hTravel.append (PathRepresentation.Walk.cons hToEnd (.nil endTime))

/-- Each contact is either a portal endpoint or an interior point of the polygon. -/
theorem CorridorPortal.classify_hits (portals : List (CorridorPortal R)) (turns : Set Point)
    (hEndpoints : ∀ portal ∈ portals, portal.left ∈ turns ∧ portal.right ∈ turns ∧
      openSegment ℝ portal.left portal.right ⊆ interior R)
    {endTime : ℝ} {contacts : List ℝ} (hHits : ReverseHits f endTime portals contacts) :
    ∀ t ∈ contacts, f t ∈ turns ∨ f t ∈ interior R := by
  induction portals generalizing endTime contacts with
  | nil => cases contacts <;> simp [ReverseHits] at hHits ⊢
  | cons portal portals ih =>
    cases contacts with
    | nil => exact False.elim hHits
    | cons hit previous =>
      obtain ⟨_,_,hOnEdge,hPrevious⟩ := hHits
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · obtain ⟨hLeft,hRight,hInterior⟩ := hEndpoints portal List.mem_cons_self
        by_cases hl : f t = portal.left
        · exact Or.inl (hl.symm ▸ hLeft)
        by_cases hr : f t = portal.right
        · exact Or.inl (hr.symm ▸ hRight)
        exact Or.inr (hInterior (mem_openSegment_of_ne_left_right (Ne.symm hl) (Ne.symm hr) hOnEdge))
      · exact ih (fun next hNext => hEndpoints next (List.mem_cons_of_mem _ hNext)) hPrevious t ht

/-- A shortest corridor itinerary can be reduced to portal endpoint turns while
preserving its full Euclidean length. -/
theorem CorridorPortal.optimal_endpoint_turns
    (h : Travel R a b T f) (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    (portals : List (CorridorPortal R)) (turns : Set Point)
    (hOrder : portals.IsChain fun late early => late.edge ⊆ early.split.far)
    (hSourceSide : ∀ portal ∈ portals, f 0 ∈ portal.split.near)
    (hTargetSide : ∀ portal, portals.head? = some portal → f T ∈ portal.split.far)
    (hAdjacent : portals.IsChain fun late early => ∀ x ∈ early.edge, ∀ y ∈ late.edge, Sees R x y)
    (hSource : ∀ portal, portals.getLast? = some portal → ∀ x ∈ portal.edge, Sees R (f 0) x)
    (hTarget : ∀ portal, portals.head? = some portal → ∀ x ∈ portal.edge, Sees R x (f T))
    (hEmpty : portals = [] → Sees R (f 0) (f T))
    (hEndpoints : ∀ portal ∈ portals, portal.left ∈ turns ∧ portal.right ∈ turns ∧
      openSegment ℝ portal.left portal.right ⊆ interior R) :
    ∃ samples : List ℝ, PointWalk R a b (samples.map f) ∧ pointWalkDistance a (samples.map f) = T ∧
      ∀ t ∈ samples.dropLast, f t ∈ turns := by
  obtain ⟨contacts,hHits⟩ := reverse_hits_exist h portals hOrder hSourceSide h.time_nonneg hTargetSide
  have hTravel := visible_itinerary portals hAdjacent hSource h.time_nonneg le_rfl hTarget hEmpty hHits
  have hClass := classify_hits portals turns hEndpoints hHits
  have hBeforeEnd : ∀ r ∈ (contacts.reverse ++ [T]).dropLast, f r ∈ turns ∨ f r ∈ interior R := by
    intro r hr
    rw [List.dropLast_concat] at hr
    exact hClass r (List.mem_reverse.mp hr)
  obtain ⟨samples,_,hSamples,hTurn⟩ := h.erase_interior_samples optimal turns hTravel hBeforeEnd
  obtain ⟨hWalk,hLength⟩ := optimal_visible_contacts_length h optimal hSamples
  rw [h.starts,h.arrivesAt] at hWalk
  rw [h.starts,sub_zero] at hLength
  exact ⟨samples,hWalk,hLength,hTurn⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
