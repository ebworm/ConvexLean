import ConvexLean.PolygonFunnelPortal

/-! Shortest paths in a corridor of separating triangulation edges. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

namespace PortalSplit

variable {R : Set Point} {a b p q : Point} {T : ℝ} {f : ℝ → Point}

/-- View the same separating edge from its other side. -/
def flip (split : PortalSplit R p q) : PortalSplit R p q where
  near := split.far
  far := split.near
  near_closed := split.far_closed
  far_closed := split.near_closed
  cover := (Set.union_comm _ _).trans split.cover
  shared := (Set.inter_comm _ _).trans split.shared

/-- A shortest route whose subpath endpoints lie on one side of a visible edge
remains on that side throughout the subpath. -/
theorem optimal_subpath_stays_near (split : PortalSplit R p q) (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (hStart : f s ∈ split.near) (hEnd : f t ∈ split.near) :
    ∀ u ∈ Set.Icc s t, f u ∈ split.near := by
  intro u hu
  have hSide : f u ∈ split.near ∪ split.far := split.cover.symm ▸ h.stays u
  rcases hSide with hNear | hFar
  · exact hNear
  obtain ⟨i,hi,hI⟩ := split.meets_edge h hu.1 hStart hFar
  obtain ⟨j,hj,hJ⟩ := split.flip.meets_edge h hu.2 hFar hEnd
  have hIT : i ∈ Set.Icc 0 T := ⟨hs.trans hi.1,hi.2.trans (hu.2.trans ht)⟩
  have hJT : j ∈ Set.Icc 0 T := ⟨hs.trans (hu.1.trans hj.1),hj.2.trans ht⟩
  obtain ⟨entry,exit,_,_,_,hContact⟩ := h.visible_edge_contact optimal split.edge_visible ⟨i,hIT,hI⟩
  have hI' : i ∈ Set.Icc entry exit := hContact ▸
    (show i ∈ Set.Icc 0 T ∩ f ⁻¹' segment ℝ p q from ⟨hIT,hI⟩)
  have hJ' : j ∈ Set.Icc entry exit := hContact ▸
    (show j ∈ Set.Icc 0 T ∩ f ⁻¹' segment ℝ p q from ⟨hJT,hJ⟩)
  have hU : u ∈ Set.Icc entry exit := ⟨hI'.1.trans hi.2,hj.1.trans hJ'.2⟩
  have hEdge : f u ∈ segment ℝ p q :=
    (show u ∈ Set.Icc 0 T ∩ f ⁻¹' segment ℝ p q from hContact.symm ▸ hU).2
  exact (show f u ∈ split.near ∩ split.far from split.shared.symm ▸ hEdge).1

/-- The minimum travel time between points on one side can be attained entirely
in that side, with the same minimum over its restricted routes. -/
theorem minimum_in_near (split : PortalSplit R p q) (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    (ha : a ∈ split.near) (hb : b ∈ split.near) :
    ∃ g, Travel split.near a b T g ∧ ∀ U w, Travel split.near a b U w → T ≤ U := by
  have hStart : f 0 ∈ split.near := h.starts.symm ▸ ha
  have hEnd : f T ∈ split.near := h.arrivesAt.symm ▸ hb
  obtain ⟨g,hg⟩ := h.restrictWithin h.time_nonneg
    (split.optimal_subpath_stays_near h optimal le_rfl le_rfl hStart hEnd)
  rw [h.starts,h.arrivesAt,sub_zero] at hg
  refine ⟨g,hg,?_⟩
  intro U w hw
  exact optimal _ _ ⟨hw.time_nonneg,hw.starts,hw.arrives,fun i => split.near_subset (hw.stays i),hw.speed⟩

/-- When the second portal belongs to the far side of the first, a route from
before the first portal to beyond the second meets them in corridor order. -/
theorem meets_two_in_order {r u : Point} (first : PortalSplit R p q) (second : PortalSplit R r u)
    (hEdges : segment ℝ r u ⊆ first.far) (h : Travel R a b T f)
    (ha : a ∈ first.near) (ha' : a ∈ second.near) (hb : b ∈ second.far) :
    ∃ s t, s ∈ Set.Icc 0 T ∧ t ∈ Set.Icc 0 T ∧ s ≤ t ∧
      f s ∈ segment ℝ p q ∧ f t ∈ segment ℝ r u := by
  have hStart : f 0 ∈ second.near := h.starts.symm ▸ ha'
  have hEnd : f T ∈ second.far := h.arrivesAt.symm ▸ hb
  obtain ⟨t,ht,hT⟩ := second.meets_edge h h.time_nonneg hStart hEnd
  have hStart' : f 0 ∈ first.near := h.starts.symm ▸ ha
  obtain ⟨s,hs,hS⟩ := first.meets_edge h ht.1 hStart' (hEdges hT)
  exact ⟨s,t,⟨hs.1,hs.2.trans ht.2⟩,ht,hs.2,hS,hT⟩

end PortalSplit

/-- The dual path from source to target suffices for a geometric shortest path.
Each excluded face lies beyond a portal whose near side contains both endpoints
and whose near incident face belongs to the corridor. -/
theorem optimal_travel_stays_in_face_corridor {ι : Type*} {R : Set Point} {a b : Point}
    {T : ℝ} {f : ℝ → Point} (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    (faces : ι → Set Point) (corridor : Set ι) (hCover : (⋃ i, faces i) = R)
    (hBranches : ∀ i ∉ corridor, ∃ p q, ∃ (split : PortalSplit R p q), ∃ j ∈ corridor,
      a ∈ split.near ∧ b ∈ split.near ∧ faces i ⊆ split.far ∧ segment ℝ p q ⊆ faces j) :
    ∀ t ∈ Set.Icc 0 T, f t ∈ ⋃ i ∈ corridor, faces i := by
  intro t ht
  have hAll : f t ∈ ⋃ i, faces i := hCover.symm ▸ h.stays t
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hAll
  by_cases hCorridor : i ∈ corridor
  · exact Set.mem_iUnion₂.mpr ⟨i,hCorridor,hi⟩
  obtain ⟨p,q,split,j,hj,hSource,hTarget,hFar,hEdge⟩ := hBranches i hCorridor
  have hStart : f 0 ∈ split.near := h.starts.symm ▸ hSource
  have hEnd : f T ∈ split.near := h.arrivesAt.symm ▸ hTarget
  have hNear := split.optimal_subpath_stays_near h optimal le_rfl le_rfl hStart hEnd t ht
  have hPortal : f t ∈ segment ℝ p q := split.shared ▸
    (show f t ∈ split.near ∩ split.far from ⟨hNear,hFar hi⟩)
  exact Set.mem_iUnion₂.mpr ⟨j,hj,hEdge hPortal⟩

/-- Restricting to the face corridor attains the global minimum travel time. -/
theorem optimal_travel_of_face_corridor {ι : Type*} {R : Set Point} {a b : Point}
    {T : ℝ} {f : ℝ → Point} (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    (faces : ι → Set Point) (corridor : Set ι) (hCover : (⋃ i, faces i) = R)
    (hBranches : ∀ i ∉ corridor, ∃ p q, ∃ (split : PortalSplit R p q), ∃ j ∈ corridor,
      a ∈ split.near ∧ b ∈ split.near ∧ faces i ⊆ split.far ∧ segment ℝ p q ⊆ faces j) :
    let corridorRegion := ⋃ i ∈ corridor, faces i
    ∃ g, Travel corridorRegion a b T g ∧ ∀ U w, Travel corridorRegion a b U w → T ≤ U := by
  let corridorRegion := ⋃ i ∈ corridor, faces i
  have hSubset : corridorRegion ⊆ R := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hx
    exact hCover ▸ Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨g,hg⟩ := h.restrictWithin h.time_nonneg
    (optimal_travel_stays_in_face_corridor h optimal faces corridor hCover hBranches)
  rw [h.starts,h.arrivesAt,sub_zero] at hg
  refine ⟨g,hg,?_⟩
  intro U w hw
  exact optimal _ _ ⟨hw.time_nonneg,hw.starts,hw.arrives,fun i => hSubset (hw.stays i),hw.speed⟩

/-- A portal in a finite corridor records its edge and both sides. -/
structure CorridorPortal (R : Set Point) where
  left : Point
  right : Point
  split : PortalSplit R left right

def CorridorPortal.edge {R : Set Point} (portal : CorridorPortal R) : Set Point :=
  segment ℝ portal.left portal.right

/-- Contact times for portals stored in order from the target back to the source. -/
def CorridorPortal.ReverseHits {R : Set Point} (f : ℝ → Point) (time : ℝ) :
    List (CorridorPortal R) → List ℝ → Prop
  | [],[] => True
  | portal :: rest, hit :: previous =>
    0 ≤ hit ∧ hit ≤ time ∧ f hit ∈ portal.edge ∧ ReverseHits f hit rest previous
  | _,_ => False

/-- A finite corridor admits ordered contacts along every feasible route. -/
theorem CorridorPortal.reverse_hits_exist {R : Set Point} {a b : Point} {T : ℝ} {f : ℝ → Point}
    (h : Travel R a b T f) (portals : List (CorridorPortal R))
    (hOrder : portals.IsChain fun late early => late.edge ⊆ early.split.far)
    (hSource : ∀ portal ∈ portals, f 0 ∈ portal.split.near)
    {endTime : ℝ} (hTime : 0 ≤ endTime)
    (hTarget : ∀ portal, portals.head? = some portal → f endTime ∈ portal.split.far) :
    ∃ contacts, ReverseHits f endTime portals contacts := by
  induction portals generalizing endTime with
  | nil => exact ⟨[],trivial⟩
  | cons portal rest ih =>
    have hStart := hSource portal List.mem_cons_self
    have hEnd := hTarget portal rfl
    obtain ⟨hit,hHit,hEdge⟩ := portal.split.meets_edge h hTime hStart hEnd
    have hLater : ∀ early, rest.head? = some early → f hit ∈ early.split.far := by
      intro early hEarly
      obtain ⟨tail,hTail⟩ := List.head?_eq_some_iff.mp hEarly
      rw [hTail] at hOrder
      exact (List.isChain_cons_cons.mp hOrder).1 hEdge
    obtain ⟨contacts,hContacts⟩ := ih hOrder.tail
      (fun early he => hSource early (List.mem_cons_of_mem _ he)) hHit.1 hLater
    exact ⟨hit :: contacts,hHit.1,hHit.2,hEdge,hContacts⟩

/-- When consecutive contacts share a convex cell, their Euclidean lengths add
to the minimum travel time over the corresponding part of an optimal route. -/
theorem optimal_visible_contacts_length {R : Set Point} {a b : Point} {T : ℝ} {f : ℝ → Point}
    (h : Travel R a b T f) (optimal : ∀ U w, Travel R a b U w → T ≤ U)
    {s t : ℝ} {contacts : List ℝ}
    (hSteps : PathRepresentation.Walk
      (fun u v => 0 ≤ u ∧ u ≤ v ∧ v ≤ T ∧ Sees R (f u) (f v)) s t contacts) :
    PointWalk R (f s) (f t) (contacts.map f) ∧ pointWalkDistance (f s) (contacts.map f) = t-s := by
  induction hSteps with
  | nil => exact ⟨.nil _,by simp [pointWalkDistance]⟩
  | @cons u v w rest hEdge _ ih =>
    obtain ⟨hStart,hOrdered,hEnd,hVisible⟩ := hEdge
    obtain ⟨hTail,hDuration⟩ := ih
    have hFirst := h.distance_eq_duration_of_visible optimal hStart hOrdered hEnd hVisible
    exact ⟨.cons hVisible hTail,by simp only [List.map_cons,pointWalkDistance]; linarith⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
