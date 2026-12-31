import ConvexLean.PolygonFunnelPortal

/-! Initialization across the first edge of the dual traversal. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Classical

noncomputable section

variable {R : Set Point} {a b p q : Point}

/-- Two visible collinear legs meeting at a point contain the segment between their endpoints. -/
theorem sees_through_line_point {x : Point} (hLine : x ∈ Set.range (AffineMap.lineMap a b : ℝ → Point))
    (hAX : Sees R a x) (hXB : Sees R x b) : Sees R a b := by
  intro y hy
  by_cases hA : a = y
  · exact hA ▸ hAX (left_mem_segment ℝ a x)
  by_cases hB : b = y
  · exact hB ▸ hXB (right_mem_segment ℝ x b)
  have hPart := openSegment_subset_union a b hLine (mem_openSegment_of_ne_left_right hA hB hy)
  rcases Set.mem_insert_iff.mp hPart with hEq | hSeg
  · rw [hEq]
    exact hAX (right_mem_segment ℝ a x)
  · rcases hSeg with hSeg | hSeg
    · exact hAX (openSegment_subset_segment ℝ _ _ hSeg)
    · exact hXB (openSegment_subset_segment ℝ _ _ hSeg)

private theorem sees_through_segment_point {x : Point} (hx : x ∈ segment ℝ a b)
    (hAX : Sees R a x) (hXB : Sees R x b) : Sees R a b := by
  apply sees_through_line_point _ hAX hXB
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨u,_,rfl⟩ := hx
  exact ⟨u,rfl⟩

private theorem bridge_visible_crosses (split : PortalSplit R p q)
    (hA : a ∈ split.near) (hB : b ∈ split.far) (hOpposite : orient p q a * orient p q b < 0)
    (hP : orient a b p ≠ 0) (hQ : orient a b q ≠ 0) (hVisible : Sees R a b) :
    VisibilityTest.Crosses a b p q := by
  obtain ⟨f,h⟩ := travel_of_segment hVisible
  have hOptimal : ∀ U w, Travel R a b U w → euclideanDistance a b ≤ U := by
    intro U w hw
    simpa [hw.starts,hw.arrivesAt] using hw.speed 0 U hw.time_nonneg
  have ha : f 0 ∈ split.near := h.starts.symm ▸ hA
  have hb : f (euclideanDistance a b) ∈ split.far := h.arrivesAt.symm ▸ hB
  obtain ⟨u,hu,hPortal⟩ := split.meets_edge h h.time_nonneg ha hb
  have hStart : f 0 ∈ segment ℝ a b := h.starts.symm ▸ left_mem_segment ℝ a b
  have hEnd : f (euclideanDistance a b) ∈ segment ℝ a b :=
    h.arrivesAt.symm ▸ right_mem_segment ℝ a b
  have hLine := h.stays_in_convex_interval hOptimal (convex_segment a b) hVisible
    le_rfl h.time_nonneg le_rfl hStart hEnd u hu
  have hPortalLine := segment_collinear hPortal
  have hAOff : orient p q a ≠ 0 := fun he => by simp [he] at hOpposite
  have hBOff : orient p q b ≠ 0 := fun he => by simp [he] at hOpposite
  have hLineCol := segment_collinear hLine
  have hNP : p ≠ f u := fun he => hP (by rw [he]; exact hLineCol)
  have hNQ : q ≠ f u := fun he => hQ (by rw [he]; exact hLineCol)
  have hNA : a ≠ f u := fun he => hAOff (by rw [he]; exact hPortalLine)
  have hNB : b ≠ f u := fun he => hBOff (by rw [he]; exact hPortalLine)
  have hInner := mem_openSegment_of_ne_left_right hNP hNQ hPortal
  have hOnLine := mem_openSegment_of_ne_left_right hNA hNB hLine
  exact VisibilityTest.crosses_of_intersection hOnLine hInner (fun h => hP h.1) (fun h => hAOff h.1)

private theorem through_portal_possible (split : PortalSplit R p q)
    {nearCell farCell : Set Point} (hNearCell : nearCell ⊆ split.near) (hFarCell : farCell ⊆ split.far)
    (hNearConv : Convex ℝ nearCell) (hFarConv : Convex ℝ farCell)
    (hA : a ∈ nearCell) (hB : b ∈ farCell) (hNearEdge : segment ℝ p q ⊆ nearCell)
    (hFarEdge : segment ℝ p q ⊆ farCell) {y : Point} (hy : y ∈ segment ℝ p q) :
    Sees R a y ∧ Sees R y b :=
  ⟨(hNearConv.segment_subset hA (hNearEdge hy)).trans (hNearCell.trans split.near_subset),
    (hFarConv.segment_subset (hFarEdge hy) hB).trans (hFarCell.trans split.far_subset)⟩

/-- The first triangle step needs a direct segment or one of the two edge endpoints. -/
theorem PortalSplit.first_face_minimum (split : PortalSplit R p q)
    {nearCell farCell : Set Point} (hNearCell : nearCell ⊆ split.near) (hFarCell : farCell ⊆ split.far)
    (hNearConv : Convex ℝ nearCell) (hFarConv : Convex ℝ farCell)
    (hA : a ∈ nearCell) (hB : b ∈ farCell) (hNearEdge : segment ℝ p q ⊆ nearCell)
    (hFarEdge : segment ℝ p q ⊆ farCell) (hOpposite : orient p q a * orient p q b < 0)
    (hP : orient a b p ≠ 0) (hQ : orient a b q ≠ 0)
    (hInside : openSegment ℝ p q ⊆ interior R)
    {T : ℝ} {f : ℝ → Point} (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U) :
    (VisibilityTest.Crosses a b p q ↔ Sees R a b) ∧
      T = if VisibilityTest.Crosses a b p q then euclideanDistance a b
        else min (euclideanDistance a p + euclideanDistance p b) (euclideanDistance a q + euclideanDistance q b) := by
  classical
  have hLegs (y : Point) (hy : y ∈ segment ℝ p q) : Sees R a y ∧ Sees R y b :=
    through_portal_possible split hNearCell hFarCell hNearConv hFarConv hA hB hNearEdge hFarEdge hy
  have hDirect : VisibilityTest.Crosses a b p q ↔ Sees R a b := by
    constructor
    · intro hCross
      obtain ⟨w,hwAB,hwPQ⟩ := hCross.intersection
      have hRoute := hLegs w (openSegment_subset_segment _ _ _ hwPQ)
      exact sees_through_segment_point (openSegment_subset_segment _ _ _ hwAB) hRoute.1 hRoute.2
    · exact bridge_visible_crosses split (hNearCell hA) (hFarCell hB) hOpposite hP hQ
  refine ⟨hDirect,?_⟩
  by_cases hCross : VisibilityTest.Crosses a b p q
  · rw [ite_eq_left hCross]
    have hSee : Sees R (f 0) (f T) := by simpa [h.starts,h.arrivesAt] using hDirect.mp hCross
    have hLength := h.distance_eq_duration_of_visible optimal le_rfl h.time_nonneg le_rfl hSee
    simpa [h.starts,h.arrivesAt] using hLength.symm
  rw [ite_eq_right hCross]
  obtain ⟨entry,hEntry,hEntryEdge,_,_,hSuffix,_⟩ := split.optimal_into_convex_cell h optimal
    (hNearCell hA) hFarConv hFarCell hFarEdge hB
  have hRoute := hLegs (f entry) hEntryEdge
  have hPrefix := h.distance_eq_duration_of_visible optimal le_rfl hEntry.1 hEntry.2
    (show Sees R (f 0) (f entry) by simpa [h.starts] using hRoute.1)
  rw [h.starts,sub_zero] at hPrefix
  have hTime : T = euclideanDistance a (f entry) + euclideanDistance (f entry) b :=
    hSuffix.trans (congrArg (· + euclideanDistance (f entry) b) hPrefix.symm)
  have hEndpoint : f entry = p ∨ f entry = q := by
    by_contra! hNeither
    have hOpen := mem_openSegment_of_ne_left_right hNeither.1.symm hNeither.2.symm hEntryEdge
    have hTurn : orient (f entry) a b ≠ 0 := by
      intro hZero
      have hAB := VisibilityTest.mem_openSegment_of_crossing_lines hOpposite
        (segment_collinear hEntryEdge) (by rw [← orient_cycle (f entry) a b]; exact hZero)
      exact hCross (hDirect.mpr
        (sees_through_segment_point (openSegment_subset_segment _ _ _ hAB) hRoute.1 hRoute.2))
    obtain ⟨ys,hWalk,hShort⟩ := interior_corner_shorter hRoute.1 hRoute.2 (hInside hOpen) hTurn
    obtain ⟨g,hTravel⟩ := travel_of_pointWalk hWalk ((hNearCell.trans split.near_subset) hA)
    exact (not_lt_of_ge (optimal _ _ hTravel)) (hShort.trans_eq hTime.symm)
  have hUpper (y : Point) (hy : y ∈ segment ℝ p q) : T ≤ euclideanDistance a y + euclideanDistance y b := by
    obtain ⟨hAY,hYB⟩ := hLegs y hy
    obtain ⟨g,hg⟩ := travel_of_segment hAY
    obtain ⟨k,hk⟩ := travel_of_segment hYB
    obtain ⟨w,hw⟩ := hg.append hk
    exact optimal _ _ hw
  apply le_antisymm (le_min (hUpper p (left_mem_segment ℝ p q)) (hUpper q (right_mem_segment ℝ p q)))
  rcases hEndpoint with he | he
  · rw [hTime,he]
    exact min_le_left _ _
  · rw [hTime,he]
    exact min_le_right _ _

inductive FirstFacePredecessor where
  | source
  | firstEndpoint
  | secondEndpoint
  deriving DecidableEq

def FirstFacePredecessor.path (choice : FirstFacePredecessor) (target p q : Point) : List Point :=
  match choice with
  | .source => [target]
  | .firstEndpoint => [p,target]
  | .secondEndpoint => [q,target]

/-- Count orientation and distance evaluations, arithmetic, comparisons and a result write
as real-RAM primitives. This is the first adjacent-face step of the initialized funnel. -/
def chooseFirstFacePredecessor (a b p q : Point) : Cost.Counted FirstFacePredecessor :=
  if VisibilityTest.Crosses a b p q then ⟨.source,9⟩
  else if euclideanDistance a p + euclideanDistance p b ≤ euclideanDistance a q + euclideanDistance q b then
    ⟨.firstEndpoint,17⟩
  else ⟨.secondEndpoint,17⟩

theorem PortalSplit.chooseFirstFacePredecessor_verified (split : PortalSplit R p q)
    {nearCell farCell : Set Point} (hNearCell : nearCell ⊆ split.near) (hFarCell : farCell ⊆ split.far)
    (hNearConv : Convex ℝ nearCell) (hFarConv : Convex ℝ farCell)
    (hA : a ∈ nearCell) (hB : b ∈ farCell) (hNearEdge : segment ℝ p q ⊆ nearCell)
    (hFarEdge : segment ℝ p q ⊆ farCell) (hOpposite : orient p q a * orient p q b < 0)
    (hP : orient a b p ≠ 0) (hQ : orient a b q ≠ 0)
    (hInside : openSegment ℝ p q ⊆ interior R)
    {T : ℝ} {f : ℝ → Point} (h : Travel R a b T f)
    (optimal : ∀ U w, Travel R a b U w → T ≤ U) :
    let result := chooseFirstFacePredecessor a b p q
    PointWalk R a b (result.out.path b p q) ∧
      pointWalkDistance a (result.out.path b p q) = T ∧ result.steps ≤ 17 := by
  obtain ⟨hVisible,hLength⟩ := split.first_face_minimum hNearCell hFarCell hNearConv hFarConv
    hA hB hNearEdge hFarEdge hOpposite hP hQ hInside h optimal
  have hLegs (y : Point) (hy : y ∈ segment ℝ p q) : Sees R a y ∧ Sees R y b :=
    through_portal_possible split hNearCell hFarCell hNearConv hFarConv hA hB hNearEdge hFarEdge hy
  by_cases hCross : VisibilityTest.Crosses a b p q
  · rw [ite_eq_left hCross] at hLength
    simpa [chooseFirstFacePredecessor,hCross,FirstFacePredecessor.path,pointWalkDistance,hLength] using
      (show PointWalk R a b [b] from .cons (hVisible.mp hCross) (.nil b))
  rw [ite_eq_right hCross] at hLength
  by_cases hLeft : euclideanDistance a p + euclideanDistance p b ≤ euclideanDistance a q + euclideanDistance q b
  · obtain ⟨hAP,hPB⟩ := hLegs p (left_mem_segment ℝ p q)
    rw [min_eq_left hLeft] at hLength
    simpa [chooseFirstFacePredecessor,hCross,hLeft,FirstFacePredecessor.path,pointWalkDistance,hLength] using
      (show PointWalk R a b [p,b] from .cons hAP (.cons hPB (.nil b)))
  · obtain ⟨hAQ,hQB⟩ := hLegs q (right_mem_segment ℝ p q)
    rw [min_eq_right (le_of_not_ge hLeft)] at hLength
    simpa [chooseFirstFacePredecessor,hCross,hLeft,FirstFacePredecessor.path,pointWalkDistance,hLength] using
      (show PointWalk R a b [q,b] from .cons hAQ (.cons hQB (.nil b)))

end

end ConvexLean.PolygonVisibility.ParentJournal
