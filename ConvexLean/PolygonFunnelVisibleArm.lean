import ConvexLean.PolygonFunnelSightCap

/-! The executable local tangent tests and proper portal crossing are
sufficient for sight from an internal vertex of an actual funnel arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

theorem middle_vertex_mem_tail {V : Type*} {c a v b : V} {tail : List V}
    (h : [a,v,b] <:+: c :: tail) : v ∈ tail := by
  obtain ⟨pre,post,hEq⟩ := h
  cases pre with
  | nil =>
    have hTail : v :: b :: post = tail := by
      exact (List.cons.inj (show a :: v :: b :: post = c :: tail by simpa using hEq)).2
    rw [← hTail]
    simp
  | cons first front =>
    have hTail : front ++ [a,v,b] ++ post = tail := by
      exact (List.cons.inj
        (show first :: (front ++ [a,v,b] ++ post) = c :: tail by simpa using hEq)).2
    rw [← hTail]
    simp

/-- A valid internal candidate on the left arm sees the new vertex. The
opposite cap is supplied with its derived convexity and exterior test. -/
theorem FunnelBoundary.left_tangent_candidate_visible {F : RootPaths P R root} {p q a v b t : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hFarSide : orient (P.pt p) (P.pt q) (P.pt t) < 0)
    {value : ℤ} (hWinding : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value)
    (hNonzero : value ≠ 0) (hTriangle : 0 < orient (P.pt B.cusp) (P.pt p) (P.pt q))
    (hRightConvex : Convex ℝ B.rightSightCap) (hOutside : P.pt v ∉ B.rightSightCap)
    (hTrip : [a,v,b] <:+: B.leftArm) (hIncoming : orient (P.pt a) (P.pt v) (P.pt t) < 0)
    (hOutgoing : 0 < orient (P.pt v) (P.pt b) (P.pt t))
    (hCross : VisibilityTest.Crosses (P.pt v) (P.pt t) (P.pt p) (P.pt q)) :
    Sees R (P.pt v) (P.pt t) := by
  let cell := Projection.triangle (P.pt p) (P.pt q) (P.pt t)
  have hConvex : Convex ℝ cell := convex_convexHull ℝ _
  have hPT : P.pt p ∈ cell := subset_convexHull ℝ _ (by simp)
  have hQT : P.pt q ∈ cell := subset_convexHull ℝ _ (by simp)
  have hTT : P.pt t ∈ cell := subset_convexHull ℝ _ (by simp)
  have hTrace := B.trace_stays_near S hLeft hCompact split hRoot
  have hOff : P.pt t ∉ B.trace.support P := by
    intro hOn
    have hPortal : P.pt t ∈ segment ℝ (P.pt p) (P.pt q) :=
      split.shared ▸ (show P.pt t ∈ split.near ∩ split.far from ⟨hTrace hOn,hCell hTT⟩)
    exact hFarSide.ne (segment_collinear hPortal)
  have hLocal := (List.nodup_append.mp B.cycleVertices_nodup).1.sublist hTrip.sublist
  have hav : a ≠ v := fun h => (List.nodup_cons.mp hLocal).1 (by simp [h])
  have hab : a ≠ b := fun h => (List.nodup_cons.mp hLocal).1 (by simp [h])
  have hvb : v ≠ b := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hLocal).2).1 (by simp [h])
  have hReflex := lt_of_le_of_ne
    (B.left_arm_turn_nonpositive S hGP hX hLeft hCompact hExterior hFar hWinding hNonzero hTrip)
    (hGP _ _ _ hav hab hvb)
  have hLen : 3 ≤ B.leftArm.length := by simpa using hTrip.length_le
  have hA : [a,v] <:+: B.leftArm := List.infix_append_left.trans hTrip
  have hTail : [v,b] <:+: [a] ++ [v,b] := List.infix_append_right
  have hB : [v,b] <:+: B.leftArm := hTail.trans hTrip
  obtain ⟨_,hSupport⟩ := B.leftCap_filled_geometry S hGP hX hLeft hCompact hExterior hFar
    hWinding hNonzero hTriangle hLen
  have hLine : ∀ w ∈ B.leftSightCap, orient (P.pt v) (P.pt t) w ≤ 0 := by
    intro w hw
    have hFilled := B.leftSightCap_subset_filled hw
    have hFirst := hSupport _ (B.leftCap_has_reverse_arm_edge hA) _ hFilled
    have hSecond := hSupport _ (B.leftCap_has_reverse_arm_edge hB) _ hFilled
    rw [orient_swap (P.pt v) (P.pt a)] at hFirst
    rw [orient_swap (P.pt b) (P.pt v)] at hSecond
    exact reflex_tangent_support hReflex hIncoming hOutgoing (neg_nonneg.mp hFirst) (neg_nonneg.mp hSecond)
  have hVArm : v ∈ B.leftArm := hTrip.subset (by simp)
  have hVOn := B.trace_support_of_mem_cycle (List.mem_append_left _ hVArm)
  have hCOn := B.trace_support_of_mem_cycle (a := B.cusp)
    (List.mem_append_left _ (by simp))
  have hVT : v ≠ t := fun h => hOff (h ▸ hVOn)
  have hTC : t ≠ B.cusp := fun h => hOff (h.symm ▸ hCOn)
  have hVC : v ≠ B.cusp := fun h =>
    (List.nodup_cons.mp (List.nodup_append.mp B.cycleVertices_nodup).1).1
      (h ▸ middle_vertex_mem_tail hTrip)
  have hCusp := lt_of_le_of_ne (hLine _ (B.leftSightCap_has_terminal (left_mem_segment ℝ _ _)))
    (hGP _ _ _ hVT hVC hTC)
  have hPLine := hLine _ (B.leftSightCap_has_terminal (right_mem_segment ℝ _ _))
  have hQLine : 0 < orient (P.pt v) (P.pt t) (P.pt q) := by
    rcases mul_neg_iff.mp hCross.1 with ⟨hp,_⟩ | ⟨_,hq⟩
    · exact False.elim ((not_lt_of_ge hPLine) hp)
    · exact hq
  have hNear : 0 < orient (P.pt p) (P.pt q) (P.pt v) := by
    rcases mul_neg_iff.mp hCross.2 with ⟨hv,_⟩ | ⟨_,ht⟩
    · exact hv
    · exact False.elim ((not_lt_of_ge hFarSide.le) ht)
  obtain ⟨z,hz,hPortal⟩ := hCross.intersection
  have hHull := B.trace_subset_terminal_triangle S hGP hX hLeft hCompact hExterior hFar
    hWinding hNonzero hTriangle.ne'
  exact B.trace.tangent_candidate_visible hGP hX B.trace_subset_region S.closed hExterior hFar
    hVT hOff hTriangle (hHull hVOn) hRightConvex B.rightSightCap_has_terminal hOutside hLine
    (fun _ he hn => B.sightCaps_cover_trace_arms he hn) hCusp hQLine hNear hz hPortal
    (hWinding _ B.portal_mem_trace z hPortal) hNonzero hConvex (hCell.trans split.far_subset)
    (hConvex.segment_subset hPT hQT (openSegment_subset_segment ℝ _ _ hPortal)) hTT

end

end ConvexLean.PolygonVisibility.ParentJournal
