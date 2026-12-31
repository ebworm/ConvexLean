import ConvexLean.PolygonFunnelTangentApproach
import ConvexLean.PolygonFunnelActualTurns

/-! On an internal vertex of the actual forward arm, the true shortest-path
predecessor is a transition of the two orientation tests. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem walk_end {a b : Fin n} {path : List (Fin n)}
    (h : VertexWalk P R a b path) : (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

/-- Consecutive vertices of a chosen walk have the same parent relation in
the chosen path ending at the second vertex. -/
theorem RootPaths.predecessor_of_infix (F : RootPaths P R root) {endVertex a v : Fin n}
    (hPair : [a,v] <:+: root :: F.paths endVertex) : F.paths v = F.paths a ++ [v] := by
  obtain ⟨pre,post,hList⟩ := hPair
  cases pre with
  | nil =>
    have hFull : a :: v :: post = root :: F.paths endVertex := by simpa using hList
    obtain ⟨hRoot,hTail⟩ := List.cons.inj hFull
    subst a
    rw [F.root_path_nil]
    exact F.prefix_at_vertex (pre := []) hTail.symm
  | cons w front =>
    have hFull : w :: (front ++ [a,v] ++ post) = root :: F.paths endVertex := by simpa using hList
    have hTail := (List.cons.inj hFull).2.symm
    have hA : F.paths a = front ++ [a] :=
      F.prefix_at_vertex (post := v :: post) (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hTail)
    have hV : F.paths v = (front ++ [a]) ++ [v] :=
      F.prefix_at_vertex (post := post) (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hTail)
    rw [hA]
    exact hV

private theorem corner_edges_of_left_arm {F : RootPaths P R root} {p q a v b : Fin n}
    (B : FunnelBoundary F p q) (hTrip : [a,v,b] <:+: B.cusp :: B.u :: B.left) :
    (a,v) ∈ B.trace.edges ∧ (v,b) ∈ B.trace.edges := by
  have hCycle : [a,v,b] <:+: B.cycleVertices := hTrip.trans List.infix_append_left
  have hTail : [v,b] <:+: [a] ++ [v,b] := List.infix_append_right
  exact ⟨Trace.ofCycle_edge_of_infix B.cycleVertices_nodup _ (List.infix_append_left.trans hCycle),
    Trace.ofCycle_edge_of_infix B.cycleVertices_nodup _ (hTail.trans hCycle)⟩

/-- An internal left-arm predecessor of the chosen shortest path is the
negative-to-positive transition seen from the new triangle. -/
theorem FunnelBoundary.left_arm_actual_tangent_signs {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt p) (P.pt q), z ∈ frontier R)
    {t a v b : Fin n} (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hSign : orient (P.pt p) (P.pt q) (P.pt t) < 0)
    (hCorner : [a,v,b] <:+: B.cusp :: B.u :: B.left)
    (hParent : F.paths t = F.paths v ++ [t])
    {z : Point} (hPortal : z ∈ openSegment ℝ (P.pt p) (P.pt q))
    (hCross : z ∈ openSegment ℝ (P.pt v) (P.pt t)) :
    orient (P.pt a) (P.pt v) (P.pt t) < 0 ∧ 0 < orient (P.pt v) (P.pt b) (P.pt t) := by
  have hIncluded := B.trace_stays_near S hLeft hCompact split hRoot
  have hTarget : P.pt t ∈ split.far := hCell (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
  have hTargetOff : P.pt t ∉ B.trace.support P := by
    intro hOn
    have hOnPortal : P.pt t ∈ segment ℝ (P.pt p) (P.pt q) :=
      split.shared ▸ (show P.pt t ∈ split.near ∩ split.far from ⟨hIncluded hOn,hTarget⟩)
    exact hSign.ne (segment_collinear hOnPortal)
  obtain ⟨hA,hB⟩ := corner_edges_of_left_arm B hCorner
  have hAB : a ≠ b := by
    intro hEq
    subst b
    exact Trace.ofCycle_no_reverse B.cycleVertices_nodup B.cycleVertices_length hA hB
  obtain ⟨value,hNonzero,hValue⟩ := B.left_winding_of_right_triangle S hGP hX hLeft hCompact
    hExterior hFar split hRoot hConnected hAnchor hCell hSign
  have hRight := B.right_winding_zero_of_right_triangle S hGP hX hLeft hCompact
    hExterior hFar split hRoot hConnected hAnchor hCell hSign
  have hCorn := B.left_arm_turn_nonpositive S hGP hX hLeft hCompact hExterior hFar hValue hNonzero hCorner
  have hReflex := lt_of_le_of_ne hCorn (hGP a v b (B.trace.distinct _ hA) hAB (B.trace.distinct _ hB))
  obtain ⟨pre,hPre⟩ := List.getLast?_eq_some_iff.mp (walk_end (F.feasible B.cusp))
  have hOnArm : B.cusp :: B.u :: B.left <:+: root :: F.paths p := by
    rw [B.left_path,← List.cons_append,hPre,List.append_assoc]
    exact List.infix_append_right
  have hAlong : [a,v] <:+: B.cusp :: B.u :: B.left := List.infix_append_left.trans hCorner
  have hBefore := F.predecessor_of_infix (hAlong.trans hOnArm)
  obtain ⟨earlier,hEarlier⟩ := List.getLast?_eq_some_iff.mp (walk_end (F.feasible a))
  have hRoute : root :: F.paths t = earlier ++ [a,v,t] := by
    rw [hParent,hBefore,← List.cons_append,← List.cons_append,hEarlier,List.append_assoc,List.append_assoc]
    rfl
  have hTripTarget : [a,v,t] <:+: root :: F.paths t := by rw [hRoute]; exact List.infix_append_right
  have hTree : F.TreeEdge v t := by
    have hPair : [v,t] <:+: [a] ++ [v,t] := List.infix_append_right
    exact ⟨t,Or.inl (hPair.trans hTripTarget)⟩
  have hDistinct : v ≠ t := fun h => hTargetOff ⟨(a,v),hA,by rw [← h]; exact right_mem_segment ℝ _ _⟩
  have hOnEdge := openSegment_subset_segment ℝ _ _ hPortal
  have hNearSign : 0 < orient (P.pt p) (P.pt q) (P.pt v) := by
    have hZero := segment_collinear hOnEdge
    obtain ⟨s,u,hs,hu,hSum,hZ⟩ := hCross
    rw [← hZ,orientation_combination _ _ _ _ hSum] at hZero
    by_contra! hBad
    linarith only [hZero,mul_nonpos_of_nonneg_of_nonpos hs.le hBad,mul_neg_of_pos_of_neg hu hSign]
  have hApproach := B.trace.last_edge_approaches_nonzero S hGP hX hLeft hCompact F (p,q)
    (fun _ he => B.trace_edge_provenance he) hDistinct hTree hTargetOff hCross hOnEdge hNearSign
    (hValue _ B.portal_mem_trace z hPortal) hNonzero
  obtain ⟨r,hr,hBall⟩ := B.trace.corner_ball_avoids_other_edges hGP hA hB
  obtain ⟨x,hx,_,_,hNear,_⟩ := open_edge_samples_near_corner (P.pt a) (P.pt v) (P.pt b) hr
  have hFilled := B.trace.left_corner_wedge_subset hX hA hReflex.ne hr hBall B.trace_subset_region
    hExterior hFar hx hNear (hValue _ hA x hx) hNonzero
  exact B.trace.last_edge_has_reflex_tangent_signs S hGP hX hLeft hCompact (F.feasible t)
    (F.shortest t) hTripTarget hA hB hReflex hTargetOff (hRight _ (B.trace.mem_reversed.mpr hB))
    hr hFilled hApproach

end

end ConvexLean.PolygonVisibility.ParentJournal
