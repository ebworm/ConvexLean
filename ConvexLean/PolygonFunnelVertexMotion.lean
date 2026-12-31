import ConvexLean.PolygonFunnelVertexEntry
import ConvexLean.FiniteStability

/-! The first-hop row just after an original boundary vertex is obtained
by rebasing its visible targets and preserving everyone else's parent. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def outgoingVertexParent (trees : ∀ v : Fin n, RootPaths P R v) (r q v : Fin n) : Option (Fin n) := by
  classical
  exact if Sees R (P.pt v) (P.pt r) then
    (if 0 ≤ orient (P.pt r) (P.pt q) (P.pt v) then none else some r) else rootParents trees r v

theorem outgoing_vertex_parent_agrees_near (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (r v : Fin n) :
    let parent := outgoingVertexParent trees r (B.next r) v
    ∀ᶠ y in 𝓝 (P.pt r), y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) →
      (parent = none ↔ Sees R (P.pt v) y) ∧ ∃ w, (trees v).IsAnchor w y ∧ (trees v).anchorHop w = parent := by
  let F := trees v
  let parent := outgoingVertexParent trees r (B.next r) v
  have hActive := active_near_outgoing_side_iff S hLeft B hGP hX r v
  have hSide : segment ℝ (P.pt r) (P.pt (B.next r)) ⊆ R := by
    refine (S.onFrontier _ (B.outgoing r)).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hMove {y : Point} (hy : y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r))) : Sees R (P.pt r) y :=
    ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _ hy)).trans hSide
  have hAnchored {y : Point} (hy : y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r))) : ∃ w, F.IsAnchor w y :=
    F.anchor_on_visible_side S hLeft hCompact (B.outgoing r) (openSegment_subset_segment ℝ _ _ hy)
  by_cases hVisible : Sees R (P.pt v) (P.pt r)
  · by_cases hSideTurn : 0 ≤ orient (P.pt r) (P.pt (B.next r)) (P.pt v)
    · have hParent : parent = none := by simp [parent,outgoingVertexParent,hVisible,hSideTurn]
      filter_upwards [hActive] with y hy hOpen
      have hSeen := (hy hOpen).mpr ⟨hVisible,hSideTurn⟩
      exact ⟨⟨fun _ => hSeen,fun _ => hParent⟩,v,F.source_is_anchor_when_visible hSeen,
        by change (F.paths v).head? = parent; rw [F.root_path_nil,hParent]; rfl⟩
    · have hParent : parent = some r := by simp [parent,outgoingVertexParent,hVisible,hSideTurn]
      have hEndpoint := F.endpoint_visible_iff_live_or_child S hLeft hCompact hGP r
      filter_upwards [hActive,hEndpoint] with y hy hNear hOpen
      have hHidden : ¬ Sees R (P.pt v) y := fun h => hSideTurn ((hy hOpen).mp h).2
      obtain ⟨w,hw⟩ := hAnchored hOpen
      have hHop := ((hNear (hMove hOpen) w hw).mp hVisible).resolve_left hHidden
      exact ⟨⟨fun he => (show (some r : Option (Fin n)) ≠ none from by simp) (hParent.symm.trans he) |>.elim,
          fun he => (hHidden he).elim⟩,
        w,hw,hHop.trans hParent.symm⟩
  · have hParent : parent = rootParents trees r v := by simp [parent,outgoingVertexParent,hVisible]
    have hDifferent : r ≠ v := by
      intro he
      subst r
      have hv : P.pt v ∈ R := by simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices v)
      exact hVisible (by simpa [Sees] using hv)
    have hNonempty : parent ≠ none := fun he => hDifferent ((rootParents_none_iff trees r v).mp (hParent.symm.trans he))
    have hAt := F.vertex_is_anchor S r
    have hStable := F.anchorHop_stable_near S hLeft hCompact hAt
      (fun w hw => F.anchorHop_at_invisible_vertex S hVisible hw)
    filter_upwards [hActive,hStable] with y hy hNear hOpen
    have hHidden : ¬ Sees R (P.pt v) y := fun h => hVisible ((hy hOpen).mp h).1
    obtain ⟨w,hw⟩ := hAnchored hOpen
    have hHop := hNear (hMove hOpen) w hw
    exact ⟨⟨fun he => (hNonempty he).elim,fun he => (hHidden he).elim⟩,w,hw,hHop.trans hParent.symm⟩

/-- The same sufficiently short outgoing interval works for all targets. -/
theorem outgoing_vertex_parents_agree_near (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (r : Fin n) :
    ∀ᶠ y in 𝓝 (P.pt r), y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) → ∀ v,
      (outgoingVertexParent trees r (B.next r) v = none ↔ Sees R (P.pt v) y) ∧
      ∃ w, (trees v).IsAnchor w y ∧ (trees v).anchorHop w = outgoingVertexParent trees r (B.next r) v := by
  have hAll := finite_eventually (Finset.univ : Finset (Fin n))
    (fun v y => y ∈ openSegment ℝ (P.pt r) (P.pt (B.next r)) →
      (outgoingVertexParent trees r (B.next r) v = none ↔ Sees R (P.pt v) y) ∧
      ∃ w, (trees v).IsAnchor w y ∧ (trees v).anchorHop w = outgoingVertexParent trees r (B.next r) v)
    (fun v _ => outgoing_vertex_parent_agrees_near trees S hLeft B hCompact hGP hX r v)
  filter_upwards [hAll] with y hNear hy v
  exact hNear v (Finset.mem_univ _) hy

end

end ConvexLean.PolygonVisibility.ParentJournal
