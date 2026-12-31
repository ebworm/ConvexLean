import ConvexLean.PolygonFunnelVisibleFan
import ConvexLean.PolygonFunnelVertexHop

/-! At a boundary vertex, the visible targets are the preceding active
targets together with the targets in that vertex's child bucket. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem RootPaths.visible_has_single_edge_path {v : Fin n} (F : RootPaths P R v)
    {r : Fin n} (hNe : v ≠ r) (hVisible : Sees R (P.pt v) (P.pt r)) : F.paths r = [r] := by
  symm
  apply F.unique r [r] (.cons hVisible (.nil r)) (by simp [hNe])
  intro ys hW
  simpa only [walkDistance,add_zero] using hW.distance_le

theorem RootPaths.visible_of_first_hop {v : Fin n} (F : RootPaths P R v) {u r : Fin n}
    (hHop : F.anchorHop u = some r) : Sees R (P.pt v) (P.pt r) := by
  have hWalk := F.feasible u
  cases hList : F.paths u with
  | nil => simp [RootPaths.anchorHop,hList] at hHop
  | cons first tail =>
    have hFirst : first = r := by simpa [RootPaths.anchorHop,hList] using hHop
    rw [hList] at hWalk
    cases hWalk with
    | cons hEdge _ => exact hFirst ▸ hEdge

/-- An invisible point arbitrarily close to a visible original vertex
uses that vertex as its first hop from the fixed target. Conversely an
actual first hop to that vertex proves visibility there. -/
theorem RootPaths.endpoint_visible_iff_live_or_child {v : Fin n} (F : RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) (r : Fin n) :
    ∀ᶠ y in 𝓝 (P.pt r), Sees R (P.pt r) y → ∀ w, F.IsAnchor w y →
      (Sees R (P.pt v) (P.pt r) ↔ Sees R (P.pt v) y ∨ F.anchorHop w = some r) := by
  by_cases hSeen : Sees R (P.pt v) (P.pt r)
  · by_cases hVr : v = r
    · subst r
      filter_upwards [] with y hMove w _
      exact ⟨fun _ => Or.inl hMove,fun _ => hSeen⟩
    · have hPath := F.visible_has_single_edge_path hVr hSeen
      have hRoot := F.source_is_anchor_when_visible hSeen
      have hFamily (w : Fin n) (hw : F.IsAnchor w (P.pt r)) : w = v ∨ w = r := by
        by_cases hRoot : w = v
        · exact Or.inl hRoot
        by_cases hEnd : w = r
        · exact Or.inr hEnd
        have hStrict := strict_triangle_of_noncollinear (hGP v r w hVr (Ne.symm hRoot) (Ne.symm hEnd))
        have hLower := (F.feasible w).distance_le
        have hAnchor := hw.2 v hSeen
        simp only [RootPaths.anchorScore,F.root_path_nil,walkDistance,zero_add] at hAnchor
        exact (by linarith only [hStrict,hLower,hAnchor] : False).elim
      have hNear := F.anchors_stay_in_local_family S hLeft hCompact hRoot hFamily
      filter_upwards [hNear] with y hNear hMove w hw
      constructor
      · intro _
        rcases hNear hMove w hw with rfl | rfl
        · exact Or.inl hw.1
        · exact Or.inr (by simp [RootPaths.anchorHop,hPath])
      · exact fun _ => hSeen
  · let visible : Set Point := {y | Sees R (P.pt v) y}
    have hClosed : IsClosed visible := sees_from_closed S.closed (P.pt v)
    have hNear : ∀ᶠ y in 𝓝 (P.pt r), ¬ Sees R (P.pt v) y := hClosed.isOpen_compl.mem_nhds hSeen
    filter_upwards [hNear] with y hy hMove w hw
    constructor
    · exact fun h => (hSeen h).elim
    · rintro (h | h)
      · exact (hy h).elim
      · exact F.visible_of_first_hop h

end

end ConvexLean.PolygonVisibility.ParentJournal
