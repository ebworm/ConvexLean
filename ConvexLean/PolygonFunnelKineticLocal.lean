import ConvexLean.PolygonFunnelHopStability

/-! The local structure of a visibility event: its blocker remains
visible, and an invisible neighbor of the event already uses that
blocker as its first hop. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

theorem RootPaths.source_is_anchor_when_visible (F : RootPaths P R root) {x : Point}
    (hSee : Sees R (P.pt root) x) : F.IsAnchor root x := by
  refine ⟨hSee,?_⟩
  intro a _
  simp only [RootPaths.anchorScore,F.root_path_nil,walkDistance,zero_add]
  exact (euclideanTriangle (P.pt root) (P.pt a) x).1.trans
    (add_le_add (F.feasible a).distance_le le_rfl)

theorem RootPaths.blocker_is_strict_anchor (F : RootPaths P R root)
    (hGP : Projection.GeneralPosition P) {v : Fin n} (hNe : v ≠ root) {s : ℝ} (hs : 0 < s)
    (hSee : Sees R (P.pt root) (outwardRay (P.pt v) (P.pt root) s)) :
    F.IsStrictAnchor root (outwardRay (P.pt v) (P.pt root) s) := by
  let x := outwardRay (P.pt v) (P.pt root) s
  refine ⟨hSee,?_⟩
  intro b hB _
  simp only [RootPaths.anchorScore,F.root_path_nil,walkDistance,zero_add]
  by_cases hEq : b = v
  · subst b
    have hDistance := distance_pos_of_points_ne (P.distinct.ne hNe)
    have hShift := euclideanDistance_ray_add (P.pt v) (P.pt root) hs.le
    have hToChild := (F.feasible v).distance_le
    rw [euclideanDistance_comm (P.pt root) (P.pt v)] at hToChild
    linarith only [hDistance,hShift,hToChild]
  · have hOrient : orient (P.pt root) x (P.pt b) = -s * orient (P.pt root) (P.pt v) (P.pt b) := by
      unfold x outwardRay orient
      change
        ((P.pt root).1+s*((P.pt root).1-(P.pt v).1)-(P.pt root).1)*((P.pt b).2-(P.pt root).2) -
        ((P.pt root).2+s*((P.pt root).2-(P.pt v).2)-(P.pt root).2)*((P.pt b).1-(P.pt root).1) = _
      ring
    have hNonzero : orient (P.pt root) x (P.pt b) ≠ 0 := by
      rw [hOrient]
      exact mul_ne_zero (neg_ne_zero.mpr hs.ne') (hGP _ _ _ hNe.symm hB.symm (fun h => hEq h.symm))
    exact (strict_triangle_of_noncollinear hNonzero).trans_le
      (add_le_add (F.feasible b).distance_le le_rfl)

/-- The blocker of a window event is directly visible on both sides of
the event, restricted to sufficiently short visible boundary motion. -/
theorem RootPaths.blocker_stays_visible (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hGP : Projection.GeneralPosition P) {v : Fin n} (hNe : v ≠ root) {s : ℝ} (hs : 0 < s)
    (hSee : Sees R (P.pt root) (outwardRay (P.pt v) (P.pt root) s)) :
    ∀ᶠ y in 𝓝 (outwardRay (P.pt v) (P.pt root) s),
      Sees R (outwardRay (P.pt v) (P.pt root) s) y → Sees R (P.pt root) y := by
  let x := outwardRay (P.pt v) (P.pt root) s
  have hStrict := F.blocker_is_strict_anchor hGP hNe hs hSee
  have hRoot := F.source_is_anchor_when_visible hSee
  have hFamily (a : Fin n) (h : F.IsAnchor a x) : a = root := by
    by_contra hDifferent
    exact (not_lt_of_ge (h.2 root hSee)) (hStrict.2 a hDifferent h.1)
  have hNear := F.anchors_stay_in_local_family S hLeft hCompact hRoot hFamily
  obtain ⟨f,hF⟩ := travel_of_segment hSee
  filter_upwards [hNear] with y hY hXY
  obtain ⟨g,hG⟩ := travel_of_segment hXY
  obtain ⟨w,hW⟩ := hF.append hG
  obtain ⟨a,ha⟩ := F.anchor_exists S hLeft hCompact hW
  exact hY hXY a ha ▸ ha.1

theorem RootPaths.child_window_anchors (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P) {child : Fin n}
    (hNe : root ≠ child) (hPath : F.paths child = [child]) {s : ℝ} (hs : 0 < s)
    (hTimes : s ∈ VisibleRayTimes R (P.pt root) (P.pt child))
    (hNew : outwardRay (P.pt root) (P.pt child) s ∉ Set.range P.pt) :
    ∀ a, F.IsAnchor a (outwardRay (P.pt root) (P.pt child) s) → a = root ∨ a = child := by
  let x := outwardRay (P.pt root) (P.pt child) s
  have hParent : F.paths child = F.paths root ++ [child] := by simpa [F.root_path_nil] using hPath
  have hTree := F.treeEdge_visible (F.tree_edge_from_last_parent hParent)
  have hSee := visible_ray_from_base hTree hTimes
  have hRootA := F.source_is_anchor_when_visible hSee
  intro a ha
  by_cases hRoot : a = root
  · exact Or.inl hRoot
  by_cases hChild : a = child
  · exact Or.inr hChild
  have hCol : orient (P.pt root) (P.pt a) x = 0 := by
    rcases F.tied_anchors_form_parent_edge S hLeft hCompact hExterior hGP hNew
        (fun he => hRoot he.symm) hRootA ha with h | h
    · exact h.2
    · rw [orient_swap (P.pt root) (P.pt a)]
      change -orient (P.pt a) (P.pt root) (outwardRay (P.pt root) (P.pt child) s) = 0
      rw [h.2,neg_zero]
  have hScale : orient (P.pt root) (P.pt a) x = (1+s)*orient (P.pt root) (P.pt a) (P.pt child) := by
    unfold x outwardRay orient
    change ((P.pt a).1-(P.pt root).1)*
      ((P.pt child).2+s*((P.pt child).2-(P.pt root).2)-(P.pt root).2) -
      ((P.pt a).2-(P.pt root).2)*
      ((P.pt child).1+s*((P.pt child).1-(P.pt root).1)-(P.pt root).1) = _
    ring
  rw [hScale] at hCol
  have hNZ := hGP root a child (fun he => hRoot he.symm) hNe hChild
  exact False.elim (mul_ne_zero (by linarith only [hs] : 0 < 1+s).ne' hNZ hCol)

/-- Immediately next to the event, whenever the target is invisible,
its route already goes through the blocker. -/
theorem RootPaths.invisible_near_child_window_uses_blocker (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P) {child : Fin n}
    (hNe : root ≠ child) (hPath : F.paths child = [child]) {s : ℝ} (hs : 0 < s)
    (hTimes : s ∈ VisibleRayTimes R (P.pt root) (P.pt child))
    (hNew : outwardRay (P.pt root) (P.pt child) s ∉ Set.range P.pt) :
    ∀ᶠ y in 𝓝 (outwardRay (P.pt root) (P.pt child) s),
      Sees R (outwardRay (P.pt root) (P.pt child) s) y → ¬ Sees R (P.pt root) y →
        ∀ a, F.IsAnchor a y → F.anchorHop a = some child := by
  have hParent : F.paths child = F.paths root ++ [child] := by simpa [F.root_path_nil] using hPath
  have hTree := F.treeEdge_visible (F.tree_edge_from_last_parent hParent)
  have hSee := visible_ray_from_base hTree hTimes
  have hRoot := F.source_is_anchor_when_visible hSee
  have hFamily := F.child_window_anchors S hLeft hCompact hExterior hGP hNe hPath hs hTimes hNew
  have hNear := F.anchors_stay_in_local_family S hLeft hCompact hRoot hFamily
  filter_upwards [hNear] with y hy hMove hInvisible a ha
  rcases hy hMove a ha with rfl | rfl
  · exact (hInvisible ha.1).elim
  · simp [RootPaths.anchorHop,hPath]

/-- A visible nonvertex boundary point where visibility is lost under
arbitrarily short visible motion is a direct child's window endpoint. -/
theorem RootPaths.visibility_change_is_child_window (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {x : Point} (hNew : x ∉ Set.range P.pt) (hFront : x ∈ frontier R)
    (hSee : Sees R (P.pt root) x)
    (hEvent : ¬ (∀ᶠ y in 𝓝 x, Sees R x y → Sees R (P.pt root) y)) :
    ∃ child, root ≠ child ∧ F.paths child = [child] ∧
      parentRayWindow P R hCompact root child = some ⟨root,x⟩ := by
  by_contra hMissing
  have hRootA := F.source_is_anchor_when_visible hSee
  have hFamily (a : Fin n) (ha : F.IsAnchor a x) : a = root := by
    by_contra hDifferent
    have hSome : F.anchorHop a ≠ F.anchorHop root := by
      intro he
      rw [RootPaths.anchorHop,RootPaths.anchorHop,F.root_path_nil] at he
      have hNil : F.paths a = [] := List.head?_eq_none_iff.mp he
      have hPath := F.feasible a
      rw [hNil] at hPath
      cases hPath
      exact hDifferent rfl
    exact hMissing (F.boundary_hop_tie_is_child_window S hLeft hCompact hExterior hGP hNew hFront hRootA ha
      (fun he => hSome he.symm))
  have hNear := F.anchors_stay_in_local_family S hLeft hCompact hRootA hFamily
  obtain ⟨initial,hInitial⟩ := travel_of_segment hSee
  apply hEvent
  filter_upwards [hNear] with y hY hMove
  obtain ⟨last,hLast⟩ := travel_of_segment hMove
  obtain ⟨w,hW⟩ := hInitial.append hLast
  obtain ⟨a,ha⟩ := F.anchor_exists S hLeft hCompact hW
  exact hY hMove a ha ▸ ha.1

end

end ConvexLean.PolygonVisibility.ParentJournal
