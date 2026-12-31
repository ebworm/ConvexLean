import ConvexLean.PolygonFunnelParentContact

/-! When the entering edge itself is a shortest-path tree edge, only its
two endpoints can be the next vertex's parent. This is the degenerate
funnel case in which one portal endpoint is the common ancestor. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root p q t : Fin n}

private theorem actual_path_visits_vertex {a w : Fin n} {path : List (Fin n)} (hw : w ∈ a :: path) :
    P.pt w ∈ vertexWalkSupport P a path := by
  induction path generalizing a with
  | nil => exact show P.pt w = P.pt a from congrArg P.pt (List.mem_singleton.mp hw)
  | cons b rest ih =>
    rcases List.mem_cons.mp hw with rfl | hTail
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (ih hTail)

private theorem walk_terminal_vertex {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs) :
    (a :: xs).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

theorem FunnelFace.face_vertices (G : FunnelFace P R root p q t) {v : Fin n}
    (hv : P.pt v ∈ Projection.triangle (P.pt p) (P.pt q) (P.pt t)) :
    v = p ∨ v = q ∨ v = t := by
  by_contra! hDifferent
  have hpq : q ≠ p := by
    intro h
    have hSign := G.negativeSide
    rw [h] at hSign
    simp [orient] at hSign
  have hpt := G.portal_vertex_ne_target.1
  have hqt := G.portal_vertex_ne_target.2
  have hTurn : 0 < orient (P.pt q) (P.pt p) (P.pt t) := by
    rw [orient_swap (P.pt q) (P.pt p)]
    exact neg_pos.mpr G.negativeSide
  have hSwap : Projection.triangle (P.pt q) (P.pt p) (P.pt t) =
      Projection.triangle (P.pt p) (P.pt q) (P.pt t) := by
    unfold Projection.triangle
    rw [Set.insert_comm]
  have hInside := (Projection.mem_triangle_iff hTurn).mp (hSwap.symm ▸ hv)
  have hStrict {a b : Fin n} (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v)
      (hWeak : 0 ≤ orient (P.pt a) (P.pt b) (P.pt v)) : 0 < orient (P.pt a) (P.pt b) (P.pt v) :=
    lt_of_le_of_ne hWeak (G.generalPosition a b v hab hav hbv).symm
  have hInterior := (Projection.mem_interior_triangle_iff hTurn).mpr
    ⟨hStrict hpq hDifferent.2.1.symm hDifferent.1.symm hInside.1,
      hStrict hpt hDifferent.1.symm hDifferent.2.2.symm hInside.2.1,
      hStrict hqt.symm hDifferent.2.2.symm hDifferent.2.1.symm hInside.2.2⟩
  have hSubset : Projection.triangle (P.pt q) (P.pt p) (P.pt t) ⊆ R := by
    rw [hSwap]
    exact G.triangleInFar.trans G.split.far_subset
  have hRegionInterior := interior_mono hSubset hInterior
  exact (mem_interior_iff_notMem_frontier (interior_subset hRegionInterior)).mp hRegionInterior (G.sides.vertices v)

/-- A genuine predecessor distinct from the face vertices is on the near
side. The optimal route is already inside the new cell after its first
portal contact. -/
theorem FunnelFace.chosen_parent_near (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} {v : Fin n} (hvp : v ≠ p) (hvq : v ≠ q) (hvt : v ≠ t)
    (hParent : F.paths t = F.paths v ++ [t]) : P.pt v ∈ G.split.near := by
  let cell := Projection.triangle (P.pt p) (P.pt q) (P.pt t)
  let duration := walkDistance P root (F.paths t)
  have hConvex : Convex ℝ cell := convex_convexHull ℝ _
  have hCell : cell ⊆ R := G.triangleInFar.trans G.split.far_subset
  have hP : P.pt p ∈ cell := subset_convexHull ℝ _ (by simp)
  have hQ : P.pt q ∈ cell := subset_convexHull ℝ _ (by simp)
  have hT : P.pt t ∈ cell := subset_convexHull ℝ _ (by simp)
  obtain ⟨f,h,optimum,hVisits⟩ := F.minimum_route_visits_support G.sides G.leftNeighborhood
    G.compact t (G.split.near_subset G.rootNear)
  obtain ⟨entry,hEntry,hOnPortal,hPrefix⟩ := G.split.first_contact h optimum G.rootNear (G.triangleInFar hT)
  have hAtEntry : f entry ∈ cell := hConvex.segment_subset hP hQ hOnPortal
  have hAtEnd : f duration ∈ cell := h.arrivesAt.symm ▸ hT
  have hAfter := h.stays_in_convex_interval optimum hConvex hCell hEntry.1 hEntry.2 le_rfl hAtEntry hAtEnd
  have hvList : v ∈ root :: F.paths t := by
    rw [hParent,← List.cons_append]
    exact List.mem_append_left _ (List.mem_of_getLast? (walk_terminal_vertex (F.feasible v)))
  obtain ⟨time,hTime,he⟩ := hVisits (P.pt v) (actual_path_visits_vertex hvList)
  by_cases hBefore : time ≤ entry
  · exact he ▸ hPrefix time ⟨hTime.1,hBefore⟩
  · have hIn : P.pt v ∈ cell := he ▸ hAfter time ⟨(lt_of_not_ge hBefore).le,hTime.2⟩
    exact (G.face_vertices hIn).elim (fun h => (hvp h).elim) (fun hh => hh.elim
      (fun h => (hvq h).elim) (fun h => (hvt h).elim))

/-- Proper tree-edge crossings are impossible. Hence a face entered across
a tree edge can be processed by a two-endpoint choice. -/
theorem FunnelFace.chosen_parent_endpoint_of_tree_portal (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} {v : Fin n} (hPortal : F.TreeEdge p q) (hNe : v ≠ t)
    (hParent : F.paths t = F.paths v ++ [t]) : v = p ∨ v = q := by
  by_contra! hDifferent
  have hNear := G.chosen_parent_near hDifferent.1 hDifferent.2 hNe hParent
  have hTree := F.tree_edge_from_last_parent hParent
  have hCross := G.near_chord_crosses hNear hDifferent.1 hDifferent.2 (F.treeEdge_visible hTree)
  exact F.geometrically_noncrossing_of_compact G.sides G.leftNeighborhood G.compact G.generalPosition
    hTree hPortal hCross

end

end ConvexLean.PolygonVisibility.ParentJournal
