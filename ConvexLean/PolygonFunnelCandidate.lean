import ConvexLean.PolygonFunnelMeshPortal
import ConvexLean.PolygonFunnelTangency

/-! A chosen shortest path into the next triangle has its last predecessor
among the vertices of the two current funnel arms. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem positive_face_has_only_its_vertices (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) {p q t v : Fin n}
    (hPositive : 0 < orient (P.pt p) (P.pt q) (P.pt t))
    (hSubset : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ R)
    (hMem : P.pt v ∈ Projection.triangle (P.pt p) (P.pt q) (P.pt t)) : v = p ∨ v = q ∨ v = t := by
  by_contra! hNe
  have hpq : p ≠ q := by intro h; subst q; simp [orient] at hPositive
  have hqt : q ≠ t := by intro h; subst t; simp [orient,mul_comm] at hPositive
  have htp : t ≠ p := by intro h; subst t; simp [orient] at hPositive
  obtain ⟨hA,hB,hC⟩ := (Projection.mem_triangle_iff hPositive).mp hMem
  have hPos {a b : Fin n} (hAB : a ≠ b) (hVA : v ≠ a) (hVB : v ≠ b)
      (hNonneg : 0 ≤ orient (P.pt a) (P.pt b) (P.pt v)) : 0 < orient (P.pt a) (P.pt b) (P.pt v) :=
    lt_of_le_of_ne hNonneg (Ne.symm (hGP a b v hAB hVA.symm hVB.symm))
  have hInterior := (Projection.mem_interior_triangle_iff hPositive).mpr
    ⟨hPos hpq hNe.1 hNe.2.1 hA,hPos hqt hNe.2.1 hNe.2.2 hB,hPos htp hNe.2.2 hNe.1 hC⟩
  have hIn := interior_mono hSubset hInterior
  exact (mem_interior_iff_notMem_frontier (interior_subset hIn)).mp hIn (S.vertices v)

private theorem face_has_only_its_vertices (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) {p q t v : Fin n}
    (hOrient : orient (P.pt p) (P.pt q) (P.pt t) ≠ 0)
    (hSubset : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ R)
    (hMem : P.pt v ∈ Projection.triangle (P.pt p) (P.pt q) (P.pt t)) : v = p ∨ v = q ∨ v = t := by
  rcases lt_or_gt_of_ne hOrient with hNeg | hPos
  · have hPositive : 0 < orient (P.pt q) (P.pt p) (P.pt t) := by rw [orient_swap (P.pt q) (P.pt p)]; exact neg_pos.mpr hNeg
    have hSwap : Projection.triangle (P.pt q) (P.pt p) (P.pt t) = Projection.triangle (P.pt p) (P.pt q) (P.pt t) := by
      unfold Projection.triangle
      rw [Set.insert_comm]
    rcases positive_face_has_only_its_vertices S hGP hPositive (hSwap.symm ▸ hSubset) (hSwap.symm ▸ hMem) with h | h
    · exact Or.inr (Or.inl h)
    · exact h.elim Or.inl (fun he => Or.inr (Or.inr he))
  · exact positive_face_has_only_its_vertices S hGP hPos hSubset hMem

private theorem vertex_in_walk_support (P : Input n) {a v : Fin n} {path : List (Fin n)}
    (hv : v ∈ a :: path) : P.pt v ∈ vertexWalkSupport P a path := by
  induction path generalizing a with
  | nil => exact show P.pt v = P.pt a from congrArg P.pt (List.mem_singleton.mp hv)
  | cons b rest ih =>
    rcases List.mem_cons.mp hv with rfl | hTail
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (ih hTail)

private theorem walk_last_index {s t : Fin n} {path : List (Fin n)} (h : VertexWalk P R s t path) :
    (s :: path).getLast? = some t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

/-- The last vertex before the target in the chosen shortest path lies on the
actual funnel trace. The path itself supplies the required open crossing when
the predecessor is not already a portal endpoint. -/
theorem FunnelBoundary.chosen_predecessor_on_trace {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt p) (P.pt q), z ∈ frontier R)
    {v t : Fin n} (hNe : v ≠ t) (hFinal : F.paths t = F.paths v ++ [t])
    (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hOrient : orient (P.pt p) (P.pt q) (P.pt t) ≠ 0) :
    ∃ edge ∈ B.trace.edges, v = edge.1 ∨ v = edge.2 := by
  by_cases hp : v = p
  · exact ⟨(p,q),B.portal_mem_trace,Or.inl hp⟩
  by_cases hq : v = q
  · exact ⟨(p,q),B.portal_mem_trace,Or.inr hq⟩
  obtain ⟨pre,hPre⟩ := List.getLast?_eq_some_iff.mp (walk_last_index (F.feasible v))
  have hFull : root :: F.paths t = pre ++ [v,t] := by
    rw [hFinal,← List.cons_append,hPre,List.append_assoc]
    rfl
  have hParent : F.TreeEdge v t := by
    refine ⟨t,Or.inl ?_⟩
    rw [hFull]
    exact List.infix_append_right
  obtain ⟨f,h,optimum,hVisits⟩ :=
    F.minimum_route_visits_support S hLeft hCompact t (split.near_subset hRoot)
  let T := walkDistance P root (F.paths t)
  let cell := Projection.triangle (P.pt p) (P.pt q) (P.pt t)
  have hConvex : Convex ℝ cell := convex_convexHull ℝ _
  have hPortal : segment ℝ (P.pt p) (P.pt q) ⊆ cell := hConvex.segment_subset
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
  have hTarget : P.pt t ∈ cell := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
  obtain ⟨u,hu,hAt⟩ := hVisits (P.pt v) (vertex_in_walk_support P (by rw [hFull]; simp))
  obtain ⟨entry,hEntry,hEntryEdge,_,hSuffix,_,_⟩ :=
    split.optimal_into_convex_cell h optimum hRoot hConvex hCell hPortal hTarget
  have hBefore : u < entry := by
    by_contra! huEntry
    have hCellV : P.pt v ∈ cell := hAt ▸ hSuffix u ⟨huEntry,hu.2⟩
    rcases face_has_only_its_vertices S hGP hOrient (hCell.trans split.far_subset) hCellV with hEq | hEq | hEq
    · exact hp hEq
    · exact hq hEq
    · exact hNe hEq
  have hAfter : entry < T := by
    by_contra! hOrder
    have hEq : entry = T := le_antisymm hEntry.2 hOrder
    rw [hEq,h.arrivesAt] at hEntryEdge
    exact hOrient (segment_collinear hEntryEdge)
  have hSee : Sees R (f u) (f T) := by rw [hAt,h.arrivesAt]; exact F.treeEdge_visible hParent
  have hAffine := h.affine_on_visible_interval optimum hu.1 (hBefore.trans hAfter) le_rfl
    ⟨hBefore.le,hAfter.le⟩ hSee
  rw [hAt,h.arrivesAt] at hAffine
  have hPos : 0 < (entry-u)/(T-u) := div_pos (sub_pos.mpr hBefore) (sub_pos.mpr (hBefore.trans hAfter))
  have hSmall : (entry-u)/(T-u) < 1 := (div_lt_one (sub_pos.mpr (hBefore.trans hAfter))).mpr
    (sub_lt_sub_right hAfter u)
  have hCross : f entry ∈ openSegment ℝ (P.pt v) (P.pt t) :=
    ⟨1-(entry-u)/(T-u),(entry-u)/(T-u),sub_pos.mpr hSmall,hPos,by ring,hAffine.symm⟩
  have hNotVertex := VisibilityTest.openSegment_nonvertex hGP hNe hCross
  have hOpenEdge := mem_openSegment_of_ne_left_right (hNotVertex p).symm (hNotVertex q).symm hEntryEdge
  exact B.predecessor_on_trace S hGP hX hLeft hCompact hExterior hFar split hRoot hConnected hAnchor
    hNe hParent hCell hOrient hOpenEdge hCross

end

end ConvexLean.PolygonVisibility.ParentJournal
