import ConvexLean.PolygonFunnelHopIntervals

/-! At a boundary vertex not directly visible from the root, every
optimal anchor gives the chosen discrete first hop. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

theorem RootPaths.vertex_is_anchor (F : RootPaths P R root) (S : PolygonSides P R) (v : Fin n) :
    F.IsAnchor v (P.pt v) := by
  have hPoint : P.pt v ∈ R := by
    simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices v)
  refine ⟨by simpa [Sees] using hPoint,?_⟩
  intro a ha
  have hRoute : VertexWalk P R root v (F.paths a ++ [v]) :=
    (F.feasible a).append (.cons ha (.nil _))
  have hCost := F.shortest v _ hRoute
  rw [walkDistance_append (F.feasible a)] at hCost
  simpa [RootPaths.anchorScore,walkDistance,euclideanDistance] using hCost

theorem RootPaths.anchorHop_at_invisible_vertex (F : RootPaths P R root) (S : PolygonSides P R)
    {v a : Fin n} (hInvisible : ¬ Sees R (P.pt root) (P.pt v)) (ha : F.IsAnchor a (P.pt v)) :
    F.anchorHop a = (F.paths v).head? := by
  by_cases he : a = v
  · subst a
    rfl
  have hRootV : v ≠ root := fun he => hInvisible (he.symm ▸ (F.vertex_is_anchor S root).1)
  have hRootA : a ≠ root := fun he => hInvisible (he ▸ ha.1)
  have hSimpleA := F.nodup a
  have hAlt : VertexWalk P R root v (F.paths a ++ [v]) := (F.feasible a).append (.cons ha.1 (.nil _))
  have hBetter := ha.2 v (F.vertex_is_anchor S v).1
  have hCost : walkDistance P root (F.paths a ++ [v]) ≤ walkDistance P root (F.paths v) := by
    rw [walkDistance_append (F.feasible a)]
    simpa [RootPaths.anchorScore,walkDistance,euclideanDistance] using hBetter
  have hFresh : v ∉ root :: F.paths a := by
    intro hIn
    obtain ⟨pre,post,hSplit,_,hPre,hPost⟩ :=
      vertexWalk_prefix (F.feasible a) ((List.mem_cons.mp hIn).resolve_left hRootV)
    have hPostNonnegative : 0 ≤ walkDistance P v post :=
      (Real.sqrt_nonneg _).trans hPost.distance_le
    have hPrefixCost := F.shortest v pre hPre
    have hStrict := distance_pos_of_points_ne (P.distinct.ne he)
    rw [hSplit,List.append_assoc,walkDistance_append hPre,walkDistance_append hPost] at hCost
    simp only [walkDistance,add_zero] at hCost
    linarith only [hCost,hPostNonnegative,hPrefixCost,hStrict]
  have hSimple : (root :: (F.paths a ++ [v])).Nodup := by
    rw [← List.cons_append]
    exact List.nodup_append.mpr ⟨hSimpleA,by simp,
      fun x hx y hy he => hFresh ((he.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
  have hPath := F.unique v _ hAlt hSimple (fun ys hy => hCost.trans (F.shortest v ys hy))
  unfold RootPaths.anchorHop
  rw [← hPath]
  cases hCase : F.paths a with
  | nil =>
    have h := F.feasible a
    rw [hCase] at h
    cases h
    exact (hRootA rfl).elim
  | cons first rest => rfl

/-- If neither endpoint of a polygon side is directly visible, a change
of the discrete first hop across the side forces a visible child window
endpoint in its relative interior. -/
theorem RootPaths.boundary_first_hop_change_witness (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hInvisibleP : ¬ Sees R (P.pt root) (P.pt e.1))
    (hInvisibleQ : ¬ Sees R (P.pt root) (P.pt e.2))
    (hChange : (F.paths e.1).head? ≠ (F.paths e.2).head?) :
    ∃ child, root ≠ child ∧ F.paths child = [child] ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        parentRayWindow P R hCompact root child = some ⟨root,boundarySidePoint P e r⟩ := by
  by_contra hMissing
  have hNo r (hr : r ∈ Set.Ioo (0 : ℝ) 1) v (hNe : root ≠ v) (hPath : F.paths v = [v]) :
      parentRayWindow P R hCompact root v ≠ some ⟨root,boundarySidePoint P e r⟩ :=
    fun h => hMissing ⟨v,hNe,hPath,r,hr,h⟩
  let point := boundarySidePoint P e
  have hCont : Continuous point := by unfold point boundarySidePoint; fun_prop
  have hP0 : point 0 = P.pt e.1 := by simp [point,boundarySidePoint]
  have hQ1 : point 1 = P.pt e.2 := by simp [point,boundarySidePoint]
  have hP : Filter.Tendsto point (𝓝 (0 : ℝ)) (𝓝 (P.pt e.1)) := by rw [← hP0]; exact hCont.continuousAt
  have hQ : Filter.Tendsto point (𝓝 (1 : ℝ)) (𝓝 (P.pt e.2)) := by rw [← hQ1]; exact hCont.continuousAt
  have hStableP := hP.eventually (F.anchorHop_stable_near S hLeft hCompact (F.vertex_is_anchor S e.1)
    (fun _ ha => F.anchorHop_at_invisible_vertex S hInvisibleP ha))
  have hStableQ := hQ.eventually (F.anchorHop_stable_near S hLeft hCompact (F.vertex_is_anchor S e.2)
    (fun _ ha => F.anchorHop_at_invisible_vertex S hInvisibleQ ha))
  have hClosureP : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl,zero_le_one⟩
  have hClosureQ : (1 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one,le_rfl⟩
  obtain ⟨s,hsEvent,hs⟩ := mem_closure_iff_nhds.mp hClosureP _ hStableP
  obtain ⟨t,htEvent,ht⟩ := mem_closure_iff_nhds.mp hClosureQ _ hStableQ
  have hOn (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : point r ∈ segment ℝ (P.pt e.1) (P.pt e.2) :=
    ⟨1-r,r,sub_nonneg.mpr hr.2.le,hr.1.le,by ring,rfl⟩
  have hSide : segment ℝ (P.pt e.1) (P.pt e.2) ⊆ R := by
    refine (S.onFrontier _ he).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hSeeP : Sees R (P.pt e.1) (point s) :=
    ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hOn s hs)).trans hSide
  have hSeeQ : Sees R (P.pt e.2) (point t) :=
    ((convex_segment _ _).segment_subset (right_mem_segment ℝ _ _) (hOn t ht)).trans hSide
  obtain ⟨a,ha⟩ := F.anchor_on_visible_side S hLeft hCompact he (hOn s hs)
  obtain ⟨b,hb⟩ := F.anchor_on_visible_side S hLeft hCompact he (hOn t ht)
  have hEq := F.anchorHop_constant_between_child_windows S hLeft hCompact hExterior hGP he
    le_rfl le_rfl hNo hs ht ha hb
  exact hChange ((hsEvent hSeeP a ha).symm.trans (hEq.trans (htEvent hSeeQ b hb)))

end

end ConvexLean.PolygonVisibility.ParentJournal
