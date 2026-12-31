import ConvexLean.PolygonFunnelRayGenuine

/-! Actual visibility events are exactly the reached, positive window
candidates computed by the oriented side-intersection routine. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem ray_window_parameters (hCompact : IsCompact R) {v a : Fin n} {x : Point}
    (hWin : parentRayWindow P R hCompact v a = some ⟨v,x⟩) :
    ∃ s > 0, x = outwardRay (P.pt v) (P.pt a) s ∧
      Sees R (P.pt a) x := by
  classical
  unfold parentRayWindow at hWin
  split at hWin
  · rename_i hStart
    let spec := visible_ray_has_maximum (P.distinct.ne hStart.1) hCompact hStart.2
    let s := Classical.choose spec
    change (if 0 < s then some (⟨v,outwardRay (P.pt v) (P.pt a) s⟩ : ParentRayWindow n) else none) = _ at hWin
    split at hWin
    · rename_i hPos
      have hX : x = outwardRay (P.pt v) (P.pt a) s :=
        (congrArg ParentRayWindow.endpoint (Option.some.inj hWin)).symm
      have hSeen := (Classical.choose_spec spec).1.2
      exact ⟨s,hPos,hX,hX.symm ▸ hSeen⟩
    · cases hWin
  · cases hWin

private theorem proper_side_ray_intersection (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {v a : Fin n} (hNe : v ≠ a) (hX : (P.pt a).1 ≠ (P.pt v).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {r s : ℝ} (hR : r ∈ Set.Ioo (0 : ℝ) 1) (hS : 0 < s)
    (hRay : sideParameterPoint (P.pt e.1) (P.pt e.2) r = outwardRay (P.pt v) (P.pt a) s) :
    ¬ (orient (P.pt v) (P.pt a) (P.pt e.1) = 0 ∧ orient (P.pt v) (P.pt a) (P.pt e.2) = 0) := by
  rintro ⟨hStart,hFinish⟩
  have hSideNe := S.distinctEndpoints e he
  have noCross (u : ℝ) (hU : 0 ≤ u)
      (hEq : u*(P.pt v).1+(1-u)*(P.pt a).1 = (P.pt a).1+s*((P.pt a).1-(P.pt v).1)) : False := by
    have hProd : (s+u)*((P.pt a).1-(P.pt v).1) = 0 := by linear_combination -hEq
    exact (mul_ne_zero (by positivity) (sub_ne_zero.mpr hX)) hProd
  have hRayX := congrArg Prod.fst hRay
  change (1-r)*(P.pt e.1).1+r*(P.pt e.2).1 = (P.pt a).1+s*((P.pt a).1-(P.pt v).1) at hRayX
  rcases vertex_or_endpoint hGP hNe hStart with hV | hA <;>
    rcases vertex_or_endpoint hGP hNe hFinish with hV' | hA'
  · exact hSideNe (hV.trans hV'.symm)
  · apply noCross (1-r) (sub_nonneg.mpr hR.2.le)
    rw [hV,hA'] at hRayX
    convert hRayX using 1 <;> ring
  · apply noCross r hR.1.le
    rw [hA,hV'] at hRayX
    convert hRayX using 1 <;> ring
  · exact hSideNe (hA.trans hA'.symm)

/-- Complete local equivalence. The right-hand side is an algebraic
candidate for a known target–blocker pair and a visibility test of the
blocker at the candidate. The global sweep must organize those tests. -/
theorem boundaryVisibilityEvent_iff_reached_ray_candidate {v : Fin n} (F : RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r) ↔
      ∃ a, v ≠ a ∧ F.paths a = [a] ∧ ∃ s,
        (raySideIntersection (P.pt v) (P.pt a) (P.pt e.1) (P.pt e.2)).out = some (r,s) ∧
        Sees R (P.pt a) (sideParameterPoint (P.pt e.1) (P.pt e.2) r) := by
  constructor
  · rintro ⟨hNew,hFront,hSee,hEvent⟩
    obtain ⟨a,hNe,hPath,hWindow⟩ := F.visibility_change_is_child_window S hLeft hCompact hExterior hGP
      hNew hFront hSee hEvent
    obtain ⟨s,hs,hRay,hReached⟩ := ray_window_parameters hCompact hWindow
    have hX' : (P.pt a).1 ≠ (P.pt v).1 := fun h => hNe (hX h).symm
    have hProper := proper_side_ray_intersection S hGP hNe hX' he hr hs hRay
    exact ⟨a,hNe,hPath,s,(raySideIntersection_exact hX').mpr ⟨hr,hs,hRay,hProper⟩,hReached⟩
  · rintro ⟨a,hNe,hPath,s,hHit,hReached⟩
    have hParent : F.paths a = F.paths v ++ [a] := by simpa [F.root_path_nil] using hPath
    have hLink := F.treeEdge_visible (F.tree_edge_from_last_parent hParent)
    exact raySideIntersection_is_visibility_event S F he (fun h => hNe (hX h).symm) hHit hLink hReached hGP

/-- Every positive direct-child window ending on the open side is a
visibility event, so intervals with no events have no first-hop windows. -/
theorem direct_child_window_is_boundary_visibility_event {v a : Fin n} (F : RootPaths P R v)
    (S : PolygonSides P R) (hCompact : IsCompact R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) {e : Fin n × Fin n} (he : e ∈ S.sides)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hNe : v ≠ a) (hPath : F.paths a = [a])
    (hWindow : parentRayWindow P R hCompact v a = some ⟨v,sideParameterPoint (P.pt e.1) (P.pt e.2) r⟩) :
    F.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r) := by
  obtain ⟨s,hs,hRay,hReached⟩ := ray_window_parameters hCompact hWindow
  have hX' : (P.pt a).1 ≠ (P.pt v).1 := fun h => hNe (hX h).symm
  have hProper := proper_side_ray_intersection S hGP hNe hX' he hr hs hRay
  have hHit := (raySideIntersection_exact hX').mpr ⟨hr,hs,hRay,hProper⟩
  have hParent : F.paths a = F.paths v ++ [a] := by simpa [F.root_path_nil] using hPath
  have hLink := F.treeEdge_visible (F.tree_edge_from_last_parent hParent)
  exact raySideIntersection_is_visibility_event S F he hX' hHit hLink hReached hGP

end

end ConvexLean.PolygonVisibility.ParentJournal
