import ConvexLean.PolygonFunnelAnchorTie
import ConvexLean.PolygonFunnelBoundaryWindow
import ConvexLean.PolygonFunnelWindowChanges

/-! A boundary point can admit different first hops only at the end
of a window cast by a direct neighbor of the root. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def RootPaths.anchorHop (F : RootPaths P R root) (anchor : Fin n) : Option (Fin n) :=
  (F.paths anchor).head?

private theorem root_of_changed_child_hop (F : RootPaths P R root) {a b : Fin n}
    (hParent : F.paths b = F.paths a ++ [b]) (hDifferent : F.anchorHop a ≠ F.anchorHop b) : a = root := by
  by_contra hNe
  have hNonempty : F.paths a ≠ [] := by
    intro hNil
    have hWalk := F.feasible a
    rw [hNil] at hWalk
    cases hWalk
    exact hNe rfl
  apply hDifferent
  unfold RootPaths.anchorHop
  rw [hParent]
  cases hPath : F.paths a with
  | nil => exact (hNonempty hPath).elim
  | cons first tail => rfl

theorem RootPaths.distinct_anchor_hops_are_root_window (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {x : Point} (hNew : x ∉ Set.range P.pt) {a b : Fin n}
    (ha : F.IsAnchor a x) (hb : F.IsAnchor b x) (hDiff : F.anchorHop a ≠ F.anchorHop b) :
    ∃ v, root ≠ v ∧ F.paths v = [v] ∧ Sees R (P.pt root) x ∧
      ∃ s > 0, x = outwardRay (P.pt root) (P.pt v) s ∧
        s ∈ VisibleRayTimes R (P.pt root) (P.pt v) := by
  have hNe : a ≠ b := fun h => hDiff (congrArg F.anchorHop h)
  rcases F.tied_anchors_lie_on_parent_ray S hLeft hCompact hExterior hGP hNew hNe ha hb with h | h
  · have hRoot := root_of_changed_child_hop F h.1 hDiff
    subst a
    exact ⟨b,hNe,by simpa only [F.root_path_nil,List.nil_append] using h.1,ha.1,h.2⟩
  · have hRoot := root_of_changed_child_hop F h.1 (fun he => hDiff he.symm)
    subst b
    exact ⟨a,hNe.symm,by simpa only [F.root_path_nil,List.nil_append] using h.1,hb.1,h.2⟩

private theorem parent_ray_window_of_maximum (hCompact : IsCompact R) {a b : Fin n}
    (hNe : a ≠ b) {s : ℝ} (hs : 0 < s) (hSeen : s ∈ VisibleRayTimes R (P.pt a) (P.pt b))
    (hMax : ∀ t ∈ VisibleRayTimes R (P.pt a) (P.pt b), t ≤ s) :
    parentRayWindow P R hCompact a b = some ⟨a,outwardRay (P.pt a) (P.pt b) s⟩ := by
  classical
  have hb := hSeen.2 (left_mem_segment ℝ _ _)
  unfold parentRayWindow
  rw [dite_eq_left (show a ≠ b ∧ P.pt b ∈ R from ⟨hNe,hb⟩)]
  let spec := visible_ray_has_maximum (P.distinct.ne hNe) hCompact hb
  have hSpec := Classical.choose_spec spec
  have hEq : Classical.choose spec = s := le_antisymm (hMax _ hSpec.1) (hSpec.2 _ hSeen)
  change (if 0 < Classical.choose spec then
    some (⟨a,outwardRay (P.pt a) (P.pt b) (Classical.choose spec)⟩ : ParentRayWindow n) else none) = _
  rw [hEq,ite_eq_left hs]

/-- Every nonvertex boundary tie between different first hops is a
geometric window endpoint of a visible child of the fixed source. -/
theorem RootPaths.boundary_hop_tie_is_child_window (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {x : Point} (hNew : x ∉ Set.range P.pt) (hBoundary : x ∈ frontier R) {a b : Fin n}
    (ha : F.IsAnchor a x) (hb : F.IsAnchor b x) (hDiff : F.anchorHop a ≠ F.anchorHop b) :
    ∃ v, root ≠ v ∧ F.paths v = [v] ∧
      parentRayWindow P R hCompact root v = some ⟨root,x⟩ := by
  obtain ⟨v,hNe,hPath,_,s,hs,hRay,hSeen⟩ := F.distinct_anchor_hops_are_root_window
    S hLeft hCompact hExterior hGP hNew ha hb hDiff
  have hMax := boundary_nonvertex_ray_is_maximal S hLeft hGP hNe hs
    (hRay ▸ hBoundary) (hRay ▸ hNew)
  exact ⟨v,hNe,hPath,hRay.symm ▸ parent_ray_window_of_maximum hCompact hNe hs hSeen hMax⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
