import ConvexLean.PolygonFunnelWindowCandidate

/-! The exact event domain on a side is finite. On a component between
events, the moving source's first-hop labels stay constant. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem RootPaths.first_hop_constant_between_visibility_events {v : Fin n} (F : RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo hi s t : ℝ}
    (hLo : 0 ≤ lo) (hHi : hi ≤ 1) (hs : s ∈ Set.Ioo lo hi) (ht : t ∈ Set.Ioo lo hi)
    (hNo : ∀ r ∈ Set.Ioo lo hi, ¬ F.BoundaryVisibilityEvent (boundarySidePoint P e r))
    {a b : Fin n} (ha : F.IsAnchor a (boundarySidePoint P e s)) (hb : F.IsAnchor b (boundarySidePoint P e t)) :
    F.anchorHop a = F.anchorHop b := by
  refine F.anchorHop_constant_between_child_windows S hLeft hCompact hOutside hGP he hLo hHi ?_ hs ht ha hb
  intro r hr w hNe hPath hWindow
  exact hNo r hr (direct_child_window_is_boundary_visibility_event F S hCompact hGP hX he
    ⟨hLo.trans_lt hr.1,hr.2.trans_le hHi⟩ hNe hPath hWindow)

def sideVisibilityEvents (trees : ∀ v : Fin n, RootPaths P R v) (e : Fin n × Fin n) : Set (ℝ × Fin n) :=
  {event | event.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (trees event.2).BoundaryVisibilityEvent (boundarySidePoint P e event.1)}

theorem sideVisibilityEvents_finite (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (trees : ∀ v : Fin n, RootPaths P R v)
    {e : Fin n × Fin n} (he : e ∈ S.sides) : (sideVisibilityEvents trees e).Finite := by
  let label (pair : Fin n × Fin n) : ℝ × Fin n :=
    match (raySideIntersection (P.pt pair.1) (P.pt pair.2) (P.pt e.1) (P.pt e.2)).out with
    | none => (0,pair.1)
    | some ray => (ray.1,pair.1)
  apply (Set.finite_range label).subset
  intro event hEvent
  obtain ⟨hr,hAt⟩ := hEvent
  obtain ⟨a,_,_,s,hHit,_⟩ := (boundaryVisibilityEvent_iff_reached_ray_candidate (trees event.2) S hLeft
    hCompact hOutside hGP hX he hr).mp hAt
  refine ⟨(event.2,a),?_⟩
  simp [label,hHit]

end

end ConvexLean.PolygonVisibility.ParentJournal
