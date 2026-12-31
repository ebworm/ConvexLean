import ConvexLean.PolygonFunnelHopStability

/-! The windows of visible children delimit the constant first-hop
intervals on each boundary side. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def boundarySidePoint (P : Input n) (e : Fin n × Fin n) (r : ℝ) : Point :=
  (1-r) • P.pt e.1+r • P.pt e.2

/-- Along any open subinterval of a side that contains no visible child
window endpoint, the first hop is the same at every source point. -/
theorem RootPaths.anchorHop_constant_between_child_windows (F : RootPaths P R root)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo hi : ℝ} (hLo : 0 ≤ lo) (hHi : hi ≤ 1)
    (hNoWindow : ∀ r ∈ Set.Ioo lo hi, ∀ v, root ≠ v → F.paths v = [v] →
      parentRayWindow P R hCompact root v ≠ some ⟨root,boundarySidePoint P e r⟩)
    {s t : ℝ} (hs : s ∈ Set.Ioo lo hi) (ht : t ∈ Set.Ioo lo hi) {a b : Fin n}
    (ha : F.IsAnchor a (boundarySidePoint P e s)) (hb : F.IsAnchor b (boundarySidePoint P e t)) :
    F.anchorHop a = F.anchorHop b := by
  let point := boundarySidePoint P e
  let domain := Set.Ioo lo hi
  have hPoint : Continuous point := by unfold point boundarySidePoint; fun_prop
  have hOn (u : ℝ) (hu : u ∈ domain) : point u ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) :=
    ⟨1-u,u,sub_pos.mpr (hu.2.trans_le hHi),hLo.trans_lt hu.1,by ring,rfl⟩
  have hSide : segment ℝ (P.pt e.1) (P.pt e.2) ⊆ R := by
    refine (S.onFrontier _ he).trans ?_
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hBetween (u v : ℝ) (hu : u ∈ domain) (hv : v ∈ domain) : Sees R (point u) (point v) :=
    ((convex_segment _ _).segment_subset (openSegment_subset_segment ℝ _ _ (hOn u hu))
      (openSegment_subset_segment ℝ _ _ (hOn v hv))).trans hSide
  have hExist (u : ℝ) (hu : u ∈ domain) : ∃ j, F.IsAnchor j (point u) :=
    F.anchor_on_visible_side S hLeft hCompact he (openSegment_subset_segment ℝ _ _ (hOn u hu))
  have hEqual (u : ℝ) (hu : u ∈ domain) {i j : Fin n}
      (hi : F.IsAnchor i (point u)) (hj : F.IsAnchor j (point u)) : F.anchorHop i = F.anchorHop j := by
    by_contra hDiff
    have hNoVertex : point u ∉ Set.range P.pt := by
      rintro ⟨v,hv⟩
      exact VisibilityTest.openSegment_nonvertex hGP (S.distinctEndpoints e he) (hOn u hu) v hv.symm
    have hFront := S.onFrontier _ he (openSegment_subset_segment ℝ _ _ (hOn u hu))
    obtain ⟨v,hNe,hPath,hWindow⟩ :=
      F.boundary_hop_tie_is_child_window S hLeft hCompact hExterior hGP hNoVertex hFront hi hj hDiff
    exact hNoWindow u hu v hNe hPath hWindow
  have hLocally (u : ℝ) (hu : u ∈ domain) {i : Fin n} (hi : F.IsAnchor i (point u)) :
      ∀ᶠ v in 𝓝 u, v ∈ domain ∧ ∀ j, F.IsAnchor j (point v) → F.anchorHop j = F.anchorHop i := by
    have hStable := F.anchorHop_stable_near S hLeft hCompact hi (fun j hj => hEqual u hu hj hi)
    have hEvent := hPoint.continuousAt.eventually hStable
    have hDomain : domain ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
    filter_upwards [hDomain,hEvent] with v hv hV
    exact ⟨hv,hV (hBetween u v hu hv)⟩
  let U : Set ℝ := {u | u ∈ domain ∧ ∃ i, F.IsAnchor i (point u) ∧ F.anchorHop i = F.anchorHop a}
  let V : Set ℝ := {u | u ∈ domain ∧ ∃ i, F.IsAnchor i (point u) ∧ F.anchorHop i ≠ F.anchorHop a}
  have hUOpen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨hu,i,hi,hHop⟩
    filter_upwards [hLocally u hu hi] with v hv
    obtain ⟨j,hj⟩ := hExist v hv.1
    exact ⟨hv.1,j,hj,(hv.2 j hj).trans hHop⟩
  have hVOpen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨hu,i,hi,hHop⟩
    filter_upwards [hLocally u hu hi] with v hv
    obtain ⟨j,hj⟩ := hExist v hv.1
    exact ⟨hv.1,j,hj,fun he => hHop ((hv.2 j hj).symm.trans he)⟩
  have hDisjoint : Disjoint U V := Set.disjoint_left.mpr (by
    rintro u ⟨hu,i,hi,he⟩ ⟨_,j,hj,hne⟩
    exact hne ((hEqual u hu hj hi).trans he))
  have hCover : domain ⊆ U ∪ V := by
    intro u hu
    obtain ⟨j,hj⟩ := hExist u hu
    by_cases he : F.anchorHop j = F.anchorHop a
    · exact Or.inl ⟨hu,j,hj,he⟩
    · exact Or.inr ⟨hu,j,hj,he⟩
  have hStart : s ∈ U := ⟨hs,a,ha,rfl⟩
  rcases isPreconnected_Ioo.subset_or_subset hUOpen hVOpen hDisjoint hCover with hAll | hNone
  · obtain ⟨_,j,hj,he⟩ := hAll ht
    exact he.symm.trans (hEqual t ht hj hb)
  · exact (Set.disjoint_left.mp hDisjoint hStart (hNone hs)).elim

end

end ConvexLean.PolygonVisibility.ParentJournal
