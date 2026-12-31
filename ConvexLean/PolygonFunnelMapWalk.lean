import ConvexLean.PolygonFunnelMapAnchor
import ConvexLean.PolygonGeodesicUnique

/-! A query point can be included in the alphabet of a shortest walk
without including it in the polygon's actual vertex set. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

noncomputable section

variable {n m : ℕ} {P : Input n} {Q : Input m} {R : Set Point}

theorem extended_vertexWalk_of_minimum_travel (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hVertices : Set.range P.pt ⊆ Set.range Q.pt)
    {a b : Fin m} {time : ℝ} {f : ℝ → Point} (h : Travel R (Q.pt a) (Q.pt b) time f)
    (hOpt : ∀ U g, Travel R (Q.pt a) (Q.pt b) U g → time ≤ U) :
    ∃ path, VertexWalk Q R a b path ∧ walkDistance Q a path = time := by
  classical
  let hits : Set ℝ := {s | s ∈ Set.Icc 0 time ∧ f s ∈ Set.range Q.pt}
  have hImage : f '' hits ⊆ Set.range Q.pt := by
    rintro _ ⟨s,hs,rfl⟩
    exact hs.2
  have hFinite : hits.Finite := ((Set.finite_range Q.pt).subset hImage).of_finite_image
    (h.injectiveOn_time hOpt |>.mono (fun _ hs => hs.1))
  let bends (s t : ℝ) := hFinite.toFinset.filter fun u => u ∈ Set.Ioo s t
  have hMem (s t u : ℝ) : u ∈ bends s t ↔ u ∈ hits ∧ u ∈ Set.Ioo s t := by simp [bends]
  have hSmaller (s t u v w : ℝ) (hs : s ≤ u) (ht : v ≤ t) (hw : w ∈ bends s t)
      (hMissed : w ∉ Set.Ioo u v) : (bends u v).card < (bends s t).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hB,hx⟩ := (hMem u v x).mp hx
      exact (hMem s t x).mpr ⟨hB,hs.trans_lt hx.1,hx.2.trans_le ht⟩
    · intro he
      exact hMissed ((hMem u v w).mp (he.symm ▸ hw)).2
  have hSubpath (k : ℕ) : ∀ {s t : ℝ} {p q : Fin m}, (bends s t).card = k →
      0 ≤ s → s ≤ t → t ≤ time → f s = Q.pt p → f t = Q.pt q →
      ∃ path, VertexWalk Q R p q path ∧ walkDistance Q p path = t-s := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro s t p q hK hs hst ht hP hQ
      rcases lt_or_eq_of_le hst with hLt | rfl
      · by_cases hBend : ∃ u ∈ Set.Ioo s t, f u ∈ Set.range Q.pt
        · obtain ⟨u,hu,v,hv⟩ := hBend
          have hU : u ∈ bends s t :=
            (hMem s t u).mpr ⟨⟨⟨hs.trans hu.1.le,hu.2.le.trans ht⟩,v,hv⟩,hu⟩
          have hL : (bends s u).card < k := hK ▸ hSmaller s t s u u le_rfl hu.2.le hU (by simp)
          have hR : (bends u t).card < k := hK ▸ hSmaller s t u t u hu.1.le le_rfl hU (by simp)
          obtain ⟨front,hFront,hFrontLen⟩ := ih _ hL rfl hs hu.1.le (hu.2.le.trans ht) hP hv.symm
          obtain ⟨tail,hTail,hTailLen⟩ := ih _ hR rfl (hs.trans hu.1.le) hu.2.le ht hv.symm hQ
          refine ⟨front ++ tail,hFront.append hTail,?_⟩
          rw [walkDistance_append hFront,hFrontLen,hTailLen]
          ring
        · have hNoVertex (u : ℝ) (hu : u ∈ Set.Ioo s t) (v : Fin n) : f u ≠ P.pt v := by
            intro he
            exact hBend ⟨u,hu,hVertices ⟨v,he.symm⟩⟩
          have hSee := travel_visible_between_bends S hLeft h hOpt hs hLt ht hNoVertex
          have hLen := h.distance_eq_duration_of_visible hOpt hs hLt.le ht hSee
          rw [hP,hQ] at hSee hLen
          exact ⟨[q],.cons hSee (.nil _),by simpa [walkDistance] using hLen⟩
      · have he : p = q := Q.distinct (hP.symm.trans hQ)
        subst q
        exact ⟨[],.nil _,by simp [walkDistance]⟩
  obtain ⟨path,hWalk,hLen⟩ := hSubpath _ rfl le_rfl h.time_nonneg le_rfl h.starts h.arrivesAt
  exact ⟨path,hWalk,by simpa using hLen⟩

def MinimizesPointWalk (Q : Input m) (R : Set Point) (a b : Fin m) (path : List (Fin m)) : Prop :=
  ∀ points, PointWalk R (Q.pt a) (Q.pt b) points →
    walkDistance Q a path ≤ pointWalkDistance (Q.pt a) points

theorem extended_minimum_is_point_minimum (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hVertices : Set.range P.pt ⊆ Set.range Q.pt)
    {a b : Fin m} {path : List (Fin m)} (ha : Q.pt a ∈ R) (hMin : MinimizesWalk Q R a b path) :
    MinimizesPointWalk Q R a b path := by
  intro points hWalk
  obtain ⟨g,hG⟩ := travel_of_pointWalk hWalk ha
  obtain ⟨time,f,hF,hOpt⟩ := travel_exists_minimum hCompact hG
  obtain ⟨vertices,hPath,hDist⟩ := extended_vertexWalk_of_minimum_travel S hLeft hVertices hF hOpt
  exact ((hMin vertices hPath).trans_eq hDist).trans (hOpt _ _ hG)

/-- Additional points may occur in a path alphabet without changing the
closed polygon whose local shortcuts certify uniqueness. -/
theorem extended_simple_geodesics_unique (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hVertices : Set.range P.pt ⊆ Set.range Q.pt)
    (hIn : ∀ v, Q.pt v ∈ R) (hGP : Projection.GeneralPosition Q) : SimpleGeodesicsUnique Q R := by
  intro s t xs ys hX hY hNX hNY hMX hMY
  by_contra hDifferent
  obtain ⟨fork⟩ := geodesicFork_exists_of_two_minimizers hX hY hNX hNY hMX hMY hDifferent
  have hOptFirst := extended_minimum_is_point_minimum S hLeft hCompact hVertices
    (hIn fork.start) fork.first_minimum
  have hOptSecond := extended_minimum_is_point_minimum S hLeft hCompact hVertices
    (hIn fork.start) fork.second_minimum
  apply fork.no_fork_of_corner_optimality hCompact hOutside hGP hIn
  · intro a v b u w hTrip hTurn hu hw hSee
    obtain ⟨points,hWalk,hShort⟩ := shorter_pointWalk_of_corner_shortcut fork.first_walk hTrip hTurn hu hw hSee
    exact (not_lt_of_ge (hOptFirst points hWalk)) hShort
  · intro a v b u w hTrip hTurn hu hw hSee
    obtain ⟨points,hWalk,hShort⟩ := shorter_pointWalk_of_corner_shortcut fork.second_walk hTrip hTurn hu hw hSee
    exact (not_lt_of_ge (hOptSecond points hWalk)) hShort

end

end ConvexLean.PolygonVisibility.ParentJournal
