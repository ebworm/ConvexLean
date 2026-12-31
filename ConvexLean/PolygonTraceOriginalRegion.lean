import ConvexLean.PolygonTraceOrientationSeed

/-! The oriented trace of a polygon fills its original closed region. -/

namespace ConvexLean.PolygonVisibility.PolygonWinding

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem closed_region_constant_on {A U : Set Point} (hClosed : IsClosed A)
    (hConn : IsPreconnected U) (hOff : U ⊆ (frontier A)ᶜ)
    {x y : Point} (hx : x ∈ U) (hy : y ∈ U) : x ∈ A ↔ y ∈ A := by
  have hCover : U ⊆ interior A ∪ Aᶜ := by
    intro z hz
    by_cases hIn : z ∈ A
    · exact Or.inl ((mem_interior_iff_notMem_frontier hIn).mpr (hOff hz))
    · exact Or.inr hIn
  have hDisjoint : Disjoint (interior A) Aᶜ := Set.disjoint_left.mpr fun _ h h' => h' (interior_subset h)
  rcases hConn.subset_or_subset isOpen_interior hClosed.isOpen_compl hDisjoint hCover with h | h
  · exact ⟨fun _ => interior_subset (h hy),fun _ => interior_subset (h hx)⟩
  · exact ⟨fun he => (h hx he).elim,fun he => (h hy he).elim⟩

theorem Trace.support_eq_polygon_frontier (S : PolygonSides P R) (K : Trace n)
    (hEdges : K.edges = S.sides) : K.support P = frontier R := by
  ext z
  constructor
  · rintro ⟨e,he,hz⟩
    exact S.onFrontier e (hEdges ▸ he) hz
  · intro hz
    obtain ⟨e,he,hSeg⟩ := S.cover z hz
    exact ⟨e,hEdges.symm ▸ he,hSeg⟩

theorem Trace.isolated_of_polygon (S : PolygonSides P R) (K : Trace n)
    (hGP : Projection.GeneralPosition P) (hEdges : K.edges ⊆ S.sides) : K.Isolated P := by
  intro e he x hx f hf hNe hx'
  exact hNe (S.uniqueSide f (hEdges hf) e (hEdges he) x
    (VisibilityTest.openSegment_nonvertex hGP (K.distinct e he) hx) hx'
    (openSegment_subset_segment ℝ _ _ hx))

theorem Trace.filled_subset_of_support (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1)
    (hIn : K.support P ⊆ R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ i, z.1 < (P.pt i).1) : K.filled P ⊆ R := by
  rintro z (h | h)
  · exact hIn h
  · by_contra hOff
    exact h (K.winding_zero_exterior hX hIn hExterior hFar hOff)

theorem Trace.filled_eq_polygon (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (K : Trace n) (hX : Function.Injective fun i => (P.pt i).1)
    (hEdges : K.edges = S.sides) (hOriented : K.Oriented P)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ z ∉ R, ∀ i, z.1 < (P.pt i).1) : K.filled P = R := by
  have hSupport := K.support_eq_polygon_frontier S hEdges
  have hIn : K.support P ⊆ R := by rw [hSupport,S.closed.frontier_eq]; exact Set.sdiff_subset
  apply Set.Subset.antisymm (K.filled_subset_of_support hX hIn hExterior hFar)
  intro x hx
  by_contra hNot
  have hxOff : x ∉ K.support P := fun h => hNot (Or.inl h)
  have hxInt := (mem_interior_iff_notMem_frontier hx).mpr (hSupport ▸ hxOff)
  have hNear := Filter.inter_mem (isOpen_interior.mem_nhds hxInt)
    ((K.filled_closed hX).isOpen_compl.mem_nhds hNot)
  obtain ⟨y,⟨hyInt,hyOut⟩,hGeneric⟩ := generic_abscissa_near (P := P) x hNear
  have hy : y ∈ R := interior_subset hyInt
  have hyOff : y ∉ K.support P := fun h => hyOut (Or.inl h)
  have hStay {J : Set ℝ} (hJ : Convex ℝ J) (hFrom : y.2 ∈ J)
      (hClear : ∀ s ∈ J, (y.1,s) ∉ K.support P) {t : ℝ} (ht : t ∈ J) : (y.1,t) ∈ R := by
    apply (closed_region_constant_on S.closed (vertical_fiber_preconnected y.1 hJ)
      ?_ (show y ∈ _ from ⟨y.2,hFrom,rfl⟩) (show (y.1,t) ∈ _ from ⟨t,ht,rfl⟩)).mp hy
    rintro _ ⟨s,hs,rfl⟩
    rw [← hSupport]
    exact hClear s hs
  rcases K.verticalContact hX hyOff with hClear | ⟨w,hWOn,hWX,hWY,hClear⟩
  · obtain ⟨b,hBound⟩ := (hCompact.image continuous_snd).bddAbove
    let t := max y.2 (b+1)
    have hT : t ∈ Set.Ici y.2 := Set.mem_Ici.mpr (le_max_left _ _)
    have hTop := hStay (convex_Ici y.2) (Set.mem_Ici.mpr le_rfl) hClear hT
    have hLe : t ≤ b := hBound (show t ∈ Prod.snd '' R from ⟨(y.1,t),hTop,rfl⟩)
    have hMax : b+1 ≤ t := le_max_right _ _
    linarith
  · obtain ⟨e,he,hSeg⟩ := hWOn
    have hEnds (i : Fin n) : w ≠ P.pt i := fun h => hGeneric i (hWX.symm.trans (congrArg Prod.fst h))
    have hwOpen := mem_openSegment_of_ne_left_right (hEnds e.1).symm (hEnds e.2).symm hSeg
    obtain ⟨r,hr,hSides⟩ := hLeft e (hEdges ▸ he) w hwOpen
    obtain ⟨s,hs,hGerm⟩ := hOriented e he w hwOpen
    let d := min r (min s (w.2-y.2))/2
    have hMin := lt_min hr (lt_min hs (sub_pos.mpr hWY))
    have hd : 0 < d := half_pos hMin
    have hSmall := half_lt_self hMin
    have hR : d < r := hSmall.trans_le (min_le_left _ _)
    have hS : d < s := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hShort : d < w.2-y.2 := hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let v : Point := (w.1,w.2-d)
    have hVInt : v.2 ∈ Set.Ico y.2 w.2 := ⟨by dsimp [v]; linarith,by dsimp [v]; linarith⟩
    have hFrom : y.2 ∈ Set.Ico y.2 w.2 := ⟨le_rfl,hWY⟩
    have hV : (y.1,v.2) = v := Prod.ext hWX.symm rfl
    have hvIn : v ∈ R := hV ▸ hStay (convex_Ico y.2 w.2) hFrom hClear hVInt
    have hvWind := K.winding_vertical_interval hX (convex_Ico y.2 w.2) hClear hFrom hVInt
    rw [hV] at hvWind
    have hOrient : orient (P.pt e.1) (P.pt e.2) v ≠ 0 := by
      rw [orient_vertical_move (segment_collinear hSeg) (show v.1 = w.1 from rfl)]
      exact mul_ne_zero (sub_ne_zero.mpr fun hf => K.distinct e he (hX hf.symm))
        (sub_ne_zero.mpr (ne_of_lt hVInt.2))
    rcases lt_or_gt_of_ne hOrient with hNeg | hPos
    · exact (hSides v (point_below_in_ball w hd hR)).2 hNeg hvIn
    · have hNegOne := (hGerm v (point_below_in_ball w hd hS)).1 hPos
      exact hyOut (Or.inr fun hZero => (show (-1 : ℤ) ≠ 0 by decide) (hNegOne.symm.trans (hvWind.symm.trans hZero)))

end

end ConvexLean.PolygonVisibility.PolygonWinding
