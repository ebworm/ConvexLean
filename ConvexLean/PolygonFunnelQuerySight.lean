import ConvexLean.PolygonFunnelRayCorner

/-! A chord from an original vertex to a moving boundary point is
visible if it enters the polygon and has no proper side crossing. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem same_nonvertical_line {p q x y : Point} (hX : q.1 ≠ p.1)
    (hx : orient p q x = 0) (hy : orient p q y = 0) : orient x y p = 0 := by
  have hProd : (q.1-p.1)*orient x y p = 0 := by
    unfold orient at hx hy ⊢
    linear_combination (x.1-p.1)*hy-(y.1-p.1)*hx
  exact (mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr hX)

/-- Genericity for the moving chord excludes original vertices from
its open segment and excludes collinearity with any polygon side. -/
theorem visible_query_of_no_crossing (S : PolygonSides P R)
    (hX : Function.Injective fun w => (P.pt w).1) {v : Fin n} {y : Point} (hY : y ∈ R)
    (hGeneric : ∀ w, w ≠ v → orient (P.pt v) y (P.pt w) ≠ 0)
    (hEntry : ∃ z ∈ openSegment ℝ (P.pt v) y, z ∈ R)
    (hClear : ∀ e ∈ S.sides, ¬ VisibilityTest.Crosses (P.pt v) y (P.pt e.1) (P.pt e.2)) :
    Sees R (P.pt v) y := by
  obtain ⟨z,hZ,hZR⟩ := hEntry
  have hFrontSubset : frontier R ⊆ R := by
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hNo (w : Point) (hw : w ∈ openSegment ℝ (P.pt v) y) : w ∉ frontier R := by
    intro hFront
    obtain ⟨e,he,hEdge⟩ := S.cover w hFront
    have hNe := S.distinctEndpoints e he
    have hOriginal (u : Fin n) : w ≠ P.pt u := by
      intro hEq
      by_cases hU : u = v
      · subst u
        have hDifferent : P.pt v ≠ y := by
          intro hSame
          have hOther : ∃ u, u ≠ v := by
            by_cases hFirst : e.1 = v
            · exact ⟨e.2,fun h => hNe (hFirst.trans h.symm)⟩
            · exact ⟨e.1,hFirst⟩
          obtain ⟨u,hu⟩ := hOther
          exact hGeneric u hu (by rw [← hSame]; simp [orient])
        exact hDifferent (left_mem_openSegment_iff.mp (hEq ▸ hw))
      · have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hw)
        exact hGeneric u hU (hEq ▸ hLine)
    have hEdgeOpen := mem_openSegment_of_ne_left_right (hOriginal e.1).symm (hOriginal e.2).symm hEdge
    have hOff : ¬ (orient (P.pt v) y (P.pt e.1) = 0 ∧ orient (P.pt v) y (P.pt e.2) = 0) := by
      rintro ⟨hFirst,hLast⟩
      exact hNe ((not_not.mp (fun h => hGeneric e.1 h hFirst)).trans
        (not_not.mp (fun h => hGeneric e.2 h hLast)).symm)
    have hOff' : ¬ (orient (P.pt e.1) (P.pt e.2) (P.pt v) = 0 ∧ orient (P.pt e.1) (P.pt e.2) y = 0) := by
      rintro ⟨hFirst,hLast⟩
      have hX' : (P.pt e.2).1 ≠ (P.pt e.1).1 := fun heq => hNe (hX heq).symm
      apply hOff
      refine ⟨same_nonvertical_line hX' hFirst hLast,same_nonvertical_line hX'.symm ?_ ?_⟩
      · rw [orient_swap (P.pt e.2) (P.pt e.1),hFirst,neg_zero]
      · rw [orient_swap (P.pt e.2) (P.pt e.1),hLast,neg_zero]
    exact hClear e he (VisibilityTest.crosses_of_intersection hw hEdgeOpen hOff hOff')
  have hZI : z ∈ interior R := (mem_interior_iff_notMem_frontier hZR).mpr (hNo z hZ)
  intro w hw
  by_contra hOutside
  have hWV : w ≠ P.pt v := fun he => hOutside (he.symm ▸ hFrontSubset (S.vertices v))
  have hWY : w ≠ y := fun he => hOutside (he.symm ▸ hY)
  have hWO := mem_openSegment_of_ne_left_right hWV.symm hWY.symm hw
  obtain ⟨u,hu,hU⟩ := segment_meets_frontier S.closed hZI (fun he => hOutside (interior_subset he))
  have huOpen := (convex_openSegment (𝕜 := ℝ) _ _).segment_subset hZ hWO hu
  exact hNo u huOpen hU

/-- A proper side crossing of a visible query chord is impossible. -/
theorem visible_query_no_crossing (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    {v : Fin n} {y : Point} (hVis : Sees R (P.pt v) y) {e : Fin n × Fin n} (he : e ∈ S.sides) :
    ¬ VisibilityTest.Crosses (P.pt v) y (P.pt e.1) (P.pt e.2) := by
  intro h
  obtain ⟨z,hz,hzSide⟩ := h.intersection
  have hZ := openSegment_subset_segment ℝ _ _ hz
  have hSide := openSegment_subset_segment ℝ _ _ hzSide
  obtain ⟨ε,hε,hLine⟩ := S.localLine he
    (VisibilityTest.openSegment_nonvertex hGP (S.distinctEndpoints e he) hzSide) hSide
  rcases mul_neg_iff.mp h.2 with ⟨hV,hY⟩ | ⟨hV,hY⟩
  · exact visible_no_transverse_contact S.closed hε (S.onFrontier e he hSide) (segment_collinear hSide)
      hZ hLine hVis hV hY
  · rw [segment_symm] at hZ
    rw [Sees,segment_symm] at hVis
    exact visible_no_transverse_contact S.closed hε (S.onFrontier e he hSide) (segment_collinear hSide)
      hZ hLine hVis hY hV

end

end ConvexLean.PolygonVisibility.ParentJournal
