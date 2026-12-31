import ConvexLean.PolygonTriangulationRun

/-! A simple three-vertex loop is exactly its triangle, and the raw
base case exports that triangle in clockwise order. -/
namespace ConvexLean.PolygonVisibility

open ParentJournal (advance)
open Projection (GeneralPosition triangle mem_triangle_iff)
open scoped Topology

noncomputable section

private theorem compact_of_frontier_orientation {R : Set Point} (hCompact : IsCompact R) {a b c : Point}
    (hPos : 0 < orient a b c) (hFront : ∀ z ∈ frontier R, 0 ≤ orient a b z) : ∀ z ∈ R, 0 ≤ orient a b z := by
  intro z hz
  by_contra! hZ
  have hCont : Continuous (orient a b) := by unfold orient; fun_prop
  obtain ⟨w, hw, hMin⟩ := hCompact.exists_isMinOn ⟨z, hz⟩ hCont.continuousOn
  have hNeg := (hMin hz).trans_lt hZ
  have hwInt : w ∈ interior R :=
    (mem_interior_iff_notMem_frontier hw).mpr (fun h => hNeg.not_ge (hFront w h))
  let farther := w + (w - c)
  have hFar : orient a b farther = 2 * orient a b w - orient a b c := by
    change (b.1 - a.1) * (w.2 + (w.2 - c.2) - a.2) -
      (b.2 - a.2) * (w.1 + (w.1 - c.1) - a.1) = _
    unfold orient
    ring
  have hClos : w ∈ closure (openSegment ℝ w farther) := segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨u, hu, hSegment⟩ := mem_closure_iff_nhds.mp hClos _ (isOpen_interior.mem_nhds hwInt)
  have hLower := hMin (interior_subset hu)
  obtain ⟨s, t, _, ht, hSum, rfl⟩ := hSegment
  change orient a b w ≤ orient a b (s • w + t • farther) at hLower
  rw [orientation_combination _ _ _ _ hSum, hFar] at hLower
  linarith [mul_lt_mul_of_pos_left (hNeg.trans hPos) ht, congrArg (fun x => x * orient a b w) hSum]

private theorem cyclic_triangle_region (Q : Input 3) {R : Set Point} {S : PolygonSides Q R} (B : S.CyclicBoundary)
    (hOrder : (B.next : Fin 3 → Fin 3) = advance) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition Q) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hX : Function.Injective fun v => (Q.pt v).1) :
    0 < orient (Q.pt 0) (Q.pt 1) (Q.pt 2) ∧ R = triangle (Q.pt 0) (Q.pt 1) (Q.pt 2) := by
  have h01 : B.next 0 = 1 := congrFun hOrder 0
  have h12 : B.next 1 = 2 := congrFun hOrder 1
  have h20 : B.next 2 = 0 := congrFun hOrder 2
  have h10 : B.next.symm 1 = 0 := (B.next.symm_apply_eq).mpr h01.symm
  have h21 : B.next.symm 2 = 1 := (B.next.symm_apply_eq).mpr h12.symm
  have h02 : B.next.symm 0 = 2 := (B.next.symm_apply_eq).mpr h20.symm
  obtain ⟨p, _, hP⟩ := (Finset.univ : Finset (Fin 3)).exists_min_image (fun i => (Q.pt i).1) Finset.univ_nonempty
  have hMin (i : Fin 3) (hi : i ≠ p) : (Q.pt p).1 < (Q.pt i).1 :=
    (hP i (Finset.mem_univ _)).lt_of_ne (fun he => hi (hX he.symm))
  have hTurn := B.leftmost_turn hLeft hGP hCompact p hMin
  have hTurn' : 0 < orient (Q.pt 0) (Q.pt 1) (Q.pt 2) := by
    fin_cases p
    · change 0 < orient (Q.pt (B.next.symm 0)) (Q.pt 0) (Q.pt (B.next 0)) at hTurn
      rw [← orient_cycle (Q.pt 2) (Q.pt 0) (Q.pt 1)]
      simpa only [h02, h01] using hTurn
    · change 0 < orient (Q.pt (B.next.symm 1)) (Q.pt 1) (Q.pt (B.next 1)) at hTurn
      simpa only [h10, h12] using hTurn
    · change 0 < orient (Q.pt (B.next.symm 2)) (Q.pt 2) (Q.pt (B.next 2)) at hTurn
      rw [orient_cycle (Q.pt 0) (Q.pt 1) (Q.pt 2)]
      simpa only [h21, h20] using hTurn
  let T := triangle (Q.pt 0) (Q.pt 1) (Q.pt 2)
  have hTConv : Convex ℝ T := convex_convexHull _ _
  have hV (i : Fin 3) : Q.pt i ∈ T := by
    apply subset_convexHull ℝ _
    fin_cases i <;> simp
  have hBoundary (z : Point) (hz : z ∈ frontier R) : z ∈ T := by
    obtain ⟨⟨i, j⟩, _, hzSegment⟩ := S.cover z hz
    exact hTConv.segment_subset (hV i) (hV j) hzSegment
  have hIn : R ⊆ T := by
    intro z hz
    apply (mem_triangle_iff hTurn').mpr
    have h1 : 0 < orient (Q.pt 1) (Q.pt 2) (Q.pt 0) := orient_cycle _ _ _ ▸ hTurn'
    have h2 : 0 < orient (Q.pt 2) (Q.pt 0) (Q.pt 1) := orient_cycle _ _ _ ▸ h1
    refine ⟨compact_of_frontier_orientation hCompact hTurn' ?_ z hz,
      compact_of_frontier_orientation hCompact h1 ?_ z hz, compact_of_frontier_orientation hCompact h2 ?_ z hz⟩
    · exact fun w hw => ((mem_triangle_iff hTurn').mp (hBoundary w hw)).1
    · exact fun w hw => ((mem_triangle_iff hTurn').mp (hBoundary w hw)).2.1
    · exact fun w hw => ((mem_triangle_iff hTurn').mp (hBoundary w hw)).2.2
  have hFront : frontier R ⊆ R := by
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hSee (i : Fin 3) : Sees R (Q.pt i) (Q.pt (B.next i)) := (S.onFrontier _ (B.outgoing i)).trans hFront
  have hFar : ∃ w, w ∉ R ∧ w ∉ T := by
    obtain ⟨w, hw, hLess⟩ := S.farLeft_of_compact hCompact
    refine ⟨w, hw, ?_⟩
    have hHalf : T ⊆ {x | w.1 < x.1} := by
      refine convexHull_min ?_ (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear w.1)
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact hLess 0
      · exact hLess 1
      · exact hLess 2
    exact fun he => (lt_irrefl w.1) (hHalf he)
  have hOut := visible_triangle hTurn' hOutside hFar (h01 ▸ hSee 0) (h12 ▸ hSee 1) (h20 ▸ hSee 2)
  exact ⟨hTurn', Set.Subset.antisymm hIn hOut⟩

private theorem cyclic_three_region {k : ℕ} (h : k = 3) (Q : Input k) {R : Set Point} {S : PolygonSides Q R}
    (B : S.CyclicBoundary) (hOrder : (B.next : Fin k → Fin k) = advance) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition Q) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hX : Function.Injective fun v => (Q.pt v).1) :
    let v := fun i : Fin 3 => Q.pt (Fin.cast h.symm i)
    0 < orient (v 0) (v 1) (v 2) ∧ R = triangle (v 0) (v 1) (v 2) := by
  subst k
  exact cyclic_triangle_region Q B hOrder hLeft hGP hCompact hOutside hX

theorem PolygonLoop.base_certificate {n : ℕ} (L : PolygonLoop n) (P : Input n) (h : L.size = 3)
    {R : Set Point} {S : PolygonSides (L.localInput P) R} (B : S.CyclicBoundary)
    (hOrder : (B.next : Fin L.size → Fin L.size) = advance) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hX : Function.Injective fun v => (P.pt v).1) : LoopRegionCertificate P L R := by
  let v := fun i : Fin 3 => P.pt (L.index.get (Fin.cast h.symm i))
  obtain ⟨hTurn, hRegion⟩ := cyclic_three_region h (L.localInput P) B hOrder hLeft (L.localInput_general P hGP)
    hCompact hOutside (hX.comp L.index_injective)
  have hActual (i : Fin 3) : P.pt ((L.baseTriangle h).get i) = v (if i = 0 then 0 else if i = 1 then 2 else 1) := by
    change P.pt ((Vector.ofFn fun i : Fin 3 => L.index.get (Fin.cast h.symm (if i = 0 then 0 else if i = 1 then 2 else 1)))[i.val]) = _
    rw [Vector.getElem_ofFn]
  have hCw : (L.baseTriangle h).clockwise P := by
    unfold BoundaryTriangle.clockwise
    rw [hActual, hActual, hActual]
    change orient (v 0) (v 2) (v 1) < 0
    have hSwap : orient (v 0) (v 2) (v 1) = -orient (v 0) (v 1) (v 2) := by unfold orient; ring
    rw [hSwap]
    exact neg_lt_zero.mpr hTurn
  have hFill : (L.baseTriangle h).region P = R := by
    unfold BoundaryTriangle.region
    rw [hActual, hActual, hActual]
    change triangle (v 0) (v 2) (v 1) = R
    change R = triangle (v 0) (v 1) (v 2) at hRegion
    rw [hRegion]
    unfold triangle
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  exact hFill ▸ LoopRegionCertificate.triangle h hCw

end
end ConvexLean.PolygonVisibility
