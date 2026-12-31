import ConvexLean.PolygonCrosscutGeometry

/-! A leftmost corner supplies an interior diagonal unless its two
neighbors already close the boundary triangle. -/
namespace ConvexLean.PolygonVisibility

open Projection (GeneralPosition triangle mem_interior_triangle_iff)
open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem PolygonSides.outside_left_of_vertices (S : PolygonSides P R) (hCompact : IsCompact R)
    {z : Point} (hz : ∀ v, z.1 < (P.pt v).1) : z ∉ R := by
  have hNoFrontier (w : Point) (hw : ∀ v, w.1 < (P.pt v).1) : w ∉ frontier R := by
    intro hFrontier
    obtain ⟨⟨a, b⟩, _, hSeg⟩ := S.cover w hFrontier
    obtain ⟨t, u, ht, hu, hSum, hPoint⟩ := hSeg
    have hX : t * (P.pt a).1 + u * (P.pt b).1 = w.1 := congrArg Prod.fst hPoint
    by_cases hPos : 0 < t
    · have hA := mul_lt_mul_of_pos_left (hw a) hPos
      have hB := mul_le_mul_of_nonneg_left (hw b).le hu
      linarith [congrArg (fun x => x * w.1) hSum]
    · have hPos' : 0 < u := by linarith
      have hA := mul_le_mul_of_nonneg_left (hw a).le ht
      have hB := mul_lt_mul_of_pos_left (hw b) hPos'
      linarith [congrArg (fun x => x * w.1) hSum]
  intro hZ
  obtain ⟨outside, hOutside, hLeft⟩ := S.farLeft_of_compact hCompact
  have hIn : z ∈ interior R := (mem_interior_iff_notMem_frontier hZ).mpr (hNoFrontier z hz)
  obtain ⟨w, hw, hFrontier⟩ := segment_meets_frontier S.closed hIn (fun h => hOutside (interior_subset h))
  apply hNoFrontier w _ hFrontier
  intro v
  obtain ⟨t, u, ht, hu, hSum, hPoint⟩ := hw
  have hX : t * z.1 + u * outside.1 = w.1 := congrArg Prod.fst hPoint
  by_cases hPos : 0 < t
  · have hL := mul_lt_mul_of_pos_left (hz v) hPos
    have hR := mul_le_mul_of_nonneg_left (hLeft v).le hu
    linarith [congrArg (fun x => x * (P.pt v).1) hSum]
  · have hPos' : 0 < u := by linarith
    have hL := mul_le_mul_of_nonneg_left (hz v).le ht
    have hR := mul_lt_mul_of_pos_left (hLeft v) hPos'
    linarith [congrArg (fun x => x * (P.pt v).1) hSum]

theorem PolygonSides.CyclicBoundary.leftmost_turn (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) (hCompact : IsCompact R) (p : Fin n)
    (hMin : ∀ v ≠ p, (P.pt p).1 < (P.pt v).1) :
    0 < orient (P.pt (B.next.symm p)) (P.pt p) (P.pt (B.next p)) := by
  let a := P.pt (B.next.symm p)
  let v := P.pt p
  let b := P.pt (B.next p)
  obtain ⟨r, hr, hNear⟩ := S.vertex_filled_ball hLeft hGP (B.incoming p) (B.outgoing p) (B.distinctNeighbors p) (B.incident p)
  have hA : v.1 < a.1 := hMin _ (S.distinctEndpoints _ (B.incoming p))
  by_contra! hTurn
  let west := v + (v - a)
  have hWest : west.1 < v.1 := by change v.1 + (v.1 - a.1) < v.1; linarith
  have hLine : orient a v west = 0 := by
    change (v.1 - a.1) * (v.2 + (v.2 - a.2) - a.2) - (v.2 - a.2) * (v.1 + (v.1 - a.1) - a.1) = 0
    ring
  have hClosure : v ∈ closure (openSegment ℝ v west) := segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨z, hBall, hSeg⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds v hr)
  obtain ⟨s, t, _, ht, hSum, rfl⟩ := hSeg
  have hZ : (s • v + t • west).1 < v.1 := by
    change s * v.1 + t * west.1 < v.1
    linarith [mul_lt_mul_of_pos_left hWest ht, congrArg (fun x => x * v.1) hSum]
  have hZLine : orient a v (s • v + t • west) = 0 := by
    rw [orientation_combination _ _ _ _ hSum, hLine]
    simp [orient, mul_comm]
  have hIn := (hNear _ hBall).mpr (by
    rw [ite_eq_right (not_lt_of_ge hTurn)]
    exact Or.inl hZLine.ge)
  apply S.outside_left_of_vertices hCompact _ hIn
  intro j
  by_cases he : j = p
  · simpa [he, v] using hZ
  · exact hZ.trans (hMin j he)

theorem PolygonSides.CyclicBoundary.corner_ray_enters (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) (p : Fin n)
    (hTurn : 0 < orient (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p)))
    (z : Point) (hz : z ∈ interior (triangle (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p)))) :
    ∃ y ∈ segment ℝ (P.pt p) z, y ∈ interior R := by
  let p₀ := P.pt p
  let a := P.pt (B.next p)
  let b := P.pt (B.next.symm p)
  have hTurn' : 0 < orient b p₀ a := by rwa [orient_cycle]
  obtain ⟨r, hr, hNear⟩ := S.vertex_filled_ball hLeft hGP (B.incoming p) (B.outgoing p) (B.distinctNeighbors p) (B.incident p)
  let U := Metric.ball p₀ r ∩ {x | 0 < orient b p₀ x} ∩ {x | 0 < orient p₀ a x}
  have hOpen : IsOpen U := by
    have hFirst : Continuous (orient b p₀) := by unfold orient; fun_prop
    have hSecond : Continuous (orient p₀ a) := by unfold orient; fun_prop
    exact (Metric.isOpen_ball.inter (isOpen_lt continuous_const hFirst)).inter (isOpen_lt continuous_const hSecond)
  have hSub : U ⊆ R := by
    rintro w ⟨⟨hBall, hb⟩, ha⟩
    exact (hNear w hBall).mpr (by rw [ite_eq_left hTurn']; exact ⟨hb.le, ha.le⟩)
  have hClosure : p₀ ∈ closure (openSegment ℝ p₀ z) := segment_subset_closure_openSegment (left_mem_segment ℝ _ _)
  obtain ⟨y, hyBall, hySeg⟩ := mem_closure_iff_nhds.mp hClosure _ (Metric.ball_mem_nhds p₀ hr)
  obtain ⟨hA, _, hB⟩ := (mem_interior_triangle_iff hTurn).mp hz
  refine ⟨y, openSegment_subset_segment ℝ _ _ hySeg, hOpen.subset_interior_iff.mpr hSub ⟨⟨hyBall, ?_⟩, ?_⟩⟩
  · obtain ⟨s, t, _, ht, hSum, rfl⟩ := hySeg
    change 0 < orient b p₀ (s • p₀ + t • z)
    rw [orientation_combination _ _ _ _ hSum, show orient b p₀ p₀ = 0 by simp [orient, mul_comm], mul_zero, zero_add]
    exact mul_pos ht hB
  · obtain ⟨s, t, _, ht, hSum, rfl⟩ := hySeg
    change 0 < orient p₀ a (s • p₀ + t • z)
    rw [orientation_combination _ _ _ _ hSum, show orient p₀ a p₀ = 0 by simp [orient], mul_zero, zero_add]
    exact mul_pos ht hA

theorem PolygonSides.CyclicBoundary.corner_radialSafe (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) (p : Fin n) (hTurn : 0 < orient (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p))) :
    RadialSafe P R p (B.next p) (B.next.symm p) := by
  have hFront : frontier R ⊆ R := by
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hOut : Sees R (P.pt p) (P.pt (B.next p)) :=
    (S.onFrontier _ (B.outgoing p)).trans hFront
  have hIn : Sees R (P.pt p) (P.pt (B.next.symm p)) := by
    rw [Sees, segment_symm]
    exact (S.onFrontier _ (B.incoming p)).trans hFront
  exact (S.toEmbeddedBoundary hGP).radialSafe hGP hTurn hOut hIn (B.corner_ray_enters hLeft hGP p hTurn)

theorem PolygonSides.CyclicBoundary.corner_triangle_of_clear (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) (p : Fin n) (hTurn : 0 < orient (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p)))
    (hClear : ∀ i, P.pt i ∉ interior (triangle (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p)))) :
    triangle (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p)) ⊆ R := by
  let a := P.pt (B.next p)
  let b := P.pt (B.next.symm p)
  let p₀ := P.pt p
  let T := triangle p₀ a b
  have hConv : Convex ℝ T := convex_convexHull _ _
  let z : Point := (1 / 3 : ℝ) • (p₀ + a + b)
  have hCentroid (x y : Point) : orient x y z = (orient x y p₀ + orient x y a + orient x y b) / 3 := by
    change (y.1 - x.1) * ((1/3 : ℝ) * (p₀.2 + a.2 + b.2) - x.2) -
      (y.2 - x.2) * ((1/3 : ℝ) * (p₀.1 + a.1 + b.1) - x.1) = _
    unfold orient
    ring
  have hZ : z ∈ interior T := by
    apply (mem_interior_triangle_iff hTurn).mpr
    refine ⟨?_, ?_, ?_⟩
    · change 0 < orient p₀ a z
      rw [hCentroid, show orient p₀ a p₀ = 0 by simp [orient], show orient p₀ a a = 0 by simp [orient, mul_comm], zero_add, zero_add]
      exact div_pos hTurn (by norm_num)
    · change 0 < orient a b z
      rw [hCentroid, show orient a b a = 0 by simp [orient], show orient a b b = 0 by simp [orient, mul_comm], add_zero, add_zero]
      exact div_pos (orient_cycle p₀ a b ▸ hTurn) (by norm_num)
    · change 0 < orient b p₀ z
      rw [hCentroid, show orient b p₀ p₀ = 0 by simp [orient, mul_comm], show orient b p₀ b = 0 by simp [orient], zero_add, add_zero]
      exact div_pos (by rwa [orient_cycle]) (by norm_num)
  have hSafe := B.corner_radialSafe hLeft hGP p hTurn
  have hNo (w : Point) (hw : w ∈ interior T) : w ∉ frontier R := by
    intro hFront
    obtain ⟨i, hi, _⟩ := boundary_vertex_descends S.toBoundaryModel hSafe hTurn hw hFront
    exact hClear i hi
  have hInside : z ∈ R := by
    obtain ⟨y, hy, hyIn⟩ := hSafe.near z hZ
    by_contra hOut
    obtain ⟨w, hw, hFront⟩ := segment_meets_frontier S.closed hyIn (fun h => hOut (interior_subset h))
    have hYne : y ≠ p₀ := fun he => (mem_frontier_iff_notMem_interior (interior_subset hyIn)).mp (he.symm ▸ S.vertices p) hyIn
    obtain ⟨s, t, hs, ht, hSum, hY⟩ := hy
    have ht' : 0 < t := by
      by_contra! h
      have ht0 : t = 0 := le_antisymm h ht
      have hs1 : s = 1 := by linarith
      exact hYne (by simpa [ht0, hs1] using hY.symm)
    have hyT : y ∈ interior T := by
      obtain ⟨hA, hB, hC⟩ := (mem_interior_triangle_iff hTurn).mp hZ
      rw [← hY]
      refine (mem_interior_triangle_iff hTurn).mpr ⟨?_, ?_, ?_⟩
      · rw [orientation_combination _ _ _ _ hSum, show orient p₀ a p₀ = 0 by simp [orient], mul_zero, zero_add]
        exact mul_pos ht' hA
      · rw [orientation_combination _ _ _ _ hSum]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hs ((orient_cycle p₀ a b ▸ hTurn).le)) (mul_pos ht' hB)
      · rw [orientation_combination _ _ _ _ hSum, show orient b p₀ p₀ = 0 by simp [orient, mul_comm], mul_zero, zero_add]
        exact mul_pos ht' hC
    exact hNo w (hConv.interior.segment_subset hyT hZ hw) hFront
  have hIntSub : interior T ⊆ R := by
    have hCovered : interior T ⊆ interior R ∪ Rᶜ := by
      intro w hw
      by_cases hIn : w ∈ R
      · exact Or.inl ((mem_interior_iff_notMem_frontier hIn).mpr (hNo w hw))
      · exact Or.inr hIn
    have hDis : Disjoint (interior R) Rᶜ := Set.disjoint_left.mpr fun _ h h' => h' (interior_subset h)
    exact (hConv.interior.isPreconnected.subset_left_of_subset_union isOpen_interior S.closed.isOpen_compl
      hDis hCovered ⟨z, hZ, (mem_interior_iff_notMem_frontier hInside).mpr (hNo z hZ)⟩).trans interior_subset
  have hClosed := closure_minimal hIntSub S.closed
  rw [hConv.closure_interior_eq_closure_of_nonempty_interior ⟨z, hZ⟩] at hClosed
  exact subset_closure.trans hClosed

theorem PolygonSides.CyclicBoundary.corner_spoke_interior (B : S.CyclicBoundary) (hGP : GeneralPosition P)
    {p w : Fin n} (hTurn : 0 < orient (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p)))
    (hw : P.pt w ∈ interior (triangle (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p))))
    (hSee : Sees R (P.pt p) (P.pt w)) :
    p ≠ w ∧ (p, w) ∉ S.sides ∧ (w, p) ∉ S.sides ∧ openSegment ℝ (P.pt p) (P.pt w) ⊆ interior R := by
  obtain ⟨hFirst, _, hThird⟩ := (mem_interior_triangle_iff hTurn).mp hw
  have hwp : w ≠ p := by rintro rfl; simp [orient] at hFirst
  have hwa : w ≠ B.next p := by rintro rfl; simp [orient, mul_comm] at hFirst
  have hwb : w ≠ B.next.symm p := by rintro rfl; simp [orient, mul_comm] at hThird
  have hForward : (p, w) ∉ S.sides := by
    intro h
    rcases B.incident p (p, w) h (Or.inl rfl) with he | he
    · exact S.distinctEndpoints _ (B.incoming p) (Prod.mk.inj he).1.symm
    · exact hwa (Prod.mk.inj he).2
  have hBackward : (w, p) ∉ S.sides := by
    intro h
    rcases B.incident p (w, p) h (Or.inr rfl) with he | he
    · exact hwb (Prod.mk.inj he).1
    · exact S.distinctEndpoints _ (B.outgoing p) (Prod.mk.inj he).2
  exact ⟨hwp.symm, hForward, hBackward, PolygonWinding.diagonal_open_interior S hGP hwp.symm hSee hForward hBackward⟩

theorem PolygonSides.CyclicBoundary.corner_base_interior (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) (p : Fin n)
    (hTurn : 0 < orient (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p)))
    (hCycle : B.next (B.next p) ≠ B.next.symm p)
    (hEmpty : ∀ i, P.pt i ∉ interior (triangle (P.pt p) (P.pt (B.next p)) (P.pt (B.next.symm p)))) :
    let a := B.next p
    let b := B.next.symm p
    a ≠ b ∧ (a, b) ∉ S.sides ∧ (b, a) ∉ S.sides ∧ openSegment ℝ (P.pt a) (P.pt b) ⊆ interior R := by
  intro a b
  let T := triangle (P.pt p) (P.pt a) (P.pt b)
  have hA : a ≠ p := (S.distinctEndpoints _ (B.outgoing p)).symm
  have hAB : a ≠ b := (B.distinctNeighbors p).symm
  have hT : T ⊆ R := B.corner_triangle_of_clear hLeft hGP p hTurn hEmpty
  have hSee : Sees R (P.pt a) (P.pt b) := by
    apply Set.Subset.trans _ hT
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
  have hForward : (a, b) ∉ S.sides := by
    intro h
    rcases B.incident a (a, b) h (Or.inl rfl) with he | he
    · exact hAB (Prod.mk.inj he).2.symm
    · exact hCycle (Prod.mk.inj he).2.symm
  have hBackward : (b, a) ∉ S.sides := by
    intro h
    rcases B.incident b (b, a) h (Or.inl rfl) with he | he
    · exact hAB (Prod.mk.inj he).2
    · exact hA ((Prod.mk.inj he).2.trans (B.next.apply_symm_apply p))
  exact ⟨hAB, hForward, hBackward, PolygonWinding.diagonal_open_interior S hGP hAB hSee hForward hBackward⟩

theorem PolygonSides.CyclicBoundary.leftmost_visible_diagonal (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : GeneralPosition P) (hCompact : IsCompact R) (p : Fin n)
    (hMin : ∀ v ≠ p, (P.pt p).1 < (P.pt v).1) (hCycle : B.next (B.next p) ≠ B.next.symm p) :
    ∃ u v : Fin n, u ≠ v ∧ (u, v) ∉ S.sides ∧ (v, u) ∉ S.sides ∧
      openSegment ℝ (P.pt u) (P.pt v) ⊆ interior R := by
  let a := B.next p
  let b := B.next.symm p
  let T := triangle (P.pt p) (P.pt a) (P.pt b)
  have hTurn : 0 < orient (P.pt p) (P.pt a) (P.pt b) := by
    rw [← orient_cycle (P.pt b) (P.pt p) (P.pt a)]
    exact B.leftmost_turn hLeft hGP hCompact p hMin
  by_cases hNonempty : ∃ v, P.pt v ∈ interior T
  · obtain ⟨v, hv⟩ := hNonempty
    obtain ⟨w, hw, hSee⟩ := visible_vertex_blocker S.toBoundaryModel (B.corner_radialSafe hLeft hGP p hTurn) hTurn
      ⟨P.pt v, hv, S.vertices v⟩
    exact ⟨p, w, B.corner_spoke_interior hGP hTurn hw hSee⟩
  · have hEmpty : ∀ i, P.pt i ∉ interior T := fun i hi => hNonempty ⟨i, hi⟩
    exact ⟨a, b, B.corner_base_interior hLeft hGP p hTurn hCycle hEmpty⟩

end
end ConvexLean.PolygonVisibility
