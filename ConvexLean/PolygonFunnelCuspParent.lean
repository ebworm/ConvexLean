import ConvexLean.PolygonFunnelCuspSight

/-! If the actual parent is the cusp, its chord cannot enter either arm
cap before crossing the portal. This supplies necessity of the cusp test. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List Topology
open PathRepresentation (Walk)
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root p q t : Fin n}

theorem RootPaths.tree_edge_from_last_parent (F : RootPaths P R root) {a b : Fin n}
    (hParent : F.paths b = F.paths a ++ [b]) : F.TreeEdge a b := by
  have hLast {x y : Fin n} {xs : List (Fin n)} (h : VertexWalk P R x y xs) :
      (x :: xs).getLast? = some y := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih
  obtain ⟨pre,hPre⟩ := List.getLast?_eq_some_iff.mp (hLast (F.feasible a))
  refine ⟨b,Or.inl ?_⟩
  rw [hParent,← List.cons_append,hPre,List.append_assoc]
  exact List.infix_append_right

private theorem tree_chord_clear_of_cap_edge {F : RootPaths P R root} (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (cap : Trace n) {c t : Fin n} (hCT : c ≠ t) (hChord : F.TreeEdge c t)
    (hTargetOff : P.pt t ∉ cap.support P) {e : Fin n × Fin n} (he : e ∈ cap.edges)
    (hTree : F.TreeEdge e.1 e.2) {w : Point} (hw : w ∈ openSegment ℝ (P.pt c) (P.pt t)) :
    w ∉ segment ℝ (P.pt e.1) (P.pt e.2) := by
  intro hOn
  have hA : e.1 ≠ t := fun h => hTargetOff ⟨e,he,by rw [← h]; exact left_mem_segment ℝ _ _⟩
  have hB : e.2 ≠ t := fun h => hTargetOff ⟨e,he,by rw [← h]; exact right_mem_segment ℝ _ _⟩
  have hNotCollinear : ¬ (orient (P.pt c) (P.pt t) (P.pt e.1) = 0 ∧
      orient (P.pt c) (P.pt t) (P.pt e.2) = 0) := by
    intro h
    exact cap.distinct _ he (((vertex_or_endpoint hGP hCT h.1).resolve_right hA).trans
      ((vertex_or_endpoint hGP hCT h.2).resolve_right hB).symm)
  have hTargetNotCollinear := hGP e.1 e.2 t (cap.distinct _ he) hA hB
  have hNonvertex := VisibilityTest.openSegment_nonvertex hGP hCT hw
  have hOpen := mem_openSegment_of_ne_left_right (hNonvertex e.1).symm (hNonvertex e.2).symm hOn
  exact F.geometrically_noncrossing_of_compact S hLeft hCompact hGP hChord hTree
    (VisibilityTest.crosses_of_intersection hw hOpen hNotCollinear (fun h => hTargetNotCollinear h.2))

private theorem orient_continuous_in_point (a b : Point) : Continuous (orient a b) := by
  unfold orient
  fun_prop

/-- A genuine cusp-to-target tree edge is on the visible side of the first
left-arm edge, provided it reaches the relative interior of the portal. -/
theorem FunnelFace.cusp_parent_left_sign (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q)
    (hParent : F.paths t = F.paths B.cusp ++ [t])
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt B.cusp) (P.pt t))
    (hPortal : z ∈ openSegment ℝ (P.pt p) (P.pt q)) :
    0 < orient (P.pt B.cusp) (P.pt B.u) (P.pt t) := by
  let C := P.pt B.cusp
  let A := P.pt p
  let D := P.pt q
  let U := P.pt B.u
  let T := P.pt t
  let cap := B.leftCap B.leftArm_length_ge_two
  obtain ⟨value,hNZ,hWind,hTurn⟩ := G.winding_geometry B
  have hZ : 0 < orient C A z := by
    obtain ⟨a,b,_,hb,hSum,rfl⟩ := hPortal
    rw [orientation_combination _ _ _ _ hSum,show orient C A A = 0 by unfold orient; ring,mul_zero,zero_add]
    exact mul_pos hb hTurn
  have hClosingSign : 0 < orient C A T := by
    obtain ⟨a,ha,hVal⟩ := orient_on_open_ray (b := A) hz
    rcases mul_pos_iff.mp (hVal ▸ hZ) with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge ha.le) h.1)
  have hFirst : [B.cusp,B.u] <:+: B.leftArm := List.infix_append_left
  have hCapEdge := B.leftCap_has_reverse_arm_edge hFirst
  have hCU : B.cusp ≠ B.u := (cap.distinct _ hCapEdge).symm
  have hCP : B.cusp ≠ p := cap.distinct _ (B.leftCap_has_closing B.leftArm_length_ge_two)
  have hFarT : T ∈ G.split.far := G.triangleInFar (subset_convexHull ℝ _ (by simp [T]))
  have hNotNear : T ∉ G.split.near := by
    intro ht
    exact G.negativeSide.ne (segment_collinear (G.split.shared ▸
      (show T ∈ G.split.near ∩ G.split.far from ⟨ht,hFarT⟩)))
  have hNear := B.trace_stays_near G.sides G.leftNeighborhood G.compact G.split G.rootNear
  have hArmNear (i : Fin n) (hi : i ∈ B.leftArm) : P.pt i ∈ G.split.near :=
    hNear (B.trace_support_of_mem_cycle (List.mem_append_left _ hi))
  have hCNear := hArmNear B.cusp (by simp [FunnelBoundary.leftArm])
  have hUNear := hArmNear B.u (by simp [FunnelBoundary.leftArm])
  have hCT : B.cusp ≠ t := by
    intro h
    apply hNotNear
    change P.pt t ∈ G.split.near
    rwa [← congrArg P.pt h]
  have hUT : B.u ≠ t := by
    intro h
    apply hNotNear
    change P.pt t ∈ G.split.near
    rwa [← congrArg P.pt h]
  by_contra! hBad
  have hNeg : orient C U T < 0 := lt_of_le_of_ne hBad (G.generalPosition _ _ _ hCU hCT hUT)
  have hUP : B.u ≠ p := fun h => (not_lt_of_ge hClosingSign.le) (congrArg (fun i => orient C (P.pt i) T) h ▸ hNeg)
  have hLen : 3 ≤ B.leftArm.length := by
    by_contra! hShort
    have hNil : B.left = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [FunnelBoundary.leftArm,List.length_cons] at hShort
      omega
    exact hUP (by simpa [FunnelBoundary.leftArm,hNil] using B.leftArm_tip)
  have hHull := B.trace_subset_terminal_triangle G.sides G.generalPosition G.distinctAbscissae G.leftNeighborhood
    G.compact G.exteriorConnected G.exteriorFarLeft hWind hNZ hTurn.ne'
  have hArmIn (i : Fin n) (hi : i ∈ B.leftArm) : P.pt i ∈ Projection.triangle C A D :=
    hHull (B.trace_support_of_mem_cycle (List.mem_append_left _ hi))
  have hSmallTriangle : 0 < orient C A U := lt_of_le_of_ne
    ((Projection.mem_triangle_iff hTurn).mp (hArmIn _ (by simp [FunnelBoundary.leftArm]))).1
    (G.generalPosition _ _ _ hCP hCU hUP.symm).symm
  have hConvex := (B.leftCap_filled_geometry G.sides G.generalPosition G.distinctAbscissae G.leftNeighborhood
    G.compact G.exteriorConnected G.exteriorFarLeft hWind hNZ hTurn hLen).1
  have hSmallIn : Projection.triangle C A U ⊆ cap.filled P :=
    convexHull_min (by
      intro w hw
      rcases (show w = C ∨ w = A ∨ w = U from by simpa using hw) with rfl | rfl | rfl
      · exact B.leftSightCap_subset_filled (B.leftSightCap_has_terminal (left_mem_segment ℝ _ _))
      · exact B.leftSightCap_subset_filled (B.leftSightCap_has_terminal (right_mem_segment ℝ _ _))
      · exact B.leftSightCap_subset_filled (B.leftSightCap_has_arm_edge hFirst (right_mem_segment ℝ _ _))) hConvex
  have hSupport (w : Point) (hw : w ∈ cap.support P) : 0 ≤ orient A D w := by
    obtain ⟨e,he,hOn⟩ := hw
    obtain ⟨hf,hs⟩ := B.leftCap_edge_vertices he
    obtain ⟨a,b,ha,hb,hSum,rfl⟩ := hOn
    rw [orientation_combination _ _ _ _ hSum]
    exact add_nonneg (mul_nonneg ha ((Projection.mem_triangle_iff hTurn).mp (hArmIn _ hf)).2.1)
      (mul_nonneg hb ((Projection.mem_triangle_iff hTurn).mp (hArmIn _ hs)).2.1)
  have hTOff : T ∉ cap.support P := fun h => (not_lt_of_ge (hSupport T h)) G.negativeSide
  have hChord := F.tree_edge_from_last_parent hParent
  have hOff : openSegment ℝ C T ⊆ (cap.support P)ᶜ := by
    intro w hw
    rintro ⟨e,he,hOn⟩
    rcases B.leftCap_edge_source (show (e.1,e.2) ∈ cap.edges from he) with hPair | hClose
    · have hEdge := F.treeEdge_symm (arm_pair_in_tree B.left_path hPair)
      exact tree_chord_clear_of_cap_edge G.sides G.generalPosition G.leftNeighborhood G.compact cap hCT hChord
        hTOff he hEdge hw hOn
    · have hA : e.1 = B.cusp := congrArg Prod.fst hClose
      have hB : e.2 = p := congrArg Prod.snd hClose
      have hZero : orient C A w = 0 := by
        change orient (P.pt B.cusp) (P.pt p) w = 0
        rw [← hA,← hB]
        exact segment_collinear hOn
      obtain ⟨a,ha,hEq⟩ := orient_on_open_ray (b := A) hw
      exact (mul_pos ha hClosingSign).ne' (hEq.symm.trans hZero)
  have hClosureC : C ∈ closure (openSegment ℝ C T) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ C T)
  have hUA : 0 < orient A U C := by rwa [← orient_cycle]
  have hNhdC : {w | 0 < orient A U w} ∈ 𝓝 C :=
    (isOpen_lt continuous_const (orient_continuous_in_point A U)).mem_nhds hUA
  obtain ⟨x,hXNear,hXOn⟩ := mem_closure_iff_nhds.mp hClosureC _ hNhdC
  obtain ⟨a,ha,hXEqA⟩ := orient_on_open_ray (b := A) hXOn
  obtain ⟨b,hb,hXEqU⟩ := orient_on_open_ray (b := U) hXOn
  have hXIn : x ∈ cap.filled P := hSmallIn ((Projection.mem_triangle_iff hSmallTriangle).mpr
    ⟨by rw [hXEqA]; exact (mul_pos ha hClosingSign).le,le_of_lt hXNear,by
      rw [orient_swap U C,hXEqU]
      exact neg_nonneg.mpr (mul_neg_of_pos_of_neg hb hNeg).le⟩)
  have hXNonzero : cap.winding P x ≠ 0 := hXIn.elim (fun h => (hOff hXOn h).elim) id
  have hClosureT : T ∈ closure (openSegment ℝ C T) :=
    segment_subset_closure_openSegment (right_mem_segment ℝ C T)
  have hNhdT : {w | orient A D w < 0} ∈ 𝓝 T :=
    (isOpen_lt (orient_continuous_in_point A D) continuous_const).mem_nhds G.negativeSide
  obtain ⟨y,hYNear,hYOn⟩ := mem_closure_iff_nhds.mp hClosureT _ hNhdT
  let d : Point := (D.2-A.2,A.1-D.1)
  have hProject (w : Point) :
      d.1*w.1+d.2*w.2-(d.1*A.1+d.2*A.2) = -orient A D w := by
    unfold d orient
    dsimp
    ring
  have hYZero : cap.winding P y = 0 := cap.winding_zero_beyond_support G.distinctAbscissae d
    (c := d.1*A.1+d.2*A.2) (fun w hw => by
      change d.1*w.1+d.2*w.2 ≤ _
      linarith only [hProject w,hSupport w hw])
    (by
      change _ < d.1*y.1+d.2*y.2
      have hYSign : orient A D y < 0 := hYNear
      linarith only [hProject y,hYSign])
  exact hXNonzero ((cap.winding_constant_on G.distinctAbscissae
    (convex_openSegment C T).isPreconnected hOff hXOn hYOn).trans hYZero)

/-- Both wedge signs are forced by a genuine shortest-path chord from the
cusp through the relative interior of the portal. -/
theorem FunnelFace.cusp_parent_signs (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q)
    (hParent : F.paths t = F.paths B.cusp ++ [t])
    {z : Point} (hz : z ∈ openSegment ℝ (P.pt B.cusp) (P.pt t))
    (hPortal : z ∈ openSegment ℝ (P.pt p) (P.pt q)) :
    0 < orient (P.pt B.cusp) (P.pt B.u) (P.pt t) ∧
      orient (P.pt B.cusp) (P.pt B.v) (P.pt t) < 0 := by
  refine ⟨G.cusp_parent_left_sign B hParent hz hPortal,?_⟩
  have hz' : reflect z ∈ openSegment ℝ (reflect (P.pt B.cusp)) (reflect (P.pt t)) := by
    rw [← reflect_openSegment]
    exact ⟨z,hz,rfl⟩
  have hPortal' : reflect z ∈ openSegment ℝ (reflect (P.pt q)) (reflect (P.pt p)) := by
    rw [← reflect_openSegment,openSegment_symm]
    exact ⟨z,hPortal,rfl⟩
  have h := G.reflected.cusp_parent_left_sign B.reflectedSwapped hParent hz' hPortal'
  change 0 < orient (reflect (P.pt B.cusp)) (reflect (P.pt B.v)) (reflect (P.pt t)) at h
  rw [orient_reflect] at h
  exact neg_pos.mp h

end

end ConvexLean.PolygonVisibility.ParentJournal
