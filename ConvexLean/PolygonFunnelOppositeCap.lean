import ConvexLean.PolygonFunnelTraceArms

/-! The two branches of a shortest-path fork stay outside one another's
closed caps. An opposite branch connects to the exterior at its portal
endpoint without crossing any cap edge. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PathRepresentation (Walk)
open PolygonWinding FunnelSequence

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem last_of_arm_walk {V : Type*} {E : V → V → Prop} {a b : V}
    {path : List V} (h : Walk E a b path) : (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

theorem FunnelBoundary.leftArm_length_ge_two {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) : 2 ≤ B.leftArm.length := by
  simp [FunnelBoundary.leftArm]

theorem FunnelBoundary.leftArm_tip {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) : B.leftArm.getLast? = some p :=
  last_of_arm_walk (F.suffix_from_cusp B.left_path)

theorem FunnelBoundary.right_tip_mem {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) : q ∈ B.v :: B.right :=
  List.mem_of_getLast? (by
    simpa only [List.getLast?_cons_cons] using last_of_arm_walk (F.suffix_from_cusp B.right_path))

theorem FunnelBoundary.right_tail_disjoint_leftArm {F : RootPaths P R root} {p q a b : Fin n}
    (B : FunnelBoundary F p q) (ha : a ∈ B.v :: B.right) (hb : b ∈ B.leftArm) : a ≠ b := by
  intro h
  subst b
  exact (List.nodup_append.mp B.cycleVertices_nodup).2.2 a hb a (List.mem_reverse.mpr ha) rfl

theorem FunnelBoundary.leftCap_edge_source {F : RootPaths P R root} {p q a b : Fin n}
    (B : FunnelBoundary F p q) {hlen : 2 ≤ B.leftArm.length}
    (he : (a,b) ∈ (B.leftCap hlen).edges) :
    [b,a] <:+: B.leftArm ∨ (a,b) = (B.cusp,p) := by
  have hFirst : B.leftArm.reverse.head? = some p := by rw [List.head?_reverse,B.leftArm_tip]
  have hLast : B.leftArm.reverse.getLast? = some B.cusp := by
    simp only [List.getLast?_reverse,FunnelBoundary.leftArm,List.head?_cons]
  exact (Trace.ofCycle_edge_infix_or_closing _ _ hFirst hLast he).imp reverse_pair_infix id

theorem FunnelBoundary.leftCap_edge_vertices {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) {hlen : 2 ≤ B.leftArm.length} {e : Fin n × Fin n}
    (he : e ∈ (B.leftCap hlen).edges) : e.1 ∈ B.leftArm ∧ e.2 ∈ B.leftArm := by
  obtain ⟨i,rfl⟩ := (Trace.mem_ofCycle_edges (List.nodup_reverse.mpr
    (List.nodup_append.mp B.cycleVertices_nodup).1) _).mp he
  exact ⟨List.mem_reverse.mp (List.getElem_mem _),List.mem_reverse.mp (List.getElem_mem _)⟩

theorem FunnelBoundary.leftCap_has_closing {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (hlen : 2 ≤ B.leftArm.length) :
    (B.cusp,p) ∈ (B.leftCap hlen).edges := by
  have hFirst : B.leftArm.reverse.head? = some p := by rw [List.head?_reverse,B.leftArm_tip]
  change (B.cusp,p) ∈ (Trace.ofCycle B.leftArm.reverse _ _).edges
  apply Trace.ofCycle_edge_of_closed_infix _ _ hFirst
  rw [FunnelBoundary.leftArm,List.reverse_cons,List.append_assoc]
  exact List.infix_append_right

theorem FunnelBoundary.trace_support_of_mem_cycle {F : RootPaths P R root} {p q a : Fin n}
    (B : FunnelBoundary F p q) (ha : a ∈ B.cycleVertices) : P.pt a ∈ B.trace.support P := by
  obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp ha
  let idx : Fin B.cycleVertices.length := ⟨i,hi⟩
  let e := (B.cycleVertices[idx.val],B.cycleVertices[(finRotate _ idx).val])
  have he : e ∈ B.trace.edges := (Trace.mem_ofCycle_edges B.cycleVertices_nodup _).mpr ⟨idx,rfl⟩
  exact ⟨e,he,by rw [← hEq]; exact left_mem_segment ℝ _ _⟩

theorem arm_pair_in_tree {F : RootPaths P R root} {c t a b : Fin n}
    {path : List (Fin n)} (hPath : F.paths t = F.paths c ++ path) (hPair : [a,b] <:+: c :: path) :
    F.TreeEdge a b := by
  obtain ⟨pre,hPre⟩ := List.getLast?_eq_some_iff.mp (last_of_arm_walk (F.feasible c))
  have hArm : c :: path <:+: root :: F.paths t := by
    rw [hPath,← List.cons_append,hPre,List.append_assoc]
    exact List.infix_append_right
  exact ⟨t,Or.inl (hPair.trans hArm)⟩

private theorem distinct_tree_edge {F : RootPaths P R root} {a b : Fin n} (h : F.TreeEdge a b) :
    a ≠ b := by
  intro he
  subst b
  obtain ⟨t,h | h⟩ := h <;> simpa using (F.nodup t).sublist h.sublist

private theorem tree_edges_no_contact {F : RootPaths P R root} (S : PolygonSides P R)
    (hGP : Projection.GeneralPosition P) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    {a b c d : Fin n} (hA : F.TreeEdge a b) (hB : F.TreeEdge c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {w : Point}
    (hw : w ∈ segment ℝ (P.pt a) (P.pt b)) : w ∉ segment ℝ (P.pt c) (P.pt d) := by
  intro hOn
  have hab := distinct_tree_edge hA
  have hcd := distinct_tree_edge hB
  have hC : orient (P.pt a) (P.pt b) (P.pt c) ≠ 0 := hGP a b c hab hac hbc
  have hOtherC : orient (P.pt c) (P.pt d) (P.pt a) ≠ 0 := hGP c d a hcd hac.symm had.symm
  have hOtherD : orient (P.pt c) (P.pt d) (P.pt b) ≠ 0 := hGP c d b hcd hbc.symm hbd.symm
  have hwA : P.pt a ≠ w := fun h => hOtherC (segment_collinear (h ▸ hOn))
  have hwB : P.pt b ≠ w := fun h => hOtherD (segment_collinear (h ▸ hOn))
  have hwOpen := mem_openSegment_of_ne_left_right hwA hwB hw
  have hNonvertex := VisibilityTest.openSegment_nonvertex hGP hab hwOpen
  have hOnOpen := mem_openSegment_of_ne_left_right (hNonvertex c).symm (hNonvertex d).symm hOn
  exact F.geometrically_noncrossing_of_compact S hLeft hCompact hGP hA hB
    (VisibilityTest.crosses_of_intersection hwOpen hOnOpen (fun h => hC h.1) (fun h => hOtherC h.1))

private theorem winding_along_avoiding_walk (cap : Trace n)
    (hX : Function.Injective fun u => (P.pt u).1)
    {edge : Fin n → Fin n → Prop} {allowed : Fin n → Prop}
    (hOff : ∀ a b, allowed a → allowed b → edge a b →
      segment ℝ (P.pt a) (P.pt b) ⊆ (cap.support P)ᶜ)
    {a b : Fin n} {path : List (Fin n)} (hPath : Walk edge a b path)
    (hIn : ∀ i ∈ a :: path, allowed i) : cap.winding P (P.pt a) = cap.winding P (P.pt b) := by
  induction hPath with
  | nil => rfl
  | @cons a b c tail hEdge _ ih =>
    have hClear := hOff a b (hIn _ (by simp)) (hIn _ (by simp)) hEdge
    exact (cap.winding_constant_on hX (convex_segment _ _).isPreconnected hClear
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
        (ih (fun i hi => hIn i (List.mem_cons_of_mem _ hi)))

/-- Every vertex on the right branch after the cusp is strictly outside
the closed left cap. -/
theorem FunnelBoundary.right_tail_outside_leftCap {F : RootPaths P R root} {p q v : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {value : ℤ} (hWinding : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value)
    (hNonzero : value ≠ 0) (hTriangle : 0 < orient (P.pt B.cusp) (P.pt p) (P.pt q))
    (hv : v ∈ B.v :: B.right) :
    P.pt v ∉ (B.leftCap B.leftArm_length_ge_two).filled P := by
  let cap := B.leftCap B.leftArm_length_ge_two
  have hClose := B.leftCap_has_closing B.leftArm_length_ge_two
  have hRootTip : B.cusp ≠ p := cap.distinct _ hClose
  have hHull := B.trace_subset_terminal_triangle S hGP hX hLeft hCompact hExterior hFar
    hWinding hNonzero hTriangle.ne'
  have hRSide (a : Fin n) (ha : a ∈ B.v :: B.right) :
      0 < orient (P.pt B.cusp) (P.pt p) (P.pt a) := by
    have hCycle : a ∈ B.cycleVertices := List.mem_append_right _ (List.mem_reverse.mpr ha)
    have hWeak := ((Projection.mem_triangle_iff hTriangle).mp (hHull (B.trace_support_of_mem_cycle hCycle))).1
    have hCusp := B.right_tail_disjoint_leftArm ha (b := B.cusp) (by simp [FunnelBoundary.leftArm])
    have hTip := B.right_tail_disjoint_leftArm ha (List.mem_of_getLast? B.leftArm_tip)
    exact lt_of_le_of_ne hWeak (hGP _ _ _ hRootTip hCusp.symm hTip.symm).symm
  have hVertexOff (a : Fin n) (ha : a ∈ B.v :: B.right) : P.pt a ∉ cap.support P := by
    rintro ⟨e,he,hOn⟩
    obtain ⟨hA,hB⟩ := B.leftCap_edge_vertices he
    have hCol := segment_collinear hOn
    rcases vertex_or_endpoint hGP (cap.distinct _ he) hCol with h | h
    · exact B.right_tail_disjoint_leftArm ha hA h
    · exact B.right_tail_disjoint_leftArm ha hB h
  have hSegOff (a b : Fin n) (ha : a ∈ B.v :: B.right) (hb : b ∈ B.v :: B.right)
      (hTree : F.TreeEdge a b) : segment ℝ (P.pt a) (P.pt b) ⊆ (cap.support P)ᶜ := by
    intro w hw
    rintro ⟨e,he,hOn⟩
    obtain ⟨hEA,hEB⟩ := B.leftCap_edge_vertices he
    rcases B.leftCap_edge_source (show (e.1,e.2) ∈ cap.edges from he) with hPair | hClosing
    · have hOther := F.treeEdge_symm (arm_pair_in_tree B.left_path hPair)
      exact tree_edges_no_contact S hGP hLeft hCompact hTree hOther
        (B.right_tail_disjoint_leftArm ha hEA) (B.right_tail_disjoint_leftArm ha hEB)
        (B.right_tail_disjoint_leftArm hb hEA) (B.right_tail_disjoint_leftArm hb hEB) hw hOn
    · have hCol : orient (P.pt B.cusp) (P.pt p) w = 0 := by
        have hA : e.1 = B.cusp := congrArg Prod.fst hClosing
        have hB : e.2 = p := congrArg Prod.snd hClosing
        rw [← hA,← hB]
        exact segment_collinear hOn
      obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hw
      rw [orientation_combination _ _ _ _ hSum] at hCol
      have hNonneg₁ := mul_nonneg hs (hRSide a ha).le
      have hNonneg₂ := mul_nonneg ht (hRSide b hb).le
      have hZero₁ : s * orient (P.pt B.cusp) (P.pt p) (P.pt a) = 0 := by linarith
      have hZero₂ : t * orient (P.pt B.cusp) (P.pt p) (P.pt b) = 0 := by linarith
      have hs0 := (mul_eq_zero.mp hZero₁).resolve_right (hRSide a ha).ne'
      have ht0 := (mul_eq_zero.mp hZero₂).resolve_right (hRSide b hb).ne'
      linarith
  obtain ⟨pre,post,hSplit⟩ := List.mem_iff_append.mp hv
  have hRoute := F.walk_edges q
  rw [B.right_path,hSplit,← List.append_assoc] at hRoute
  obtain ⟨mid,_,hTail⟩ := Walk.append_iff.mp hRoute
  cases hTail with
  | cons _ hAfter =>
    have hEq := winding_along_avoiding_walk cap hX hSegOff hAfter
      (fun i hi => hSplit.symm ▸ List.mem_append_right pre hi)
    refine fun hIn => hIn.elim (hVertexOff v hv) (fun hNe => ?_)
    have hTri : 0 < orient (P.pt p) (P.pt q) (P.pt B.cusp) := by rwa [← orient_cycle]
    let d := terminalDirection (P.pt p) (P.pt B.cusp) (P.pt q)
    let chart := fun w : Point => (directionChart d w).1
    have hDir : orient (P.pt p) (P.pt B.cusp) (P.pt q) ≠ 0 := by
      rw [orient_swap_last]
      exact neg_ne_zero.mpr hTri.ne'
    obtain ⟨hMid,hTip⟩ := terminalDirection_values hDir
    have hStrict (i : Fin n) (hi : i ∈ B.leftArm) : chart (P.pt i) < chart (P.pt q) := by
      have hI := hHull (B.trace_support_of_mem_cycle (List.mem_append_left _ hi))
      rw [Projection.triangle_rotate] at hI
      have hNeQ : P.pt i ≠ P.pt q := fun h =>
        (B.right_tail_disjoint_leftArm B.right_tip_mem hi).symm (P.distinct h)
      exact (chart_triangle_strict_bounds hTri
        (by dsimp [chart,d]; linarith only [hMid])
        (by dsimp [chart,d]; linarith only [hMid,hTip]) hI).2 hNeQ
    have hSupport : ∀ w ∈ cap.support P, chart w < chart (P.pt q) := by
      rintro w ⟨e,he,hw⟩
      obtain ⟨ha,hb⟩ := B.leftCap_edge_vertices he
      obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hw
      have hChart : chart (s • P.pt e.1+t • P.pt e.2) = s*chart (P.pt e.1)+t*chart (P.pt e.2) := by
        unfold chart directionChart
        change d.1*(s*(P.pt e.1).1+t*(P.pt e.2).1)+d.2*(s*(P.pt e.1).2+t*(P.pt e.2).2) = _
        ring
      rw [hChart]
      let m := max (chart (P.pt e.1)) (chart (P.pt e.2))
      have hLe : s*chart (P.pt e.1)+t*chart (P.pt e.2) ≤ s*m+t*m :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
      rw [← add_mul,hSum,one_mul] at hLe
      exact hLe.trans_lt (max_lt (hStrict _ ha) (hStrict _ hb))
    have hC := (cap.filled_compact hX).of_isClosed_subset (cap.support_closed P) Set.subset_union_left
    have hNonempty : (cap.support P).Nonempty := ⟨P.pt B.cusp,(B.cusp,p),hClose,left_mem_segment ℝ _ _⟩
    have hCont : Continuous chart := by unfold chart directionChart; fun_prop
    obtain ⟨w,hw,hMax⟩ := hC.exists_isMaxOn hNonempty hCont.continuousOn
    exact hNe (hEq.trans (cap.winding_zero_beyond_support hX d (fun y hy => hMax hy) (hSupport w hw)))

end

end ConvexLean.PolygonVisibility.ParentJournal
