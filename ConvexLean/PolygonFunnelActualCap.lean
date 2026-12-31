import ConvexLean.PolygonFunnelSupportingEdge
import ConvexLean.PolygonFunnelCycleLists

/-! Close the actual forward arm by its terminal chord. The resulting
arm cap bounds a convex region. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def FunnelBoundary.leftArm {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q) :
    List (Fin n) := B.cusp :: B.u :: B.left

private theorem left_arm_nodup {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q) :
    B.leftArm.Nodup := (List.nodup_append.mp B.cycleVertices_nodup).1

private theorem left_arm_last {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q) :
    B.leftArm.getLast? = some p := by
  have hEnd {a b : Fin n} {path : List (Fin n)}
      (h : VertexWalk P R a b path) : (a :: path).getLast? = some b := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih
  exact hEnd (F.suffix_from_cusp B.left_path)

/-- The cap runs backward along the left arm, then closes from the cusp
to the first portal endpoint. -/
def FunnelBoundary.leftCap {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q)
    (hLength : 2 ≤ B.leftArm.length) : PolygonWinding.Trace n :=
  Trace.ofCycle B.leftArm.reverse (List.nodup_reverse.mpr (left_arm_nodup B))
    (by simpa only [List.length_reverse] using hLength)

private theorem left_cap_edge {F : RootPaths P R root} {p q a b : Fin n} (B : FunnelBoundary F p q)
    (hLength : 2 ≤ B.leftArm.length) (he : (a,b) ∈ (B.leftCap hLength).edges) :
    [a,b] <:+: B.leftArm.reverse ∨ (a,b) = (B.cusp,p) := by
  have hFirst : B.leftArm.reverse.head? = some p := by
    rw [List.head?_reverse,left_arm_last B]
  have hLast : B.leftArm.reverse.getLast? = some B.cusp := by
    simp only [List.getLast?_reverse,FunnelBoundary.leftArm,List.head?_cons]
  exact Trace.ofCycle_edge_infix_or_closing _ _ hFirst hLast he

private theorem left_cap_closing {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q)
    (hLength : 2 ≤ B.leftArm.length) : (B.cusp,p) ∈ (B.leftCap hLength).edges := by
  have hFirst : B.leftArm.reverse.head? = some p := by rw [List.head?_reverse,left_arm_last B]
  change (B.cusp,p) ∈ (Trace.ofCycle B.leftArm.reverse _ _).edges
  apply Trace.ofCycle_edge_of_closed_infix _ _ hFirst
  rw [FunnelBoundary.leftArm,List.reverse_cons,List.append_assoc]
  exact List.infix_append_right

private theorem left_cap_vertex_mem {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q)
    {hLength : 2 ≤ B.leftArm.length} {e : Fin n × Fin n} (he : e ∈ (B.leftCap hLength).edges) :
    e.1 ∈ B.leftArm ∧ e.2 ∈ B.leftArm := by
  obtain ⟨_,rfl⟩ := (Trace.mem_ofCycle_edges (List.nodup_reverse.mpr (left_arm_nodup B)) _).mp he
  exact ⟨List.mem_reverse.mp (List.getElem_mem _),List.mem_reverse.mp (List.getElem_mem _)⟩

private theorem arm_vertex_on_funnel {F : RootPaths P R root} {p q u : Fin n}
    (B : FunnelBoundary F p q) (hu : u ∈ B.leftArm) : P.pt u ∈ B.trace.support P := by
  have hCycle : u ∈ B.cycleVertices := List.mem_append_left _ hu
  obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hCycle
  let idx : Fin B.cycleVertices.length := ⟨i,hi⟩
  let e := (B.cycleVertices[idx.val],B.cycleVertices[(finRotate _ idx).val])
  have he : e ∈ B.trace.edges := (Trace.mem_ofCycle_edges B.cycleVertices_nodup _).mpr ⟨idx,rfl⟩
  exact ⟨e,he,by rw [← hEq]; exact left_mem_segment ℝ _ _⟩

private theorem cap_arm_edge_is_tree {F : RootPaths P R root} {p q a b : Fin n}
    (B : FunnelBoundary F p q) (hPair : [a,b] <:+: B.leftArm.reverse) : F.TreeEdge a b := by
  have hForward := reverse_pair_infix hPair
  have hEnd {s t : Fin n} {path : List (Fin n)}
      (h : VertexWalk P R s t path) : (s :: path).getLast? = some t := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih
  obtain ⟨pre,hPre⟩ := List.getLast?_eq_some_iff.mp (hEnd (F.feasible B.cusp))
  have hArm : B.leftArm <:+: root :: F.paths p := by
    rw [B.left_path,← List.cons_append,hPre,List.append_assoc]
    exact List.infix_append_right
  exact ⟨p,Or.inr (hForward.trans hArm)⟩

/-- The cap of a nontrivial left arm is convex, and every edge of the
directed cap supports it on the left. -/
theorem FunnelBoundary.leftCap_filled_geometry {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {value : ℤ} (hWinding : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value) (hNonzero : value ≠ 0)
    (hTriangle : 0 < orient (P.pt B.cusp) (P.pt p) (P.pt q))
    (hLength : 3 ≤ B.leftArm.length) :
    let cap := B.leftCap ((by decide : 2 ≤ 3).trans hLength)
    Convex ℝ (cap.filled P) ∧ ∀ e ∈ cap.edges, ∀ w ∈ cap.filled P, 0 ≤ orient (P.pt e.1) (P.pt e.2) w := by
  let cap := B.leftCap ((by decide : 2 ≤ 3).trans hLength)
  let A := P.pt B.cusp
  let Bp := P.pt p
  let closing := (B.cusp,p)
  have hLen : 3 ≤ B.leftArm.reverse.length := by simpa only [List.length_reverse] using hLength
  have hSimple := List.nodup_reverse.mpr (left_arm_nodup B)
  have hClose : closing ∈ cap.edges := left_cap_closing B _
  have hCuspP : B.cusp ≠ p := cap.distinct _ hClose
  have hHull := B.trace_subset_terminal_triangle S hGP hX hLeft hCompact hExterior hFar hWinding
    hNonzero hTriangle.ne'
  have hWeak (i : Fin n) (hi : i ∈ B.leftArm) : 0 ≤ orient A Bp (P.pt i) :=
    ((Projection.mem_triangle_iff hTriangle).mp (hHull (arm_vertex_on_funnel B hi))).1
  have hStrict (i : Fin n) (hi : i ∈ B.leftArm) (hA : i ≠ B.cusp) (hB : i ≠ p) :
      0 < orient A Bp (P.pt i) := lt_of_le_of_ne (hWeak i hi) (hGP _ _ _ hCuspP hA.symm hB.symm).symm
  have hBound : ∀ w ∈ cap.support P, 0 ≤ orient A Bp w := by
    intro w hw
    obtain ⟨e,he,hOn⟩ := hw
    obtain ⟨he1,he2⟩ := left_cap_vertex_mem B he
    obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hOn
    rw [orientation_combination _ _ _ _ hSum]
    exact add_nonneg (mul_nonneg hs (hWeak _ he1)) (mul_nonneg ht (hWeak _ he2))
  have hTurns (a v b : Fin n) (ha : (a,v) ∈ cap.edges) (hb : (v,b) ∈ cap.edges) :
      0 < orient (P.pt a) (P.pt v) (P.pt b) := by
    have hAB : a ≠ b := by
      intro h
      subst b
      exact Trace.ofCycle_no_reverse hSimple hLen ha hb
    rcases left_cap_edge B _ ha with hIncoming | hIncoming
    · rcases left_cap_edge B _ hb with hOutgoing | hOutgoing
      · have hTrip := reverse_triple_infix (triple_infix_of_pairs hSimple hIncoming hOutgoing)
        have hTurn := B.left_arm_turn_nonpositive S hGP hX hLeft hCompact hExterior hFar hWinding hNonzero hTrip
        have hNeg := lt_of_le_of_ne hTurn (hGP b v a (cap.distinct _ hb).symm hAB.symm (cap.distinct _ ha).symm)
        rw [orient_swap (P.pt a) (P.pt v),orient_cycle (P.pt v) (P.pt a) (P.pt b),
          orient_cycle (P.pt a) (P.pt b) (P.pt v)]
        exact neg_pos.mpr hNeg
      · obtain ⟨hv,hb'⟩ := Prod.mk.inj hOutgoing
        subst v
        subst b
        rw [orient_cycle]
        exact hStrict a (left_cap_vertex_mem B ha).1 (cap.distinct _ ha) hAB
    · obtain ⟨ha',hv⟩ := Prod.mk.inj hIncoming
      subst a
      subst v
      exact hStrict b (left_cap_vertex_mem B hb).2 hAB.symm (cap.distinct _ hb).symm
  have hNoPortalInterior (e : Fin n × Fin n) (he : e ∈ cap.edges) (hNe : e ≠ closing)
      (w : Point) (hw : w ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) : 0 < orient A Bp w := by
    obtain ⟨hFirst,hSecond⟩ := left_cap_vertex_mem B he
    have hSome : 0 < orient A Bp (P.pt e.1) ∨ 0 < orient A Bp (P.pt e.2) := by
      by_contra! hBad
      have hEq1 := le_antisymm hBad.1 (hWeak _ hFirst)
      have hEq2 := le_antisymm hBad.2 (hWeak _ hSecond)
      rcases vertex_or_endpoint hGP hCuspP hEq1 with hA | hA <;>
        rcases vertex_or_endpoint hGP hCuspP hEq2 with hB | hB
      · exact cap.distinct _ he (hA.trans hB.symm)
      · exact hNe (Prod.ext hA hB)
      · have hReverse : (p,B.cusp) ∈ cap.edges := (Prod.ext hA hB : e = (p,B.cusp)) ▸ he
        exact Trace.ofCycle_no_reverse hSimple hLen hClose hReverse
      · exact cap.distinct _ he (hA.trans hB.symm)
    obtain ⟨s,t,hs,ht,hSum,rfl⟩ := hw
    rw [orientation_combination _ _ _ _ hSum]
    exact hSome.elim
      (fun h => add_pos_of_pos_of_nonneg (mul_pos hs h) (mul_nonneg ht.le (hWeak _ hSecond)))
      (fun h => add_pos_of_nonneg_of_pos (mul_nonneg hs.le (hWeak _ hFirst)) (mul_pos ht h))
  have hIso : ∀ e ∈ cap.edges, ∀ w ∈ openSegment ℝ (P.pt e.1) (P.pt e.2),
      ∀ f ∈ cap.edges, f ≠ e → w ∉ segment ℝ (P.pt f.1) (P.pt f.2) := by
    intro e he w hw f hf hNe hOn
    by_cases hE : e = closing
    · subst e
      have hVerts := VisibilityTest.openSegment_nonvertex hGP hCuspP hw
      have hOpen := mem_openSegment_of_ne_left_right (hVerts f.1).symm (hVerts f.2).symm hOn
      exact (hNoPortalInterior f hf hNe w hOpen).ne'
        (segment_collinear (openSegment_subset_segment ℝ _ _ hw))
    by_cases hF : f = closing
    · subst f
      exact (hNoPortalInterior e he hE w hw).ne' (segment_collinear hOn)
    have hPairE := (left_cap_edge B _ (show (e.1,e.2) ∈ cap.edges from he)).resolve_right hE
    have hPairF := (left_cap_edge B _ (show (f.1,f.2) ∈ cap.edges from hf)).resolve_right hF
    have hReverse : f ≠ (e.2,e.1) := fun h =>
      Trace.ofCycle_no_reverse hSimple hLen he (h ▸ hf)
    exact F.geometrically_noncrossing_of_compact S hLeft hCompact hGP
      (cap_arm_edge_is_tree B hPairE) (cap_arm_edge_is_tree B hPairF)
      (cap.cross_at_open_edge_contact hGP he hf hNe hReverse hw hOn)
  exact filled_support_of_supporting_edge_cycle hSimple hLen cap rfl hGP hX hTurns hIso hClose hBound

end

end ConvexLean.PolygonVisibility.ParentJournal
