import ConvexLean.PolygonFunnelTerminalHull

/-! The actual funnel trace lies inside the triangle of its cusp and
portal endpoints. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

private theorem trace_vertex_in_cycle {F : RootPaths P R root} {p q v : Fin n}
    (B : FunnelBoundary F p q) (hUsed : ∃ e ∈ B.trace.edges, e.1 = v ∨ e.2 = v) :
    v ∈ B.cycleVertices := by
  obtain ⟨e,he,hEnd⟩ := hUsed
  obtain ⟨i,rfl⟩ := (Trace.mem_ofCycle_edges B.cycleVertices_nodup _).mp he
  rcases hEnd with h | h
  · rw [← h]
    exact List.getElem_mem _
  · rw [← h]
    exact List.getElem_mem _

private theorem walk_last_vertex {a b : Fin n} {path : List (Fin n)}
    (h : VertexWalk P R a b path) : (a :: path).getLast? = some b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

private theorem internal_vertex_has_corner {vertices : List (Fin n)} {a b v : Fin n}
    (hHead : vertices.head? = some a) (hLast : vertices.getLast? = some b)
    (hv : v ∈ vertices) (hVa : v ≠ a) (hVb : v ≠ b) :
    ∃ u w, [u,v,w] <:+: vertices := by
  obtain ⟨pre,post,hList⟩ := List.mem_iff_append.mp hv
  have hPre : pre ≠ [] := by
    intro hEmpty
    rw [hList,hEmpty] at hHead
    exact hVa (Option.some.inj hHead)
  have hPost : post ≠ [] := by
    intro hEmpty
    rw [hList,hEmpty,List.getLast?_concat] at hLast
    exact hVb (Option.some.inj hLast)
  let u := pre.getLast hPre
  obtain ⟨front,hFront⟩ := List.getLast?_eq_some_iff.mp (show pre.getLast? = some u from
    List.getLast?_eq_some_getLast hPre)
  cases post with
  | nil => exact (hPost rfl).elim
  | cons w post =>
    refine ⟨u,w,front,post,?_⟩
    calc
      front ++ [u,v,w] ++ post = (front ++ [u]) ++ v :: w :: post := by simp [List.append_assoc]
      _ = pre ++ v :: w :: post := congrArg (fun xs => xs ++ v :: w :: post) hFront.symm
      _ = vertices := hList.symm

private theorem reflex_of_nonpositive_corner {F : RootPaths P R root} {p q u v w : Fin n}
    (B : FunnelBoundary F p q) (hGP : Projection.GeneralPosition P) (hu : (u,v) ∈ B.trace.edges)
    (hw : (v,w) ∈ B.trace.edges) (hTurn : orient (P.pt u) (P.pt v) (P.pt w) ≤ 0) :
    orient (P.pt u) (P.pt v) (P.pt w) < 0 := by
  have hUW : u ≠ w := by
    intro h
    subst w
    exact Trace.ofCycle_no_reverse B.cycleVertices_nodup B.cycleVertices_length hu hw
  exact lt_of_le_of_ne hTurn (hGP u v w (B.trace.distinct _ hu) hUW (B.trace.distinct _ hw))

/-- Every nonterminal vertex on either actual shortest arm is reflex in
the funnel trace directed with its nonzero winding on the left. -/
theorem FunnelBoundary.nonterminal_trace_vertex_reflex {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {value : ℤ} (hValue : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value) (hNonzero : value ≠ 0)
    {v : Fin n} (hUsed : ∃ e ∈ B.trace.edges, e.1 = v ∨ e.2 = v)
    (hCusp : v ≠ B.cusp) (hP : v ≠ p) (hQ : v ≠ q) :
    ∃ u w, (u,v) ∈ B.trace.edges ∧ (v,w) ∈ B.trace.edges ∧ orient (P.pt u) (P.pt v) (P.pt w) < 0 := by
  have hv := trace_vertex_in_cycle B hUsed
  change v ∈ (B.cusp :: B.u :: B.left) ++ (B.v :: B.right).reverse at hv
  rcases List.mem_append.mp hv with hA | hB
  · have hEnd := walk_last_vertex (F.suffix_from_cusp B.left_path)
    obtain ⟨u,w,hTrip⟩ := internal_vertex_has_corner rfl hEnd hA hCusp hP
    have hCycle : [u,v,w] <:+: B.cycleVertices := hTrip.trans List.infix_append_left
    have hPair : [v,w] <:+: [u] ++ [v,w] := List.infix_append_right
    have hEdgeA : (u,v) ∈ B.trace.edges := Trace.ofCycle_edge_of_infix B.cycleVertices_nodup _
      (List.infix_append_left.trans hCycle)
    have hEdgeB : (v,w) ∈ B.trace.edges := Trace.ofCycle_edge_of_infix B.cycleVertices_nodup _
      (hPair.trans hCycle)
    have hTurn := B.left_arm_turn_nonpositive S hGP hX hLeft hCompact hExterior hFar hValue hNonzero hTrip
    exact ⟨u,w,hEdgeA,hEdgeB,reflex_of_nonpositive_corner B hGP hEdgeA hEdgeB hTurn⟩
  · have hHead : (B.cusp :: B.v :: B.right).reverse.head? = some q := by
      rw [List.head?_reverse,walk_last_vertex (F.suffix_from_cusp B.right_path)]
    have hLast : (B.cusp :: B.v :: B.right).reverse.getLast? = some B.cusp := by
      simp only [List.getLast?_reverse,List.head?_cons]
    have hRight : v ∈ (B.cusp :: B.v :: B.right).reverse := by
      rw [List.reverse_cons]
      exact List.mem_append_left _ hB
    obtain ⟨u,w,hTrip⟩ := internal_vertex_has_corner hHead hLast hRight hQ hCusp
    have hCycle : [u,v,w] <:+: B.cycleVertices ++ [B.cusp] := by
      apply hTrip.trans
      change (B.cusp :: B.v :: B.right).reverse <:+:
        ((B.cusp :: B.u :: B.left) ++ (B.v :: B.right).reverse) ++ [B.cusp]
      rw [List.reverse_cons,List.append_assoc]
      exact List.infix_append_right
    have hPair : [v,w] <:+: [u] ++ [v,w] := List.infix_append_right
    have hEdgeA : (u,v) ∈ B.trace.edges := Trace.ofCycle_edge_of_closed_infix B.cycleVertices_nodup _
      rfl (List.infix_append_left.trans hCycle)
    have hEdgeB : (v,w) ∈ B.trace.edges := Trace.ofCycle_edge_of_closed_infix B.cycleVertices_nodup _
      rfl (hPair.trans hCycle)
    have hTurn := B.reversed_right_arm_turn_nonpositive S hGP hX hLeft hCompact hExterior hFar hValue hNonzero hTrip
    exact ⟨u,w,hEdgeA,hEdgeB,reflex_of_nonpositive_corner B hGP hEdgeA hEdgeB hTurn⟩

/-- The cusp and the two portal endpoints contain the winding-certified
funnel trace in their convex hull. -/
theorem FunnelBoundary.trace_subset_terminal_triangle {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {value : ℤ} (hValue : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value) (hNonzero : value ≠ 0)
    (hTerminal : orient (P.pt B.cusp) (P.pt p) (P.pt q) ≠ 0) :
    B.trace.support P ⊆ Projection.triangle (P.pt B.cusp) (P.pt p) (P.pt q) := by
  have hCorners (v : Fin n) :=
    B.nonterminal_trace_vertex_reflex S hGP hX hLeft hCompact hExterior hFar hValue hNonzero (v := v)
  rcases lt_or_gt_of_ne hTerminal with hNeg | hPos
  · have hSwapTurn : 0 < orient (P.pt p) (P.pt B.cusp) (P.pt q) := by
      rw [orient_swap (P.pt p) (P.pt B.cusp)]
      exact neg_pos.mpr hNeg
    have hSwap : Projection.triangle (P.pt p) (P.pt B.cusp) (P.pt q) =
        Projection.triangle (P.pt B.cusp) (P.pt p) (P.pt q) := by
      unfold Projection.triangle
      rw [Set.insert_comm]
    rw [← hSwap]
    exact B.trace.support_subset_terminal_triangle hGP hX hSwapTurn
      (fun v hv hp hc hq => hCorners v hv hc hp hq) hValue hNonzero
  · exact B.trace.support_subset_terminal_triangle hGP hX hPos
      (fun v hv hc hp hq => hCorners v hv hc hp hq) hValue hNonzero

end

end ConvexLean.PolygonVisibility.ParentJournal
