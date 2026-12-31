import ConvexLean.PolygonFunnelFilledTrace

/-! The turn sign for actual shortest-path arms, using the nonzero
side winding propagated from the portal. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- A consecutive pair in the linear vertex list is one of the trace edges. -/
theorem Trace.ofCycle_edge_of_infix {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 2 ≤ cycle.length) {a b : Fin n} (hPair : [a,b] <:+: cycle) :
    (a,b) ∈ (Trace.ofCycle cycle hSimple hLength).edges := by
  obtain ⟨pre,post,hList⟩ := hPair
  have he : cycle = pre ++ a :: b :: post := by simpa [List.append_assoc,eq_comm] using hList
  have hNext : pre.length+1 < cycle.length := by
    rw [he,List.length_append]
    simp only [List.length_cons]
    omega
  let i : Fin cycle.length := ⟨pre.length,Nat.lt_of_succ_lt hNext⟩
  have hRotate : (finRotate cycle.length i).val = pre.length+1 := by
    letI := i.neZero
    rw [finRotate_apply,Fin.val_add_one_of_lt' hNext]
  have hFirst : cycle[pre.length] = a := by
    simp only [he,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
  have hSecond : cycle[pre.length+1] = b := by
    simp only [he,List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem_cons_succ,List.getElem_cons_zero]
  exact (Trace.mem_ofCycle_edges hSimple hLength).mpr
    ⟨i,Prod.ext hFirst.symm (by simpa only [hRotate] using hSecond.symm)⟩

/-- Appending the first vertex exposes the closing edge as well as the
ordinary consecutive pairs. -/
theorem Trace.ofCycle_edge_of_closed_infix {cycle : List (Fin n)} (hSimple : cycle.Nodup)
    (hLength : 2 ≤ cycle.length) {first a b : Fin n} (hHead : cycle.head? = some first)
    (hPair : [a,b] <:+: cycle ++ [first]) :
    (a,b) ∈ (Trace.ofCycle cycle hSimple hLength).edges := by
  obtain ⟨pre,post,hList⟩ := hPair
  have he : cycle ++ [first] = pre ++ a :: b :: post := by simpa [List.append_assoc,eq_comm] using hList
  have hLt : pre.length < cycle.length := by
    have hh := congrArg List.length he
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  let i : Fin cycle.length := ⟨pre.length,hLt⟩
  have hExt : pre.length+1 < (cycle ++ [first]).length := by
    simpa only [List.length_append,List.length_singleton,Nat.add_lt_add_iff_right]
  have hFirst : cycle[i.val] = a := by
    have hAt : (cycle ++ [first])[pre.length] = a := by
      simp only [he,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
    simpa only [List.getElem_append_left hLt] using hAt
  have hSecond : (cycle ++ [first])[pre.length+1] = b := by
    simp only [he,List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem_cons_succ,List.getElem_cons_zero]
  apply (Trace.mem_ofCycle_edges hSimple hLength).mpr
  refine ⟨i,Prod.ext hFirst.symm ?_⟩
  have hRotate : (finRotate cycle.length i).val = (pre.length+1)%cycle.length := by
    letI := i.neZero
    rw [finRotate_apply,Fin.add_def,Fin.coe_ofNat_eq_mod,Nat.mod_eq_of_lt (by omega : 1 < cycle.length)]
  by_cases hNext : pre.length+1 < cycle.length
  · rw [Nat.mod_eq_of_lt hNext] at hRotate
    simpa only [hRotate,List.getElem_append_left hNext] using hSecond.symm
  · have hLast : pre.length+1 = cycle.length := by omega
    have hB : first = b := by
      simpa only [hLast,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] using hSecond
    have hZero : (finRotate cycle.length i).val = 0 := by rw [hRotate,hLast,Nat.mod_self]
    obtain ⟨rest,hRest⟩ := List.head?_eq_some_iff.mp hHead
    simp only [hZero,hRest,List.getElem_cons_zero,hB]

private theorem left_corner_is_trace {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) {a v b : Fin n} (hCorner : [a,v,b] <:+: B.cusp :: B.u :: B.left) :
    (a,v) ∈ B.trace.edges ∧ (v,b) ∈ B.trace.edges := by
  have hWhole : [a,v,b] <:+: B.cycleVertices := hCorner.trans List.infix_append_left
  have hLast : [v,b] <:+: [a] ++ [v,b] := List.infix_append_right
  exact ⟨Trace.ofCycle_edge_of_infix B.cycleVertices_nodup _ (List.infix_append_left.trans hWhole),
    Trace.ofCycle_edge_of_infix B.cycleVertices_nodup _ (hLast.trans hWhole)⟩

/-- With the next triangle to the right of the directed portal, the actual
shortest arm from the cusp to the first portal endpoint cannot turn left. -/
theorem FunnelBoundary.left_arm_turn_nonpositive {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {value : ℤ} (hValue : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value)
    (hNonzero : value ≠ 0)
    {a v b : Fin n} (hCorner : [a,v,b] <:+: B.cusp :: B.u :: B.left) :
    orient (P.pt a) (P.pt v) (P.pt b) ≤ 0 := by
  have hPath := F.suffix_from_cusp B.left_path
  have hMinimum := F.shortest p
  rw [B.left_path] at hMinimum
  have hSuffix := minimum_walk_suffix (F.feasible B.cusp) hMinimum
  obtain ⟨hA,hB⟩ := left_corner_is_trace B hCorner
  obtain ⟨r,hr,hBall⟩ := B.trace.corner_ball_avoids_other_edges hGP hA hB
  obtain ⟨z,hz,w,hw,hNear,_⟩ := open_edge_samples_near_corner (P.pt a) (P.pt v) (P.pt b) hr
  exact B.trace.shortest_arm_turn_nonpositive S hX hLeft hCompact hPath hSuffix hCorner hA hr hBall
    B.trace_subset_region hExterior hFar hz hNear (hValue _ hA z hz) hNonzero

private theorem arm_walk_last {a b : Fin n} {path : List (Fin n)}
    (hWalk : VertexWalk P R a b path) : (a :: path).getLast? = some b := by
  induction hWalk with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLast?_cons_cons] using ih

/-- The other arm, directed backward as it runs in the trace, has the same
turn sign. Equivalently its forward turns have the opposite sign. -/
theorem FunnelBoundary.reversed_right_arm_turn_nonpositive {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) (hFar : ∃ z ∉ R, ∀ u, z.1 < (P.pt u).1)
    {value : ℤ} (hValue : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value)
    (hNonzero : value ≠ 0)
    {a v b : Fin n} (hCorner : [a,v,b] <:+: (B.cusp :: B.v :: B.right).reverse) :
    orient (P.pt a) (P.pt v) (P.pt b) ≤ 0 := by
  have hPath := F.suffix_from_cusp B.right_path
  have hMinimum := F.shortest q
  rw [B.right_path] at hMinimum
  have hSuffix := minimum_walk_suffix (F.feasible B.cusp) hMinimum
  have hHead : (B.cusp :: B.v :: B.right).reverse.head? = some q := by
    rw [List.head?_reverse,arm_walk_last hPath]
  obtain ⟨rev,hRev⟩ := List.head?_eq_some_iff.mp hHead
  have hWhole : [a,v,b] <:+: B.cycleVertices ++ [B.cusp] := by
    apply hCorner.trans
    change (B.cusp :: B.v :: B.right).reverse <:+:
      ((B.cusp :: B.u :: B.left) ++ (B.v :: B.right).reverse) ++ [B.cusp]
    rw [List.reverse_cons,List.append_assoc]
    exact List.infix_append_right
  have hStart : B.cycleVertices.head? = some B.cusp := rfl
  have hA : (a,v) ∈ B.trace.edges :=
    Trace.ofCycle_edge_of_closed_infix B.cycleVertices_nodup _ hStart (List.infix_append_left.trans hWhole)
  have hLast : [v,b] <:+: [a] ++ [v,b] := List.infix_append_right
  have hB : (v,b) ∈ B.trace.edges :=
    Trace.ofCycle_edge_of_closed_infix B.cycleVertices_nodup _ hStart (hLast.trans hWhole)
  obtain ⟨r,hr,hBall⟩ := B.trace.corner_ball_avoids_other_edges hGP hA hB
  obtain ⟨z,hz,w,hw,hNear,_⟩ := open_edge_samples_near_corner (P.pt a) (P.pt v) (P.pt b) hr
  have hReversePath := vertexWalk_reverse hPath
  have hReverseMin := minimum_walk_reverse hPath hSuffix
  have hReverseCorner : [a,v,b] <:+: q :: (B.cusp :: B.v :: B.right).reverse.tail := by
    rw [hRev,List.tail_cons]
    simpa only [hRev] using hCorner
  exact B.trace.shortest_arm_turn_nonpositive S hX hLeft hCompact hReversePath hReverseMin
    hReverseCorner hA hr hBall B.trace_subset_region hExterior hFar hz hNear (hValue _ hA z hz) hNonzero

end

end ConvexLean.PolygonVisibility.ParentJournal
