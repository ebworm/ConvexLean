import ConvexLean.PolygonMonotoneActualHalfEdgeGraph
import Mathlib.Tactic.FinCases

/-! Regression for a nine-vertex polygon with a merge, a later retirement chord,
    and a separate split chord. The expected interior cycles are obtained by
    splitting the original boundary at the two chords. Run with
    `lake env lean tests/PolygonMonotoneRegression.lean` after building the library. -/

namespace ConvexLean.PolygonVisibility.MonotoneRegression

open MonotoneStatus HalfEdge
noncomputable section

private def sites (v : Fin 9) : Point :=
  match v.val with
  | 0 => (0,0)
  | 1 => (6,-2)
  | 2 => (10,-1)
  | 3 => (12,3)
  | 4 => (8,5)
  | 5 => (13,8)
  | 6 => (1,10)
  | 7 => (5,6)
  | _ => (-1,4)

private theorem x_injective : Function.Injective (fun v => (sites v).1) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [sites] at h <;> rfl

private def input : Input 9 := ⟨sites,fun _ _ h => x_injective (congrArg Prod.fst h)⟩

private def boundary : Equiv.Perm (Fin 9) where
  toFun i := i+1
  invFun i := i-1
  left_inv i := by simp
  right_inv i := by simp

private def labels : List (Fin 9) := [8,0,6,7,1,4,2,3,5]

private def chain : List (Fin 9 × MonotoneVertexKind) :=
  [(8,.start),(0,.replaceLower),(6,.start),(7,.merge),(1,.replaceLower),
    (4,.split),(2,.replaceLower),(3,.finish),(5,.finish)]

private theorem events_out : (prepareMonotoneEvents input boundary).out = chain := by
  obtain ⟨hPerm,hSorted,hKinds,_⟩ := prepareMonotoneEvents_verified input boundary x_injective
  let expect := labels.map (fun v => (v,monotoneVertexKind input boundary v))
  have hChain : expect = chain := by
    norm_num [expect,labels,chain,monotoneVertexKind,input,sites,boundary,orient,Fin.add_def,Fin.sub_def]
  have hMap : (prepareMonotoneEvents input boundary).out =
      ((prepareMonotoneEvents input boundary).out.map Prod.fst).map
        (fun v => (v,monotoneVertexKind input boundary v)) := by
    rw [List.map_map]
    symm
    refine (List.map_congr_left (g := id) (fun a ha => ?_)).trans (List.map_id _)
    obtain ⟨v,k⟩ := a
    simp only [Function.comp_apply,id_eq]
    rw [← hKinds v k ha]
  have hLabels : (List.finRange 9).Perm labels := by decide
  have hPerm' : (prepareMonotoneEvents input boundary).out.Perm expect :=
    hMap.symm ▸ (hPerm.trans hLabels).map _
  rw [← hChain]
  apply List.Perm.eq_of_pairwise (le := fun a b => (input.pt a.1).1 ≤ (input.pt b.1).1)
  · intro a b ha hb hab hba
    have hv := x_injective (le_antisymm hab hba)
    have ha' := hKinds a.1 a.2 (by simpa only [Prod.mk.eta] using ha)
    have hb' := hKinds b.1 b.2 (by simpa only [Prod.mk.eta] using hPerm'.mem_iff.mpr hb)
    exact Prod.ext hv (ha'.trans ((congrArg _ hv).trans hb'.symm))
  · exact hSorted.imp (fun h => h.le)
  · rw [hChain]
    norm_num [chain,input,sites,List.pairwise_cons]
  · exact hPerm'

theorem actual_chords :
    (prepareMonotoneDiagonals input boundary).out = [(4,1),(1,7)] := by
  change (sweepVertices input boundary (prepareMonotoneEvents input boundary).out (SweepState.empty 9)).out.diagonals = _
  rw [events_out]
  norm_num [chain,sweepVertices,sweepVertex,SweepState.empty,MonotoneStatus.insert,MonotoneStatus.erase,findBelow,
    BalancedStatus.rank,BalancedStatus.insertAt,BalancedStatus.eraseAt,BalancedStatus.atRank,
    BalancedStatus.balance,BalancedStatus.size,BalancedStatus.height,MeetingTree.Tree.root,MeetingTree.join,
    MeetingTree.combine,lowerHeight,below,input,sites,boundary,Fin.add_def,Fin.sub_def,
    emitToHelper,remember,Vector.get,Vector.getElem_set_self,Vector.getElem_set_ne,
    Vector.getElem_replicate,height,slope]


private def expectedEdges : Edges 9 11 :=
  ⟨#[(0,1),(1,2),(2,3),(4,3),(4,5),(6,5),(6,7),(8,7),(8,0),(1,4),(7,1)],rfl⟩

theorem actual_edges {R : Set Point} {S : PolygonSides input R}
    (B : S.CyclicBoundary) (hB : B.next = boundary) :
    (assembleSweptHalfEdgeGraph B 0).out.1.toList = expectedEdges.toList := by
  change (assembleMonotoneEdges B (prepareMonotoneDiagonals input B.next).out).out.toList = _
  rw [hB,actual_chords]
  change ((List.finRange 9).map (fun u => if (input.pt u).1 < (input.pt (B.next u)).1
      then (u,B.next u) else (B.next u,u)) ++ [(1,4),(7,1)]).toArray.toList = _
  have hRange : List.finRange 9 = [0,1,2,3,4,5,6,7,8] := by decide
  norm_num [hRange,hB,boundary,Fin.add_def,input,sites,expectedEdges,Vector.toList]

set_option maxHeartbeats 1200000 in
private theorem general_position : Projection.GeneralPosition input := by
  intro a b c hab hac hbc
  fin_cases a <;> fin_cases b <;> first
    | exact (hab rfl).elim
    | fin_cases c <;> first
      | exact (hac rfl).elim
      | exact (hbc rfl).elim
      | norm_num [input,sites,orient]

theorem boundary_arcs_do_not_cross (a b : Fin 9) (h : a ≠ b) :
    Disjoint (openSegment ℝ (input.pt a) (input.pt (boundary a)))
      (segment ℝ (input.pt b) (input.pt (boundary b))) := by
  have hFacts (i j : Fin 9) (hne : i ≠ j) :
      ¬ (orient (input.pt i) (input.pt (boundary i)) (input.pt j) = 0 ∧
        orient (input.pt i) (input.pt (boundary i)) (input.pt (boundary j)) = 0) ∧
      ¬ VisibilityTest.Crosses (input.pt i) (input.pt (boundary i))
        (input.pt j) (input.pt (boundary j)) := by
    fin_cases i <;> fin_cases j <;> first
      | exact (hne rfl).elim
      | norm_num [VisibilityTest.Crosses,input,sites,boundary,Fin.add_def,orient]
  have noLoop : ∀ i : Fin 9, i ≠ boundary i := by decide
  refine Set.disjoint_left.mpr fun z ha hb => ?_
  have hz := VisibilityTest.openSegment_nonvertex general_position (noLoop a) ha
  have hb' := mem_openSegment_of_ne_left_right (hz b).symm (hz (boundary b)).symm hb
  exact (hFacts a b h).2 (VisibilityTest.crosses_of_intersection ha hb'
    (hFacts a b h).1 (hFacts b a h.symm).1)

private theorem expectedEdges_nodup : expectedEdges.toList.Nodup := by decide

private theorem expectedEdges_right :
    ∀ e ∈ expectedEdges.toList, (input.pt e.1).1 < (input.pt e.2).1 := by
  intro e he
  change e ∈ [(0,1),(1,2),(2,3),(4,3),(4,5),(6,5),(6,7),(8,7),(8,0),(1,4),(7,1)] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [input,sites]

private def expectedPolar (u : Fin 9) : List (Dart 11) :=
  match u.val with
  | 0 => [0,19]
  | 1 => [1,9,21,11]
  | 2 => [2,12]
  | 3 => [14,13]
  | 4 => [3,4,20]
  | 5 => [16,15]
  | 6 => [6,5]
  | 7 => [10,17,18]
  | _ => [8,7]

private theorem expectedPolar_mem :
    ∀ u d, d ∈ expectedPolar u ↔ source expectedEdges d = u := by decide

private theorem expectedPolar_nodup : ∀ u, (expectedPolar u).Nodup := by decide

private theorem expectedPolar_order (u : Fin 9) :
    (expectedPolar u).Pairwise (fun a b => dartKey input expectedEdges a < dartKey input expectedEdges b) := by
  fin_cases u <;> simp [expectedPolar,List.pairwise_cons] <;>
    repeat' apply And.intro
  all_goals
    change Directions.directionLT input (endpoints expectedEdges _) (endpoints expectedEdges _)
    rw [Directions.directionLT_iff]
    norm_num [Directions.half,slope,expectedEdges,endpoints,input,sites]

private theorem actual_polar_row (u : Fin 9) :
    (polarRows input expectedEdges).out[u.val]'(by simp [polarRows]) = expectedPolar u := by
  let row := (polarRows input expectedEdges).out[u.val]'(by simp [polarRows])
  have strict := polarRows_strict input expectedEdges expectedEdges_nodup expectedEdges_right
    x_injective general_position u
  have rowNodup : row.Nodup :=
    List.nodup_iff_pairwise_ne.mpr (strict.imp fun h he => h.ne (congrArg (dartKey input expectedEdges) he))
  have membership (d : Dart 11) : d ∈ row ↔ d ∈ expectedPolar u :=
    (polarRows_members input expectedEdges u d).trans (expectedPolar_mem u d).symm
  have perm := (List.perm_ext_iff_of_nodup rowNodup (expectedPolar_nodup u)).mpr membership
  apply List.Perm.eq_of_pairwise (le := fun a b => dartKey input expectedEdges a ≤ dartKey input expectedEdges b)
  · intro a b ha hb hab hba
    by_contra h
    have hSource := ((polarRows_members input expectedEdges u a).mp ha).trans ((expectedPolar_mem u b).mp hb).symm
    exact dartKey_ne_at_source input expectedEdges expectedEdges_nodup expectedEdges_right x_injective
      general_position h hSource (le_antisymm hab hba)
  · exact strict.imp fun h => h.le
  · exact (expectedPolar_order u).imp fun h => h.le
  · exact perm

private def expectedNext (d : Dart 11) : Dart 11 :=
  (![21,2,14,13,16,15,10,17,0,4,9,19,11,12,20,3,6,5,8,7,1,18] : Fin 22 → Fin 22) d

private theorem expectedNext_pair (d : Dart 11) :
    (reverse d,expectedNext d) ∈ clockwisePairs (expectedPolar (destination expectedEdges d)) := by
  revert d
  decide

private theorem actual_next : (faceNext input expectedEdges).out.get = expectedNext := by
  funext d
  apply faceNext_read
  rw [allClockwisePairs_list,List.mem_flatMap]
  let u := destination expectedEdges d
  let row := (polarRows input expectedEdges).out[u.val]'(by simp [polarRows])
  refine ⟨row,List.getElem_mem _,?_⟩
  rw [show row = expectedPolar u from actual_polar_row u]
  exact expectedNext_pair d

private def expectedFaces : List (List (Fin 9)) :=
  [[0,1,7,8],[1,2,3,4],[4,3,2,1,0,8,7,6,5],[4,5,6,7,1]]

theorem actual_faces :
    (extractFaceCycles input expectedEdges).out.map (List.map (source expectedEdges)) = expectedFaces := by
  change (extractOrbits (faceNext input expectedEdges).out.get).out.map
    (List.map (source expectedEdges)) = _
  rw [actual_next]
  decide

theorem actual_swept_faces {R : Set Point} {S : PolygonSides input R}
    (B : S.CyclicBoundary) (hB : B.next = boundary) :
    let edges := (assembleSweptHalfEdgeGraph B 0).out.1
    (extractFaceCycles input edges).out.map (List.map (source edges)) = expectedFaces := by
  change (extractFaceCycles input (assembleMonotoneEdges B (prepareMonotoneDiagonals input B.next).out).out).out.map
    (List.map (source (assembleMonotoneEdges B (prepareMonotoneDiagonals input B.next).out).out)) = _
  rw [hB,actual_chords]
  have hEdges := actual_edges B hB
  change (assembleMonotoneEdges B (prepareMonotoneDiagonals input B.next).out).out.toList = _ at hEdges
  rw [hB,actual_chords] at hEdges
  rw [Vector.toList_inj.mp hEdges]
  exact actual_faces

theorem actual_swept_graph_charge {R : Set Point} {S : PolygonSides input R}
    (B : S.CyclicBoundary) (hB : B.next = boundary) :
    (assembleSweptHalfEdgeGraph B 0).steps = (prepareMonotoneDiagonals input B.next).steps+376 := by
  change (prepareMonotoneDiagonals input B.next).steps+
    (32*(9+(prepareMonotoneDiagonals input B.next).out.length)+8)+16 = _
  rw [hB,actual_chords]
  simp only [List.length_cons,List.length_nil]

#print axioms actual_chords
#print axioms boundary_arcs_do_not_cross
#print axioms actual_edges
#print axioms actual_faces
#print axioms actual_swept_faces
#print axioms actual_swept_graph_charge

end
end ConvexLean.PolygonVisibility.MonotoneRegression
