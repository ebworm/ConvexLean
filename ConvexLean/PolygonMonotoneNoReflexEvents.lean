import ConvexLean.PolygonMonotonePathsSeparated
import ConvexLean.PolygonMonotonePieces

/-! A simple polygon with no split or merge events is a certified monotone
piece. Both actual boundary walks and the triangulator's input are exposed. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open MonotoneTriangulation PolygonWinding
open scoped Topology
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {S : PolygonSides P R}

theorem certified_piece_of_no_split_merge (B : S.CyclicBoundary) (hCycle : Equiv.Perm.IsCycle B.next)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun i => (P.pt i).1)
    (hNoSplit : ∀ v, monotoneVertexKind P B.next v ≠ .split)
    (hNoMerge : ∀ v, monotoneVertexKind P B.next v ≠ .merge)
    (left : Fin n) (hMin : ∀ i ≠ left, (P.pt left).1 < (P.pt i).1) :
    ∃ right lower upper, (Piece.mk left right lower upper).Certified P R ∧
      ((left :: lower) ++ [right]).IsChain (RowArc P B.next) ∧
      ((left :: upper) ++ [right]).IsChain (RowArc P B.next.symm) := by
  obtain ⟨right,lower,upper,hL,hU⟩ := two_paths_of_no_split_merge B hLeft hGP hX hNoSplit hNoMerge left hMin
  have hSortedL := path_abscissae_increase hL
  have hSortedU := path_abscissae_increase hU
  have hSimple := counterclockwiseLoop_nodup_of_paths hL hU
  have hLength : 3 ≤ (counterclockwiseLoop left right lower upper).length := by
    have hExpand : (counterclockwiseLoop left right lower upper).length = lower.length+upper.length+2 := by
      simp [counterclockwiseLoop]
      omega
    by_contra! hSmall
    have hNilL : lower = [] := List.length_eq_zero_iff.mp (by omega)
    have hNilU : upper = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hNilL] at hL
    rw [hNilU] at hU
    have hl : B.next left = right := (List.isChain_cons_cons.mp hL).1.1
    have hu : B.next.symm left = right := (List.isChain_cons_cons.mp hU).1.1
    exact B.distinctNeighbors left (hu.trans hl.symm)
  let loop := counterclockwiseLoop left right lower upper
  let K := ParentJournal.Trace.ofCycle loop hSimple ((by decide : 2 ≤ 3).trans hLength)
  have hSides : K.edges = S.sides := counterclockwiseLoop_sides_of_paths B hCycle hL hU hSimple _
  have hIsolated := K.isolated_of_polygon S hGP (fun _ he => hSides ▸ he)
  have hFront := K.support_eq_polygon_frontier S hSides
  have hSupport : K.support P ⊆ R := by
    rw [hFront]
    simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
  have hLoopLength : 3 ≤ loop.length := hLength
  let i : Fin loop.length := ⟨0,by omega⟩
  have he : (loop[i.val],loop[(finRotate _ i).val]) ∈ K.edges :=
    (ParentJournal.Trace.mem_ofCycle_edges hSimple _).mpr ⟨i,rfl⟩
  have hOriented := Trace.oriented_of_parent_side hSimple hLength S hLeft K rfl hGP hX hIsolated hSupport
    hExterior (S.farLeft_of_compact hCompact) he (hSides ▸ he)
  have hSeparated := chainSeparated_of_oriented_paths P hGP hX hSortedL hSortedU hSimple
    ((by decide : 2 ≤ 3).trans hLength) hOriented
  have hOrderL := List.pairwise_append.mp hSortedL
  have hOrderU := List.pairwise_append.mp hSortedU
  have hCycleNo : (((left :: lower) ++ [right]) ++ upper.reverse).Nodup := hSimple
  obtain ⟨hHead,hTail,hDisjoint⟩ := List.nodup_append.mp hCycleNo
  have hUnique : (lower ++ upper).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_cons.mp (List.nodup_append.mp hHead).1).2,List.nodup_reverse.mp hTail,
      fun v hv w hw => hDisjoint v (List.mem_append_left _ (List.mem_cons_of_mem _ hv)) w (List.mem_reverse.mpr hw)⟩
  refine ⟨right,lower,upper,?_,hL,hU⟩
  refine ⟨hCompact,hExterior,hSeparated,?_,?_,?_,?_,?_,hSimple,hLength,⟨S,hLeft,hSides⟩⟩
  · exact (List.pairwise_cons.mp hOrderL.1).2.imp (fun h => h.le)
  · exact (List.pairwise_cons.mp hOrderU.1).2.imp (fun h => h.le)
  · exact hUnique.map hX
  · intro v hv
    exact (List.mem_append.mp hv).elim ((List.pairwise_cons.mp hOrderL.1).1 v) ((List.pairwise_cons.mp hOrderU.1).1 v)
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hOrderL.2.2 _ List.mem_cons_self right List.mem_cons_self
    · rcases List.mem_append.mp hv with hv | hv
      · exact hOrderL.2.2 v (List.mem_cons_of_mem _ hv) right List.mem_cons_self
      · exact hOrderU.2.2 v (List.mem_cons_of_mem _ hv) right List.mem_cons_self

end

end ConvexLean.PolygonVisibility.MonotoneStatus
