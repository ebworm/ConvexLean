import ConvexLean.PolygonFunnelBoundarySweepProof
import ConvexLean.PolygonBoundaryCosts

/-! Generate the directed cycle through a boundary order and run the
output-sensitive visibility reporter from its first exact parent row. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open Cost (Counted)

variable {n : ℕ} {P : Input n} {R : Set Point}

@[simp] theorem movingBoundaryWalkSides_length {S : PolygonSides P R} (B : S.CyclicBoundary) (count : ℕ) (r : Fin n) :
    (movingBoundaryWalkSides B count r).length = count := by
  induction count generalizing r with
  | zero => rfl
  | succ count ih => simp [movingBoundaryWalkSides,ih]

private theorem movingBoundaryWalkSides_first_at {S : PolygonSides P R} (B : S.CyclicBoundary) (count : ℕ)
    (r : Fin n) (i : ℕ) (hi : i < count) :
    ((movingBoundaryWalkSides B count r)[i]'(by simpa using hi)).1 = (B.next^[i]) r := by
  induction count generalizing r i with
  | zero => omega
  | succ count ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih (B.next r) i (Nat.lt_of_succ_lt_succ hi)

private theorem boundaryOrder_iterate_rank {S : PolygonSides P R} (B : S.CyclicBoundary) (C : BoundaryOrder n)
    (hNext : ∀ u, C.next u = B.next u) (r : Fin n) (i : ℕ) (hi : i < n) :
    (B.next^[i]) r = C.fromRoot r ⟨i,hi⟩ := by
  induction i with
  | zero => exact (C.startsAt r _ rfl).symm
  | succ i ih =>
    have hPrev : i < n := (Nat.lt_succ_self i).trans hi
    rw [Function.iterate_succ_apply',ih hPrev,← hNext,C.advances]
    congr
    apply Fin.ext
    exact Nat.mod_eq_of_lt hi

theorem movingBoundaryWalkSides_roots {S : PolygonSides P R} (B : S.CyclicBoundary) (C : BoundaryOrder n)
    (hNext : ∀ u, C.next u = B.next u) (r : Fin n) :
    (movingBoundaryWalkSides B n r).map Prod.fst = (List.finRange n).map (C.fromRoot r) := by
  apply List.ext_getElem
  · simp
  · intro i ha hb
    have hi : i < n := by simpa using ha
    rw [List.getElem_map,List.getElem_map,List.getElem_finRange]
    exact (movingBoundaryWalkSides_first_at B n r i hi).trans (boundaryOrder_iterate_rank B C hNext r i hi)

def reportMovingWholeBoundary {S : PolygonSides P R} (B : S.CyclicBoundary)
    (r : Fin n) (parents : Vector (Option (Fin n)) n) : Counted (Option (MovingBoundaryReport n)) :=
  let result := reportMovingBoundaryFromParentRow P B parents (movingBoundaryWalkSides B n r)
  ⟨result.out,result.steps+16*n+8⟩

theorem reportMovingWholeBoundary_verified {S : PolygonSides P R}
    (trees : ∀ v : Fin n, RootPaths P R v) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (C : BoundaryOrder n) (hNext : ∀ u, C.next u = B.next u)
    (r : Fin n) (parents : Vector (Option (Fin n)) n) (hRow : parents.get = rootParents trees r) :
    let result := reportMovingWholeBoundary B r parents
    let m := (visibleEdges P R).card
    ∃ report, result.out = some report ∧ report.edges.Nodup ∧ report.edges.toFinset = visibleEdges P R ∧
      report.edges.length = m ∧ report.processed ≤ 2*m ∧
      result.steps ≤ (640*n.log2+472)*n+32 + movingBoundaryCost n n (n+2*m) (2*m) := by
  obtain ⟨k,hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt))
  let sides := movingBoundaryWalkSides B k (B.next r)
  have hCycle : movingBoundaryWalkSides B n r = (r,B.next r)::sides :=
    (congrArg (fun count => movingBoundaryWalkSides B count r) hN).trans rfl
  have hRows : (r::sides.map Prod.fst) = (List.finRange n).map (C.fromRoot r) := by
    have hRows := movingBoundaryWalkSides_roots B C hNext r
    rwa [hCycle,List.map_cons] at hRows
  have hNodup : (r::sides.map Prod.fst).Nodup := by
    rw [hRows]
    exact (List.nodup_finRange n).map (C.fromRoot r).injective
  have hEvery (v : Fin n) : v ∈ r::sides.map Prod.fst := by
    rw [hRows]
    exact List.mem_map.mpr ⟨(C.fromRoot r).symm v,List.mem_finRange _,(C.fromRoot r).apply_symm_apply v⟩
  have hWalk := movingBoundaryWalkSides_walk B k (B.next r)
  obtain ⟨report,hOut,hNo,hExact,hLen,hProcessed,hCost⟩ := reportMovingBoundaryFromParentRow_verified trees hLeft B
    hCompact hOutside hGP hX r parents hRow hWalk hNodup hEvery
  refine ⟨report,?_,hNo,hExact,hLen,hProcessed,?_⟩
  · simpa only [reportMovingWholeBoundary,hCycle] using hOut
  · change (reportMovingBoundaryFromParentRow P B parents (movingBoundaryWalkSides B n r)).steps+16*n+8 ≤ _
    rw [hCycle]
    calc
      _ ≤ (640*n.log2+456)*n+24 + movingBoundaryCost n n (n+2*(visibleEdges P R).card) (2*(visibleEdges P R).card)+16*n+8 :=
        Nat.add_le_add_right (Nat.add_le_add_right hCost _) _
      _ = _ := by ring

private theorem get_of_some {α : Type*} {value : Option α} (hSome : value.isSome) {a : α} (he : value = some a) :
    value.get hSome = a := by
  subst value
  rfl

def reportMovingWholeVisibility {S : PolygonSides P R}
    (trees : ∀ v : Fin n, RootPaths P R v) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (C : BoundaryOrder n) (hNext : ∀ u, C.next u = B.next u)
    (r : Fin n) (parents : Vector (Option (Fin n)) n) (hRow : parents.get = rootParents trees r) :
    Counted (FanPrepare.Reports P R) := by
  classical
  let result := reportMovingWholeBoundary B r parents
  have hSpec := reportMovingWholeBoundary_verified trees hLeft B hCompact hOutside hGP hX C hNext r parents hRow
  have hSome : result.out.isSome := by
    obtain ⟨chosen,hChosen,_,_,_,_,_⟩ := hSpec
    change result.out = some chosen at hChosen
    simp [hChosen]
  let report := result.out.get hSome
  have hExact : report.edges.Nodup ∧ report.edges.toFinset = visibleEdges P R := by
    obtain ⟨chosen,hChosen,hNo,hSet,_,_,_⟩ := hSpec
    have he : report = chosen := get_of_some hSome hChosen
    rw [he]
    exact ⟨hNo,hSet⟩
  have hSound (e : Fin n × Fin n) (he : e ∈ report.edges) :
      (P.pt e.1).1 < (P.pt e.2).1 ∧ Sees R (P.pt e.1) (P.pt e.2) := by
    have hMem : e ∈ visibleEdges P R := hExact.2 ▸ List.mem_toFinset.mpr he
    simpa [visibleEdges] using hMem
  exact ⟨⟨report.edges,hExact.1,fun e he => (hSound e he).1,fun e he => (hSound e he).2⟩,result.steps+4⟩

theorem reportMovingWholeVisibility_verified {S : PolygonSides P R}
    (trees : ∀ v : Fin n, RootPaths P R v) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (C : BoundaryOrder n) (hNext : ∀ u, C.next u = B.next u)
    (r : Fin n) (parents : Vector (Option (Fin n)) n) (hRow : parents.get = rootParents trees r) :
    let result := reportMovingWholeVisibility trees hLeft B hCompact hOutside hGP hX C hNext r parents hRow
    let m := (visibleEdges P R).card
    result.out.Complete ∧ result.out.edges.length = m ∧ result.steps ≤ 11000*(m*(n.log2+2)) := by
  classical
  let raw := reportMovingWholeBoundary B r parents
  let result := reportMovingWholeVisibility trees hLeft B hCompact hOutside hGP hX C hNext r parents hRow
  let m := (visibleEdges P R).card
  obtain ⟨report,hOut,_,hSet,hLength,_,hCost⟩ := reportMovingWholeBoundary_verified trees hLeft B hCompact hOutside hGP hX
    C hNext r parents hRow
  have hEdges : result.out.edges = report.edges := congrArg MovingBoundaryReport.edges (get_of_some _ hOut)
  have hComplete : result.out.Complete := by
    intro a b hOrder hSeen
    have hMem : (a,b) ∈ visibleEdges P R := by simp [visibleEdges,hOrder,hSeen]
    rw [hEdges,← List.mem_toFinset,hSet]
    exact hMem
  have hN : n ≤ m := by
    have hBound := B.report_edges (B.fanModel hGP hX hCompact hOutside hLeft) result.out hComplete
    rwa [hEdges,hLength] at hBound
  have hM : 1 ≤ m := (Nat.zero_lt_of_lt r.isLt).trans_le hN
  refine ⟨hComplete,by rw [hEdges,hLength],?_⟩
  have hSteps : result.steps = raw.steps+4 := rfl
  rw [hSteps]
  calc
    _ ≤ (640*n.log2+472)*n+32 + movingBoundaryCost n n (n+2*m) (2*m)+4 := Nat.add_le_add_right hCost 4
    _ ≤ (640*n.log2+472)*m+32 + movingBoundaryCost n m (m+2*m) (2*m)+4 := by
      unfold movingBoundaryCost
      gcongr
    _ = (10944*n.log2+12372)*m+44 := by unfold movingBoundaryCost; ring
    _ ≤ ((10944*n.log2+12372)+44)*m := by
      rw [Nat.add_mul (10944*n.log2+12372) 44 m]
      have hExtra : 44 ≤ 44*m := (Nat.mul_one 44).symm.trans_le (Nat.mul_le_mul_left 44 hM)
      exact Nat.add_le_add_left hExtra _
    _ ≤ (11000*(n.log2+2))*m := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end

end ConvexLean.PolygonVisibility.ParentJournal
