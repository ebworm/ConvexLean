import ConvexLean.PolygonFunnelBoundaryBudget

/-! The executable whole-boundary scan composes the exact side scans. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open Cost (Counted)

variable {n : ℕ} {P : Input n} {R : Set Point}

inductive MovingBoundaryWalk {S : PolygonSides P R} (B : S.CyclicBoundary) : Fin n → List (Fin n × Fin n) → Prop
  | nil (r : Fin n) : MovingBoundaryWalk B r []
  | step {r : Fin n} {sides : List (Fin n × Fin n)} : MovingBoundaryWalk B (B.next r) sides →
    MovingBoundaryWalk B r ((r,B.next r)::sides)

theorem MovingBoundaryWalk.valid_sides {S : PolygonSides P R} {B : S.CyclicBoundary}
    {r : Fin n} {sides : List (Fin n × Fin n)} (h : MovingBoundaryWalk B r sides) : ∀ e ∈ sides, e ∈ S.sides := by
  induction h with
  | nil => simp
  | @step r _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact B.outgoing r
    · exact ih e he

def movingBoundaryWalkSides {S : PolygonSides P R} (B : S.CyclicBoundary) : ℕ → Fin n → List (Fin n × Fin n)
  | 0, _ => []
  | count+1, r => (r,B.next r)::movingBoundaryWalkSides B count (B.next r)

theorem movingBoundaryWalkSides_walk {S : PolygonSides P R} (B : S.CyclicBoundary) (count : ℕ) (root : Fin n) :
    MovingBoundaryWalk B root (movingBoundaryWalkSides B count root) := by
  induction count generalizing root with
  | zero => exact .nil root
  | succ count ih => exact .step (ih (B.next root))

def movingBoundaryCost (n : ℕ) (roots degree events : ℕ) : ℕ :=
  (1872*n.log2+1892)*degree+(2344*n.log2+3056)*events+112*roots+8

structure MovingBoundaryReport.Exact (P : Input n) (R : Set Point) (roots : List (Fin n)) (events : ℕ)
    (report : MovingBoundaryReport n) : Prop where
  correct : ∀ u v, (u,v) ∈ report.edges ↔ u ∈ roots ∧ (P.pt u).1 < (P.pt v).1 ∧ Sees R (P.pt u) (P.pt v)
  nodup : report.edges.Nodup
  processed : report.processed = events

theorem MovingBoundaryReport.Exact.prepend {r : Fin n} {roots : List (Fin n)} {events processed : ℕ}
    {report : MovingBoundaryReport n} (hTail : report.Exact P R roots events) (hFresh : r ∉ roots)
    {head : List (Fin n × Fin n)}
    (hHead : ∀ u v, (u,v) ∈ head ↔ u = r ∧ (P.pt u).1 < (P.pt v).1 ∧ Sees R (P.pt u) (P.pt v))
    (hNodup : head.Nodup) : (prependMovingReport head processed report).Exact P R (r::roots) (processed+events) := by
  refine ⟨?_,?_,by simp only [prependMovingReport,hTail.processed]⟩
  · intro u v
    rw [prependMovingReport,List.mem_append,hHead u v,hTail.correct u v,List.mem_cons]
    exact or_and_right.symm
  · apply List.nodup_append.mpr
    refine ⟨hNodup,hTail.nodup,?_⟩
    rintro ⟨u,v⟩ hu ⟨a,b⟩ ha he
    cases he
    exact hFresh (((hHead u v).mp hu).1 ▸ ((hTail.correct u v).mp ha).1)

theorem runPreparedMovingSide_verified {S : PolygonSides P R} (trees : ∀ v : Fin n, RootPaths P R v)
    (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    (r : Fin n) {parents : MovingChildren n} {targets : List (Fin n)} (h : ExactVertexSlice trees r parents targets) :
    let e := (r,B.next r)
    let prepared := prepareMovingSide P e parents targets
    let passed := runMovingSide P B e prepared.out.state
    ∃ out, passed.out = some out ∧ MovingBoundaryArrival trees e.2 out.state ∧
      (∀ u v, (u,v) ∈ prepared.out.edges ↔ u = r ∧ (P.pt u).1 < (P.pt v).1 ∧ Sees R (P.pt u) (P.pt v)) ∧
      prepared.out.edges.Nodup ∧ prepared.out.edges.length ≤ endpointVisibleCount P R r ∧
      out.processed = (polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX e).card ∧
      prepared.steps ≤ (1872*n.log2+1848)*endpointVisibleCount P R r+56 ∧
      passed.steps ≤ (2344*n.log2+3056)*out.processed+16 := by
  let e := (r,B.next r)
  have he : e ∈ S.sides := B.outgoing r
  obtain ⟨hReady,hEdges,hNodup,hDegree,hPrepare⟩ := prepareMovingSide_ready trees hLeft B hCompact hGP hX r h
  obtain ⟨out,hOut,hDone,hCount,hCost⟩ := runMovingSide_verified trees S hLeft B hCompact hOutside hGP hX he
    (sideVisibilityEvents_finite S hLeft hCompact hOutside hGP hX trees he) hReady
  have hExactCount : out.processed = (polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX e).card := by
    rw [polygonSideEventIndex,dite_eq_left he]
    exact hCount
  exact ⟨out,hOut,hDone.arrive_at_endpoint trees hLeft hCompact hOutside hGP hX he,hEdges,hNodup,hDegree,
    hExactCount,hPrepare,hCost⟩

theorem continueMovingBoundary_verified {S : PolygonSides P R} (trees : ∀ v : Fin n, RootPaths P R v)
    (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun v => (P.pt v).1)
    {r : Fin n} {sides : List (Fin n × Fin n)} (hWalk : MovingBoundaryWalk B r sides)
    (hRoots : (sides.map Prod.fst).Nodup) {state : SideSweepState n} (hArrival : MovingBoundaryArrival trees r state) :
    let result := continueMovingBoundary P B sides state
    let roots := sides.map Prod.fst
    let events := (sides.map fun e => (polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX e).card).sum
    ∃ report, result.out = some report ∧ report.Exact P R roots events ∧
      result.steps ≤ movingBoundaryCost n roots.length (roots.map (endpointVisibleCount P R)).sum events := by
  induction hWalk generalizing state with
  | nil =>
    exact ⟨⟨[],0⟩,rfl,⟨fun _ _ => by simp,List.nodup_nil,rfl⟩,le_rfl⟩
  | @step r sides hWalk ih =>
    let e := (r,B.next r)
    let live := collectMovingChildren state.active []
    let targets := collectMovingChildren (state.parents.children.get r) live.out
    let prepared := prepareMovingSide P e state.parents targets.out
    let passed := runMovingSide P B e prepared.out.state
    let index := polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX
    let roots := sides.map Prod.fst
    let mass := (roots.map (endpointVisibleCount P R)).sum
    let events := (sides.map fun e => (index e).card).sum
    let degree := endpointVisibleCount P R r
    obtain ⟨hFresh,hNodup⟩ := List.nodup_cons.mp (show (r::roots).Nodup from hRoots)
    obtain ⟨hSlice,hCollectCost⟩ := hArrival.collect_verified
    obtain ⟨out,hOut,hArrive,hEdges,hHeadNodup,hDegree,hProcessed,hPrepare,hPassCost⟩ :=
      runPreparedMovingSide_verified trees hLeft B hCompact hOutside hGP hX r hSlice
    let tail := continueMovingBoundary P B sides out.state
    obtain ⟨report,hTail,hExact,hTailCost⟩ := ih hNodup hArrive
    have hRun : continueMovingBoundary P B (e::sides) state =
        ⟨some (prependMovingReport prepared.out.edges out.processed report),
          live.steps+targets.steps+prepared.steps+passed.steps+tail.steps+16*prepared.out.edges.length+24⟩ := by
      change (match passed.out with
        | none => ⟨none,live.steps+targets.steps+prepared.steps+passed.steps+16⟩
        | some x => ⟨(continueMovingBoundary P B sides x.state).out.map (prependMovingReport prepared.out.edges x.processed),
          live.steps+targets.steps+prepared.steps+passed.steps+(continueMovingBoundary P B sides x.state).steps+
            16*prepared.out.edges.length+24⟩ : Counted (Option (MovingBoundaryReport n))) = _
      rw [show passed.out = some out from hOut]
      simp only [hTail,Option.map_some,tail]
    refine ⟨prependMovingReport prepared.out.edges out.processed report,?_,?_,?_⟩
    · change (continueMovingBoundary P B (e::sides) state).out = _
      rw [hRun]
    · simpa only [List.map_cons,List.sum_cons,hProcessed] using hExact.prepend hFresh hEdges hHeadNodup
    · change (continueMovingBoundary P B (e::sides) state).steps ≤ _
      rw [hRun]
      change live.steps+targets.steps+prepared.steps+passed.steps+tail.steps+16*prepared.out.edges.length+24 ≤
        movingBoundaryCost n (roots.length+1) (degree+mass) ((index e).card+events)
      change live.steps+targets.steps ≤ 28*degree+16 at hCollectCost
      change prepared.steps ≤ (1872*n.log2+1848)*degree+56 at hPrepare
      change passed.steps ≤ (2344*n.log2+3056)*out.processed+16 at hPassCost
      change tail.steps ≤ movingBoundaryCost n roots.length mass events at hTailCost
      have hAppendCost := Nat.mul_le_mul_left 16 hDegree
      change out.processed = (index e).card at hProcessed
      rw [hProcessed] at hPassCost
      calc
        _ ≤ (28*degree+16)+((1872*n.log2+1848)*degree+56)+((2344*n.log2+3056)*(index e).card+16)+
            movingBoundaryCost n roots.length mass events+16*degree+24 :=
          Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hCollectCost hPrepare)
            hPassCost) hTailCost) hAppendCost) 24
        _ = _ := by unfold movingBoundaryCost; ring

theorem reportMovingBoundaryFromParentRow_verified_walk {S : PolygonSides P R}
    (trees : ∀ v : Fin n, RootPaths P R v) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (r : Fin n) (parents : Vector (Option (Fin n)) n)
    (hRow : parents.get = rootParents trees r) {sides : List (Fin n × Fin n)}
    (hWalk : MovingBoundaryWalk B (B.next r) sides) (hRoots : (r::sides.map Prod.fst).Nodup) :
    let edges := (r,B.next r)::sides
    let roots := edges.map Prod.fst
    let events := (edges.map fun e => (polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX e).card).sum
    let result := reportMovingBoundaryFromParentRow P B parents edges
    ∃ report, result.out = some report ∧ report.Exact P R roots events ∧
      result.steps ≤ (640*n.log2+456)*n+24 + movingBoundaryCost n roots.length (roots.map (endpointVisibleCount P R)).sum events := by
  let e := (r,B.next r)
  let initial := movingStartFromParentRow P r parents
  let prepared := prepareMovingSide P e initial.out.children initial.out.visible
  let passed := runMovingSide P B e prepared.out.state
  let index := polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX
  let roots := sides.map Prod.fst
  let mass := (roots.map (endpointVisibleCount P R)).sum
  let events := (sides.map fun e => (index e).card).sum
  let degree := endpointVisibleCount P R r
  obtain ⟨hFresh,hNodup⟩ := List.nodup_cons.mp hRoots
  obtain ⟨hSlice,hStartCost⟩ := movingStartFromExactRoot_slice (S := S) trees hGP hX r parents hRow
  obtain ⟨out,hOut,hArrive,hEdges,hHeadNodup,hDegree,hProcessed,hPrepare,hPassCost⟩ :=
    runPreparedMovingSide_verified trees hLeft B hCompact hOutside hGP hX r hSlice
  let tail := continueMovingBoundary P B sides out.state
  obtain ⟨report,hTail,hExact,hTailCost⟩ := continueMovingBoundary_verified trees hLeft B hCompact hOutside hGP hX
    hWalk hNodup hArrive
  have hRun : reportMovingBoundaryFromParentRow P B parents (e::sides) =
      ⟨some (prependMovingReport prepared.out.edges out.processed report),
        initial.steps+prepared.steps+passed.steps+tail.steps+16*prepared.out.edges.length+24⟩ := by
    change (match passed.out with
      | none => ⟨none,initial.steps+prepared.steps+passed.steps+16⟩
      | some x => ⟨(continueMovingBoundary P B sides x.state).out.map (prependMovingReport prepared.out.edges x.processed),
        initial.steps+prepared.steps+passed.steps+(continueMovingBoundary P B sides x.state).steps+
          16*prepared.out.edges.length+24⟩ : Counted (Option (MovingBoundaryReport n))) = _
    rw [show passed.out = some out from hOut]
    simp only [hTail,Option.map_some,tail]
  refine ⟨prependMovingReport prepared.out.edges out.processed report,?_,?_,?_⟩
  · change (reportMovingBoundaryFromParentRow P B parents (e::sides)).out = _
    rw [hRun]
  · simpa only [List.map_cons,List.sum_cons,hProcessed] using hExact.prepend hFresh hEdges hHeadNodup
  · change (reportMovingBoundaryFromParentRow P B parents (e::sides)).steps ≤ _
    rw [hRun]
    change initial.steps+prepared.steps+passed.steps+tail.steps+16*prepared.out.edges.length+24 ≤
      (640*n.log2+456)*n+24 + movingBoundaryCost n (roots.length+1) (degree+mass) ((index e).card+events)
    change initial.steps ≤ _ at hStartCost
    change prepared.steps ≤ (1872*n.log2+1848)*degree+56 at hPrepare
    change passed.steps ≤ (2344*n.log2+3056)*out.processed+16 at hPassCost
    change tail.steps ≤ movingBoundaryCost n roots.length mass events at hTailCost
    have hAppendCost := Nat.mul_le_mul_left 16 hDegree
    change out.processed = (index e).card at hProcessed
    rw [hProcessed] at hPassCost
    calc
      _ ≤ ((640*n.log2+456)*n+24)+((1872*n.log2+1848)*degree+56)+((2344*n.log2+3056)*(index e).card+16)+
          movingBoundaryCost n roots.length mass events+16*degree+24 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hStartCost hPrepare)
          hPassCost) hTailCost) hAppendCost) 24
      _ ≤ _ := by
        convert Nat.le_add_right
          (((640*n.log2+456)*n+24)+((1872*n.log2+1848)*degree+56)+((2344*n.log2+3056)*(index e).card+16)+
            movingBoundaryCost n roots.length mass events+16*degree+24) (28*degree+16) using 1 <;>
          unfold movingBoundaryCost <;> ring

theorem reportMovingBoundaryFromParentRow_verified {S : PolygonSides P R}
    (trees : ∀ v : Fin n, RootPaths P R v) (hLeft : S.LeftNeighborhood) (B : S.CyclicBoundary)
    (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (r : Fin n) (parents : Vector (Option (Fin n)) n)
    (hRow : parents.get = rootParents trees r) {sides : List (Fin n × Fin n)}
    (hWalk : MovingBoundaryWalk B (B.next r) sides) (hRoots : (r::sides.map Prod.fst).Nodup)
    (hCover : ∀ v : Fin n, v ∈ r::sides.map Prod.fst) :
    let result := reportMovingBoundaryFromParentRow P B parents ((r,B.next r)::sides)
    let m := (visibleEdges P R).card
    ∃ report, result.out = some report ∧ report.edges.Nodup ∧ report.edges.toFinset = visibleEdges P R ∧
      report.edges.length = m ∧ report.processed ≤ 2*m ∧
      result.steps ≤ (640*n.log2+456)*n+24 + movingBoundaryCost n n (n+2*m) (2*m) := by
  classical
  let edges := (r,B.next r)::sides
  let roots := edges.map Prod.fst
  let events := (edges.map fun e => (polygonSideEventIndex trees S hLeft hCompact hOutside hGP hX e).card).sum
  let m := (visibleEdges P R).card
  obtain ⟨report,hOut,hExact,hCost⟩ := reportMovingBoundaryFromParentRow_verified_walk trees hLeft B hCompact hOutside hGP hX
    r parents hRow hWalk hRoots
  have hSet : report.edges.toFinset = visibleEdges P R := by
    ext e
    obtain ⟨u,v⟩ := e
    rw [List.mem_toFinset,hExact.correct]
    simp [visibleEdges,hCover u]
  have hDegreeBound : (roots.map (endpointVisibleCount P R)).sum ≤ n+2*m := endpointVisibleCount_budget hX roots hRoots
  have hEventBound : events ≤ 2*m := polygonSideEventIndex_budget trees S hLeft hCompact hOutside hGP hX edges
    (List.Nodup.of_map Prod.fst hRoots) (MovingBoundaryWalk.step hWalk).valid_sides
  have hRootLength : roots.length = n := by
    have hRoots' : roots.Nodup := hRoots
    rw [← List.toFinset_card_of_nodup hRoots']
    have hAll : roots.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v => List.mem_toFinset.mpr (hCover v))
    simp [hAll]
  refine ⟨report,hOut,hExact.nodup,hSet,?_,hExact.processed.trans_le hEventBound,?_⟩
  · rw [← List.toFinset_card_of_nodup hExact.nodup,hSet]
  · change _ ≤ _ at hCost
    apply hCost.trans
    change (640*n.log2+456)*n+24 + movingBoundaryCost n roots.length (roots.map (endpointVisibleCount P R)).sum events ≤ _
    rw [hRootLength]
    unfold movingBoundaryCost
    gcongr

end

end ConvexLean.PolygonVisibility.ParentJournal
