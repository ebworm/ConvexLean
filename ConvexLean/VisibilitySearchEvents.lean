import ConvexLean.VisibilityParentRunBudget
import ConvexLean.PolygonBoundaryOrder
import ConvexLean.VisibilityDenseSchedule

/-! Emit changing parents from the endpoints of maximal parent runs. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ}

private def nextParentEvent (C : BoundaryOrder n) (order : Fin n ≃ Fin n) (parents : Fin n → ParentMap n)
    (source target : Fin n) : Event n :=
  (order.symm (C.next source), ⟨target, parents (C.next source) target⟩)

private def parentRunEvent (C : BoundaryOrder n) (order : Fin n ≃ Fin n) (parents : Fin n → ParentMap n)
    (item : Fin n × ParentRun n) : Option (Event n) :=
  if h : item.2.stop - 1 < n then
    some (nextParentEvent C order parents (C.fromRoot item.1 ⟨item.2.stop - 1, h⟩) item.1)
  else none

def searchSnapshotEvents [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n) (parents : Fin n → ParentMap n) :
    Counted (ComparedSnapshots n) :=
  let C := BoundaryOrder.ofEnumeration order hn
  let before := parents (BoundaryOrder.previousInEnumeration order (order 0))
  let initial := (List.finRange n).map fun v => (⟨v, before v⟩ : Change n)
  let own := (List.finRange n).map fun v => nextParentEvent C order parents v v
  let scans := scanAllParentRuns C parents
  let events := own ++ scans.out.filterMap (parentRunEvent C order parents)
  ⟨⟨before, initial, events⟩, scans.steps + 16 * scans.out.length + 24 * n + 12⟩

theorem searchSnapshotEvents_steps {P : Input n} {R : Set Point} [NeZero n]
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (hx : Function.Injective fun v => (P.pt v).1) :
    (searchSnapshotEvents order hn (rootParents trees)).steps ≤
      (16 * (n.log2 + 1) + 40) * (n + 2 * (visibleEdges P R).card) + 36 * n + 16 := by
  let C := BoundaryOrder.ofEnumeration order hn
  let scans := scanAllParentRuns C (rootParents trees)
  let mass := n + 2 * (visibleEdges P R).card
  have hScan : scans.steps ≤ (16 * (n.log2 + 1) + 24) * mass + 12 * n + 4 :=
    scanAllParentRuns_steps C trees hNo hx
  have hCount : scans.out.length ≤ mass := by
    simpa only [scans, scanAllParentRuns_out] using allParentRuns_budget C trees hNo hx
  have hCopy := Nat.mul_le_mul_left 16 hCount
  change scans.steps + 16 * scans.out.length + 24 * n + 12 ≤ _
  change _ ≤ (16 * (n.log2 + 1) + 40) * mass + 36 * n + 16
  simp only [Nat.add_mul] at hScan ⊢
  omega

private theorem nextParentEvent_correct (C : BoundaryOrder n) (order : Fin n ≃ Fin n) (parents : Fin n → ParentMap n)
    (s v : Fin n) :
    let e := nextParentEvent C order parents s v
    e.2.parent = parents (order e.1) e.2.child := by
  simp [nextParentEvent]

theorem searchSnapshotEvents_writes [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n) (parents : Fin n → ParentMap n)
    (i : Fin n) (e : Change n) (he : e ∈ changesAt (searchSnapshotEvents order hn parents).out.events i.val) :
    e.parent = parents (order i) e.child := by
  let C := BoundaryOrder.ofEnumeration order hn
  obtain ⟨event, hEvent, rfl⟩ := List.mem_map.mp he
  obtain ⟨hm, hi⟩ := List.mem_filter.mp hEvent
  have hIndex := Fin.ext (of_decide_eq_true hi : event.1.val = i.val)
  rw [← hIndex]
  rcases List.mem_append.mp hm with hOwn | hRun
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hOwn
    exact nextParentEvent_correct C order parents v v
  · obtain ⟨item, _, hItem⟩ := List.mem_filterMap.mp hRun
    by_cases h : item.2.stop - 1 < n
    · rw [parentRunEvent, dite_eq_left h, Option.some.injEq] at hItem
      subst event
      exact nextParentEvent_correct C order parents _ _
    · simp [parentRunEvent, h] at hItem

theorem searchSnapshotEvents_contains {P : Input n} {R : Set Point} [NeZero n]
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) (source target : Fin n)
    (hChanged : rootParents trees source target ≠
      rootParents trees ((BoundaryOrder.ofEnumeration order hn).next source) target) :
    nextParentEvent (BoundaryOrder.ofEnumeration order hn) order (rootParents trees) source target ∈
      (searchSnapshotEvents order hn (rootParents trees)).out.events := by
  let C := BoundaryOrder.ofEnumeration order hn
  let parents := rootParents trees
  let i := (C.fromRoot target).symm source
  have hSource : C.fromRoot target i = source := (C.fromRoot target).apply_symm_apply source
  apply List.mem_append.mpr
  by_cases hi : i.val = 0
  · have he : source = target := hSource.symm.trans (C.startsAt target i hi)
    exact Or.inl (List.mem_map.mpr ⟨target, List.mem_finRange _, congrArg (fun p => nextParentEvent C order parents p target) he.symm⟩)
  · have hPos : 1 ≤ i.val := Nat.pos_of_ne_zero hi
    obtain ⟨run, hRun, hStart, hStop⟩ := scanParentRuns_cover C trees hNo target n 1 (by decide) (by omega) i hPos
    have hStopEq : run.stop = i.val + 1 := by
      by_contra hNe
      obtain ⟨_, _, hU, hExact⟩ := scanParentRuns_exact C trees hNo target n 1 (by decide) run hRun
      let j : Fin n := ⟨i.val + 1, by omega⟩
      have hJ : advance i = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      have hFrom : parents (C.fromRoot target i) target = run.parent := (hExact i hStart).mpr hStop
      have hAfter : parents (C.fromRoot target j) target = run.parent :=
        (hExact j (show run.start ≤ j from hStart.trans (show i.val ≤ i.val + 1 from Nat.le_succ _))).mpr
          (show j.val < run.stop by change i.val + 1 < run.stop; omega)
      apply hChanged
      rw [← hSource, C.advances, hJ]
      exact hFrom.trans hAfter.symm
    apply Or.inr
    refine List.mem_filterMap.mpr ⟨(target, run), ?_, ?_⟩
    · rw [scanAllParentRuns_out]
      exact (mem_allParentRuns C parents target run).mpr hRun
    · have hRank : run.stop - 1 = i.val := by omega
      have hlt : run.stop - 1 < n := hRank.symm ▸ i.isLt
      have hI : (⟨run.stop - 1, hlt⟩ : Fin n) = i := Fin.ext hRank
      rw [parentRunEvent, dite_eq_left hlt]
      change some (nextParentEvent C order parents (C.fromRoot target ⟨run.stop - 1, hlt⟩) target) = _
      rw [hI, hSource]

theorem searchSnapshotEvents_diffs {P : Input n} {R : Set Point} [NeZero n]
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) :
    let data := (searchSnapshotEvents order hn (rootParents trees)).out
    ScheduleDiffs order data.first data.events data.initial (rootParents trees) := by
  let parents := rootParents trees
  let C := BoundaryOrder.ofEnumeration order hn
  let prev := BoundaryOrder.previousInEnumeration order
  let data := (searchSnapshotEvents order hn parents).out
  have hBefore (i : Fin n) : snapshotBefore order data.initial parents i.val = parents (prev (order i)) := by
    by_cases h : i.val = 0
    · have h0 : i = 0 := Fin.ext (by simpa using h)
      subst i
      rw [show (0 : Fin n).val = 0 from rfl, snapshotBefore_zero]
      rfl
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero h
      have hpred : i.val - 1 < n := by have h := i.isLt; omega
      rw [snapshotBefore, dite_eq_left (And.intro hpos hpred), BoundaryOrder.ofEnumeration_previous_rank order hn i hpos]
  refine ⟨?_, searchSnapshotEvents_writes order hn parents, ?_⟩
  · apply expected_of_differences
    · intro e he
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
      rfl
    · intro v _
      exact ⟨⟨v, data.initial v⟩, List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩, rfl⟩
  · intro i v hv
    rw [hBefore] at hv
    have hNext : C.next (prev (order i)) = order i := BoundaryOrder.ofEnumeration_previous order hn _
    have hChange : parents (prev (order i)) v ≠ parents (C.next (prev (order i))) v := by rwa [hNext]
    have hMember := searchSnapshotEvents_contains order hn trees hNo (prev (order i)) v hChange
    change nextParentEvent C order parents (prev (order i)) v ∈ data.events at hMember
    let e : Change n := ⟨v, parents (order i) v⟩
    have hTag : nextParentEvent C order parents (prev (order i)) v = (i, e) := by
      unfold nextParentEvent
      rw [hNext, order.symm_apply_apply]
    rw [hTag] at hMember
    exact ⟨e, List.mem_map.mpr ⟨(i, e), List.mem_filter.mpr ⟨hMember, decide_eq_true rfl⟩, rfl⟩, rfl⟩

private theorem searchSnapshotEvents_length {P : Input n} {R : Set Point} [NeZero n]
    (order : Fin n ≃ Fin n) (hn : 1 < n) (trees : ∀ r : Fin n, RootPaths P R r)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (hx : Function.Injective fun v => (P.pt v).1) :
    let data := (searchSnapshotEvents order hn (rootParents trees)).out
    data.first.length = n ∧ data.events.length ≤ 2 * n + 2 * (visibleEdges P R).card := by
  have hCount := allParentRuns_budget (BoundaryOrder.ofEnumeration order hn) trees hNo hx
  simp only [searchSnapshotEvents, scanAllParentRuns_out, List.length_append, List.length_map, List.length_finRange]
  refine ⟨True.intro, ?_⟩
  have hFilter := List.length_filterMap_le
    (f := fun item => parentRunEvent (BoundaryOrder.ofEnumeration order hn) order (rootParents trees) item)
    (l := allParentRuns (BoundaryOrder.ofEnumeration order hn) (rootParents trees))
  change n + _ ≤ _
  omega

noncomputable def reportWithRunSearch {P : Input n} {R : Set Point} [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hGP : Projection.GeneralPosition P)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) : Counted (FanPrepare.Reports P R) :=
  let data := searchSnapshotEvents order hn (rootParents trees)
  let proof := schedule_certified_of_rootPaths hGP trees order data.out.first data.out.events data.out.initial
    (searchSnapshotEvents_diffs order hn trees hNo)
  let result := reportScheduled order data.out.first data.out.events proof
  ⟨result.out, data.steps + result.steps + 4⟩

theorem reportWithRunSearch_verified {P : Input n} {R : Set Point} [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hGP : Projection.GeneralPosition P)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (hx : Function.Injective fun v => (P.pt v).1) :
    let r := reportWithRunSearch order hn trees hGP hNo
    r.out.Complete ∧ r.out.edges.length = (visibleEdges P R).card ∧
      r.steps ≤ (16 * (n.log2 + 1) + 124) * (n + 2 * (visibleEdges P R).card) + 288 * n + 104 := by
  let data := searchSnapshotEvents order hn (rootParents trees)
  let proof := schedule_certified_of_rootPaths hGP trees order data.out.first data.out.events data.out.initial
    (searchSnapshotEvents_diffs order hn trees hNo)
  let result := reportScheduled order data.out.first data.out.events proof
  have hEvents := searchSnapshotEvents_steps order hn trees hNo hx
  have hRun := reportScheduled_steps order data.out.first data.out.events proof
  obtain ⟨hFirst, hLast⟩ := searchSnapshotEvents_length order hn trees hNo hx
  refine ⟨reportScheduled_complete order data.out.first data.out.events proof, reports_exact_edge_count _ proof, ?_⟩
  change data.steps + result.steps + 4 ≤ _
  change data.steps ≤ _ at hEvents
  change result.steps ≤ _ at hRun
  change data.out.first.length = n at hFirst
  change data.out.events.length ≤ 2 * n + 2 * (visibleEdges P R).card at hLast
  rw [hFirst] at hRun
  simp only [Nat.add_mul] at hEvents ⊢
  omega

end ConvexLean.PolygonVisibility.ParentJournal
