import ConvexLean.PolygonScheduledGeometry
import ConvexLean.PolygonBoundaryOrder

/-! Build a reference change schedule by comparing consecutive parent snapshots. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ}

def firstSnapshot (order : Fin n ≃ Fin n) (parent : Fin n → ParentMap n) : ParentMap n :=
  if h : 0 < n then parent (order ⟨0, h⟩) else (empty n).read

private def snapshotWrites (initial : ParentMap n) : List (Change n) :=
  (List.finRange n).map fun v => ⟨v, initial v⟩

private def compareSnapshots (order : Fin n ≃ Fin n) (parent : Fin n → ParentMap n) (ij : Fin n × Fin n) :
    Option (Event n) :=
  let after := parent (order ij.1) ij.2
  if snapshotBefore order (firstSnapshot order parent) parent ij.1.val ij.2 = after then none
  else some (ij.1, ⟨ij.2, after⟩)

structure ComparedSnapshots (n : ℕ) where
  initial : ParentMap n
  first : List (Change n)
  events : List (Event n)

def compareAllSnapshots (order : Fin n ≃ Fin n) (parent : Fin n → ParentMap n) : Counted (ComparedSnapshots n) :=
  let initial := firstSnapshot order parent
  let vertices := List.finRange n
  let pairs := vertices ×ˢ vertices
  let events := pairs.filterMap (compareSnapshots order parent)
  ⟨⟨initial, snapshotWrites initial, events⟩, 24 * pairs.length + 16 * n + 8⟩

theorem compareAllSnapshots_steps (order : Fin n ≃ Fin n) (parent : Fin n → ParentMap n) :
    (compareAllSnapshots order parent).steps = 24 * n ^ 2 + 16 * n + 8 := by
  have hPairs : (List.finRange n ×ˢ List.finRange n).length = n * n := by
    have h := List.length_product (List.finRange n) (List.finRange n)
    simpa only [List.length_finRange] using h
  simp only [compareAllSnapshots, hPairs, pow_two]

private theorem compareSnapshots_some {order : Fin n ≃ Fin n} {parent : Fin n → ParentMap n} {ij : Fin n × Fin n}
    {e : Event n} (he : compareSnapshots order parent ij = some e) :
    e = (ij.1, ⟨ij.2, parent (order ij.1) ij.2⟩) ∧
    snapshotBefore order (firstSnapshot order parent) parent ij.1.val ij.2 ≠ parent (order ij.1) ij.2 := by
  by_cases h : snapshotBefore order (firstSnapshot order parent) parent ij.1.val ij.2 = parent (order ij.1) ij.2
  · simp [compareSnapshots, h] at he
  · exact ⟨(Option.some.inj (by simpa only [compareSnapshots, ite_eq_right h] using he)).symm, h⟩

theorem compareAllSnapshots_diffs (order : Fin n ≃ Fin n) (parent : Fin n → ParentMap n) :
    let data := (compareAllSnapshots order parent).out
    ScheduleDiffs order data.first data.events data.initial parent := by
  let init := firstSnapshot order parent
  let data := (compareAllSnapshots order parent).out
  refine ⟨?_, ?_, ?_⟩
  · apply expected_of_differences
    · intro e h
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      rfl
    · intro v _
      exact ⟨⟨v, init v⟩, List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩, rfl⟩
  · intro i e he
    obtain ⟨event, hEvent, rfl⟩ := List.mem_map.mp he
    obtain ⟨hm, hi⟩ := List.mem_filter.mp hEvent
    obtain ⟨ij, _, hPair⟩ := List.mem_filterMap.mp hm
    obtain ⟨rfl, _⟩ := compareSnapshots_some hPair
    have hIndex : ij.1 = i := Fin.ext (of_decide_eq_true hi)
    simp only [hIndex]
  · intro i v hv
    let e : Change n := ⟨v, parent (order i) v⟩
    refine ⟨e, List.mem_map.mpr ⟨(i, e), ?_, rfl⟩, rfl⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_filterMap.mpr ⟨(i, v), List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, ?_⟩,
      decide_eq_true rfl⟩
    change snapshotBefore order init parent i.val v ≠ parent (order i) v at hv
    simp only [e, compareSnapshots, init, ite_eq_right hv]

theorem compareAllSnapshots_certified {P : Input n} {R : Set Point} (order : Fin n ≃ Fin n)
    (hGP : Projection.GeneralPosition P) (trees : ∀ r : Fin n, RootPaths P R r) :
    let data := (compareAllSnapshots order (rootParents trees)).out
    (schedule order data.first data.events).out.Certified P R := by
  exact schedule_certified_of_rootPaths hGP trees order _ _ _ (compareAllSnapshots_diffs order (rootParents trees))

private theorem compared_keys_sublist (order : Fin n ≃ Fin n) (parent : Fin n → ParentMap n)
    (pairs : List (Fin n × Fin n)) :
    ((pairs.filterMap (compareSnapshots order parent)).map fun e => (e.1, e.2.child)).Sublist pairs := by
  induction pairs with
  | nil => simp
  | cons a tail ih =>
    cases h : compareSnapshots order parent a with
    | none => simpa only [List.filterMap_cons, h] using ih.cons a
    | some e =>
      obtain ⟨rfl, _⟩ := compareSnapshots_some h
      simpa only [List.filterMap_cons, h, List.map_cons, Prod.mk.eta] using ih.cons_cons a

theorem compareAllSnapshots_nodup (order previous : Fin n ≃ Fin n) (parent : Fin n → ParentMap n) :
    ((compareAllSnapshots order parent).out.events.map fun e => (previous (order e.1), e.2.child)).Nodup := by
  let first := List.finRange n
  let pairs := first ×ˢ first
  have hPairs : pairs.Nodup := (List.nodup_finRange n).product (List.nodup_finRange n)
  have hKeys := hPairs.sublist (compared_keys_sublist order parent pairs)
  let reindex (e : Fin n × Fin n) := (previous (order e.1), e.2)
  have hInj : Function.Injective reindex := by
    intro a b h
    have hFirst := congrArg Prod.fst h
    have hSecond := congrArg Prod.snd h
    exact Prod.ext (order.injective (previous.injective hFirst)) hSecond
  simpa only [compareAllSnapshots, List.map_map, Function.comp_def, pairs, first, reindex] using hKeys.map hInj

theorem compareAllSnapshots_change (order previous : Fin n ≃ Fin n) (C : BoundaryOrder n)
    (hPrev : ∀ i : Fin n, ∀ h : 0 < i.val, previous (order i) = order ⟨i.val - 1, by omega⟩)
    (hNext : ∀ v, C.next (previous v) = v) (parent : Fin n → ParentMap n) (e : Event n)
    (he : e ∈ (compareAllSnapshots order parent).out.events) :
    parent (previous (order e.1)) e.2.child ≠ parent (C.next (previous (order e.1))) e.2.child := by
  obtain ⟨⟨i, v⟩, _, hEq⟩ := List.mem_filterMap.mp he
  obtain ⟨rfl, hDiff⟩ := compareSnapshots_some hEq
  have hi : 0 < i.val := by
    by_contra! hZero
    have h0 : i.val = 0 := Nat.eq_zero_of_le_zero hZero
    have hSnap : firstSnapshot order parent = parent (order i) := by
      rw [firstSnapshot, dite_eq_left (Nat.zero_lt_of_lt i.isLt)]
      exact congrArg (fun k => parent (order k)) (Fin.ext h0.symm)
    change snapshotBefore order (firstSnapshot order parent) parent i.val v ≠ parent (order i) v at hDiff
    rw [h0, snapshotBefore_zero, hSnap] at hDiff
    exact hDiff rfl
  have hPred : i.val - 1 < n := by have h := i.isLt; omega
  change snapshotBefore order (firstSnapshot order parent) parent i.val v ≠ parent (order i) v at hDiff
  rw [snapshotBefore, dite_eq_left (And.intro hi hPred)] at hDiff
  change parent (previous (order i)) v ≠ parent (C.next (previous (order i))) v
  rw [hNext, hPrev i hi]
  exact hDiff

noncomputable def compareBoundarySchedule {P : Input n} {R : Set Point} {S : PolygonSides P R}
    (B : S.CyclicBoundary) (F : FanModel P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (trees : ∀ r : Fin n, RootPaths P R r) (C : BoundaryOrder n) (hNext : ∀ p, C.next p = B.next p)
    (order previous : Fin n ≃ Fin n)
    (hPrev : ∀ i : Fin n, ∀ h : 0 < i.val, previous (order i) = order ⟨i.val - 1, by omega⟩)
    (hSucc : ∀ v, C.next (previous v) = v) : Counted (BoundarySchedule P R) :=
  let parent := rootParents trees
  let data := compareAllSnapshots order parent
  ⟨BoundarySchedule.ofPolygon B F hLeft hCompact trees C hNext order previous data.out.first data.out.events data.out.initial
    (compareAllSnapshots_diffs order parent) (by simp [data, compareAllSnapshots, snapshotWrites])
    (compareAllSnapshots_nodup order previous parent) (compareAllSnapshots_change order previous C hPrev hSucc parent),
    data.steps⟩

noncomputable def reportComparedBoundary {P : Input n} {R : Set Point} {S : PolygonSides P R} [NeZero n]
    (B : S.CyclicBoundary) (F : FanModel P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (trees : ∀ r : Fin n, RootPaths P R r) (E : Fin n ≃ Fin n) (hn : 1 < n)
    (hNext : ∀ p, (BoundaryOrder.ofEnumeration E hn).next p = B.next p) : Counted (FanPrepare.Reports P R) :=
  let C := BoundaryOrder.ofEnumeration E hn
  let data := compareBoundarySchedule B F hLeft hCompact trees C hNext E (BoundaryOrder.previousInEnumeration E)
    (BoundaryOrder.ofEnumeration_previous_rank E hn) (BoundaryOrder.ofEnumeration_previous E hn)
  let report := data.out.report F.generalPosition
  ⟨report.out, data.steps + report.steps + 4⟩

theorem reportComparedBoundary_verified {P : Input n} {R : Set Point} {S : PolygonSides P R} [NeZero n]
    (B : S.CyclicBoundary) (F : FanModel P R) (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R)
    (trees : ∀ r : Fin n, RootPaths P R r) (E : Fin n ≃ Fin n) (hn : 1 < n)
    (hNext : ∀ p, (BoundaryOrder.ofEnumeration E hn).next p = B.next p) :
    let r := reportComparedBoundary B F hLeft hCompact trees E hn hNext
    r.out.Complete ∧ r.out.edges.length = (visibleEdges P R).card ∧
      r.steps ≤ 24 * n ^ 2 + 16 * n + 12 + 252 * (n + (visibleEdges P R).card + 1) := by
  let C := BoundaryOrder.ofEnumeration E hn
  let data := compareBoundarySchedule B F hLeft hCompact trees C hNext E (BoundaryOrder.previousInEnumeration E)
    (BoundaryOrder.ofEnumeration_previous_rank E hn) (BoundaryOrder.ofEnumeration_previous E hn)
  obtain ⟨complete, hCount, hReport⟩ := data.out.report_verified F F.generalPosition
  have hCompare : data.steps = 24 * n ^ 2 + 16 * n + 8 := compareAllSnapshots_steps E (rootParents trees)
  refine ⟨complete, hCount, ?_⟩
  change data.steps + (data.out.report F.generalPosition).steps + 4 ≤ _
  omega

end ConvexLean.PolygonVisibility.ParentJournal
