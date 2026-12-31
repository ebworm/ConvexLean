import ConvexLean.OfflineLatest
import ConvexLean.OfflineRecordIds
import ConvexLean.OfflineStoreBudget
import ConvexLean.EmptySparseSpace

/-! Offline interval queries for an arbitrary bounded sequence. Time is the
array index, so several operations may have the same sweep label. The shared
traversal first computes the live answers, then assigns an isolated input
vertex to each query whose interval held no current outputs. -/
namespace ConvexLean.CutSchedule.OfflineTimeTree

open Cost (Counted)
open QueryAggregates QueryAggregates.OfflineGaps
open QueryAggregates.SegmentQueries (present slice)
open PathRepresentation
open VisibleTotals (Binary)

def OperationInBounds (side : ℕ) : Operation → Prop
  | .write _ key _ => key < side
  | .query _ lo hi => lo < hi ∧ hi ≤ side

private theorem inBounds_well {side : ℕ} {op : Operation} (h : OperationInBounds side op) :
    WellOp (some op) := by
  cases op with
  | write => trivial
  | query => exact h.1

private theorem inBounds_keys {side : ℕ} {op : Operation} (h : OperationInBounds side op)
    {key : ℕ} (hk : key ∈ keysAt (some op)) : key < side := by
  cases op with
  | write y x first =>
    simpa [keysAt] using (show key = x from by simpa [keysAt] using hk) ▸
      (h : x < side)
  | query y lo hi =>
    obtain ⟨hLo,hHi⟩ := h
    have he : lo ≤ hi - 1 := by omega
    have hk' : key = lo ∨ key = hi - 1 := by
      simpa [keysAt, squash_mem, min_eq_left he, max_eq_right he] using hk
    rcases hk' with rfl | rfl <;> omega

private theorem arrayOperations (ops : Array Operation) (height : ℕ)
    (hFits : ops.size ≤ 2 ^ height) :
    (build (fun i => ops[i]?) 0 height).out.operations = ops.toList := by
  have hTake (xs : List Operation) (n : ℕ) :
      ((List.range n).filterMap (fun i => xs[i]?)) = xs.take n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, ih, List.filterMap_cons, List.filterMap_nil]
      by_cases h : n < xs.length
      · rw [List.getElem?_eq_getElem h, List.take_succ_eq_append_getElem h]
      · rw [List.getElem?_eq_none (by omega), List.take_of_length_le (by omega),
          List.take_of_length_le (by omega)]
        simp
  rw [build_operations, ← List.range_eq_range', ← List.take_of_length_le
    (show ops.toList.length ≤ 2 ^ height by simpa using hFits), ← hTake]
  simp

private theorem arrayPlan {side : ℕ} (ops : Array Operation)
    (hBounds : ∀ op ∈ ops.toList, OperationInBounds side op) :
    let height := padHeight side
    let tree := (build (fun i => ops[i]?) 0 height).out
    Plan height tree ∧ keys (firstRuntime tree height).pieces = tree.keys := by
  intro height tree
  have hOp : ∀ (i : ℕ) (op : Operation), ops[i]? = some op → OperationInBounds side op := by
    intro i op h
    exact hBounds op (List.mem_of_getElem? (by simpa using h))
  have hWell (i : ℕ) : WellOp ops[i]? := by
    cases he : ops[i]? with
    | none => trivial
    | some op => exact inBounds_well (hOp i op he)
  refine ⟨build_plan (fun i => ops[i]?) 0 height hWell, ?_⟩
  have hRoot (key : ℕ) (hk : key ∈ tree.keys) : key = 0 := by
    obtain ⟨i,_,_,k,hk',he⟩ := (build_keys (fun i => ops[i]?) 0 height key).mp hk
    cases ha : ops[i]? with
    | none => simp [ha, keysAt] at hk'
    | some op =>
      change k ∈ keysAt ops[i]? at hk'
      rw [ha] at hk'
      have hSide : side ≤ 2 ^ height := (Nat.le_mul_of_pos_left side (by decide : 0 < 6)).trans
        (padHeight_fits side)
      exact he ▸ Nat.div_eq_of_lt ((inBounds_keys (hOp i op ha) hk').trans_le hSide)
  by_cases hEmpty : tree.keys.isEmpty
  · have hKeys : tree.keys = [] := List.isEmpty_iff.mp hEmpty
    simp [firstRuntime, hKeys, keys]
  · have hSorted := build_order (fun i => ops[i]?) 0 height
    change tree.keys.Pairwise (· < ·) at hSorted
    have hKeys : tree.keys = [0] := by
      cases he : tree.keys with
      | nil => simp [he] at hEmpty
      | cons a rest =>
        have ha : a = 0 := hRoot a (by simp [he])
        cases rest with
        | nil => simp [ha]
        | cons b tail =>
          have hb : b = 0 := hRoot b (by simp [he])
          have hl : a < b := (List.pairwise_cons.mp (he ▸ hSorted)).1 b (by simp)
          omega
    simp [firstRuntime, hKeys, keys]

private def isolatedEntry : Entry := ⟨false, []⟩

private theorem fresh_isolated (g : Store) (hForward : Forward (g.push isolatedEntry)) :
    Matches (g.push isolatedEntry) ∅ g.size := by
  refine ⟨by simp, by simp, ?_, by simp⟩
  intro x path hOutput hWalk
  have hLe := walk_le hForward hWalk
  have hNe : x ≠ g.size := by
    intro hx
    subst x
    simp [isolatedEntry, output_push_new] at hOutput
  obtain ⟨p,hp,_,_,_⟩ := (enter_new_iff hForward (lt_of_le_of_ne hLe hNe)).mp hWalk
  simp [isolatedEntry] at hp

private def appendIsolated (g : Store) : ℕ → Counted Store
  | 0 => ⟨g, 4⟩
  | m + 1 =>
    let rest := appendIsolated g m
    ⟨rest.out.push isolatedEntry, rest.steps + 8⟩

private theorem appendIsolated_spec (g : Store) (m : ℕ) (hf : Forward g) (hb : Binary g) :
    let out := appendIsolated g m
    Extends g out.out ∧ Forward out.out ∧ Binary out.out ∧
      out.out.size = g.size + m ∧ out.steps = 8 * m + 4 ∧
      ∀ i, g.size ≤ i → i < out.out.size → Matches out.out ∅ i := by
  induction m with
  | zero => exact ⟨Extends.refl _, hf, hb, by simp [appendIsolated], by simp [appendIsolated],
      fun i hlo hhi => (Nat.not_lt_of_ge hlo hhi).elim⟩
  | succ m ih =>
    let rest := appendIsolated g m
    obtain ⟨he,hr,hb',hs,hSteps,hMatches⟩ := ih
    change rest.out.size = g.size + m at hs
    change rest.steps = 8 * m + 4 at hSteps
    have hf' : Forward (rest.out.push isolatedEntry) := forward_push hr (by simp [isolatedEntry])
    refine ⟨he.trans (Extends.push _ _), hf', hb'.push (by decide), ?_, ?_, ?_⟩
    · change (rest.out.push isolatedEntry).size = g.size + (m + 1)
      rw [Array.size_push, hs, Nat.add_assoc]
    · change rest.steps + 8 = 8 * (m + 1) + 4
      omega
    · intro i hlo hhi
      change i < (rest.out.push isolatedEntry).size at hhi
      by_cases hi : i < rest.out.size
      · exact (hMatches i hlo hi).push hf'
      · rw [Array.size_push] at hhi
        obtain heq : i = rest.out.size := by omega
        rw [heq]
        exact fresh_isolated _ hf'

private def completeRecords (base : ℕ) : List (Operation × Option ℕ) →
    Counted (List (Operation × Option ℕ))
  | [] => ⟨[], 4⟩
  | (op, id) :: rest =>
    let tail := completeRecords (base + 1) rest
    ⟨(op, some (id.getD base)) :: tail.out, tail.steps + 12⟩

private theorem completeRecords_shape (base : ℕ) (raw : List (Operation × Option ℕ)) :
    let complete := completeRecords base raw
    complete.out.map Prod.fst = raw.map Prod.fst ∧
      (complete.out.filterMap Prod.snd).length = raw.length ∧
      complete.steps = 12 * raw.length + 4 := by
  induction raw generalizing base with
  | nil => simp [completeRecords]
  | cons record rest ih =>
    obtain ⟨hMap,hCount,hSteps⟩ := ih (base+1)
    refine ⟨by simp [completeRecords, hMap], by simp [completeRecords,hCount], ?_⟩
    simp only [completeRecords, List.length_cons]
    omega

private theorem completeRecords_origin {base id : ℕ} {raw : List (Operation × Option ℕ)}
    (hm : id ∈ (completeRecords base raw).out.filterMap Prod.snd) :
    id ∈ raw.filterMap Prod.snd ∨ base ≤ id ∧ id < base + raw.length := by
  induction raw generalizing base with
  | nil => simp [completeRecords] at hm
  | cons record rest ih =>
    simp only [completeRecords, List.filterMap_cons, List.mem_cons] at hm
    rcases hm with hHead | hTail
    · subst id
      cases he : record.2 with
      | none => exact Or.inr (by simp)
      | some z => exact Or.inl (by simp [he])
    · rcases ih hTail with hOld | ⟨hLower,hUpper⟩
      · exact Or.inl (List.mem_filterMap.mpr (by
          obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hOld
          exact ⟨r,List.mem_cons_of_mem _ hr,he⟩))
      · exact Or.inr (by simp only [List.length_cons]; omega)

private theorem completeRecords_nodup {base : ℕ} {raw : List (Operation × Option ℕ)}
    (hNodup : (raw.filterMap Prod.snd).Nodup)
    (hBounds : ∀ id ∈ raw.filterMap Prod.snd, id < base) :
    ((completeRecords base raw).out.filterMap Prod.snd).Nodup := by
  induction raw generalizing base with
  | nil => simp [completeRecords]
  | cons record rest ih =>
    have hSub {id} (hm : id ∈ rest.filterMap Prod.snd) :
        id ∈ (record :: rest).filterMap Prod.snd := by
      obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hm
      exact List.mem_filterMap.mpr ⟨r,List.mem_cons_of_mem _ hr,he⟩
    have hTail : (rest.filterMap Prod.snd).Nodup := by
      cases he : record.2 with
      | none => simpa [he] using hNodup
      | some a => exact (List.nodup_cons.mp (by simpa [he] using hNodup)).2
    simp only [completeRecords, List.filterMap_cons, List.nodup_cons]
    refine ⟨?_, ih hTail (fun id hi => (hBounds id (hSub hi)).trans (Nat.lt_succ_self base))⟩
    intro hm
    have hOrigin := completeRecords_origin hm
    cases he : record.2 with
    | none =>
      rcases hOrigin with ho | ⟨hl,_⟩
      · have hh := hBounds _ (hSub ho)
        simp [he] at hh
      · simp [he] at hl
    | some a =>
      rcases hOrigin with ho | ⟨hl,_⟩
      · have hNo := (List.nodup_cons.mp
            (show (a :: rest.filterMap Prod.snd).Nodup by simpa [he] using hNodup)).1
        exact hNo (by simpa [he] using ho)
      · have hh := hBounds a (by simp [he])
        simp [he] at hl
        omega

private theorem Replay.complete {g g' : Store} {old new : List (Option ℕ)}
    {raw : List (Operation × Option ℕ)} (hr : Replay g old raw new)
    (he : Extends g g') (hf : Forward g') (base : ℕ)
    (hEmpty : ∀ i, base ≤ i → i < base + raw.length → Matches g' ∅ i) :
    Replay g' old (completeRecords base raw).out new := by
  induction hr generalizing base with
  | nil => exact .nil _
  | write ho _ ih =>
    exact .write ((he.output_old ho.1).mpr ho) (ih (base+1) (fun i hl hh =>
      hEmpty i (by omega) (by simp only [List.length_cons]; omega)))
  | @query xs ys rest y lo hi id hq _ ih =>
    have hTail := ih (base+1) (fun i hl hh =>
      hEmpty i (by omega) (by simp only [List.length_cons]; omega))
    cases id with
    | none =>
      have heq : present (slice xs lo hi) = ∅ := hq
      exact .query (by rw [heq]; exact hEmpty base le_rfl (by simp)) hTail
    | some a => exact .query (hq.extend he hf) hTail

/-- The marks use operation indices, with two keys for the inclusive endpoints
of a query. This is the paper's occupied dyadic square count. -/
def sequenceSquares (side : ℕ) (ops : Array Operation) : ℕ :=
  OccupiedCells.total (padHeight side) (marks (fun i => ops[i]?) 0 (padHeight side))

structure SequenceResult where
  store : Store
  records : List (Operation × Option ℕ)

/-- Input records are kept in their original order. We reserve one isolated
vertex per operation index so that an empty answer can fill its own slot in
one pass. All paths already computed by the traversal are preserved. -/
def runSequence (side : ℕ) (ops : Array Operation) : Counted SequenceResult :=
  let height := padHeight side
  let tree := build (fun i => ops[i]?) 0 height
  let walked := visit tree.out (firstRuntime tree.out height)
  let raw := walked.out.records.reverse
  let fresh := appendIsolated walked.out.store ops.size
  let complete := completeRecords walked.out.store.size raw
  ⟨⟨fresh.out, complete.out⟩,
    tree.steps + walked.steps + fresh.steps + complete.steps + 16 * 2 ^ height +
      16 * raw.length + 16⟩

private theorem rawSequence {side : ℕ} (ops : Array Operation) (hLength : ops.size ≤ 6 * side)
    (hBounds : ∀ op ∈ ops.toList, OperationInBounds side op) :
    let height := padHeight side
    let tree := (build (fun i => ops[i]?) 0 height).out
    let walked := visit tree (firstRuntime tree height)
    let raw := walked.out.records.reverse
    let g := walked.out.store
    Forward g ∧ raw.map Prod.fst = ops.toList ∧
      (raw.filterMap Prod.snd).Nodup ∧ (∀ i ∈ raw.filterMap Prod.snd, i < g.size) ∧
      ∃ final, Replay g (List.replicate (2 ^ height) none) raw final := by
  intro height tree walked raw g
  obtain ⟨hPlan,hKeys⟩ := arrayPlan ops hBounds
  have hOrder := arrayOperations ops height (hLength.trans (padHeight_fits side))
  obtain ⟨_,hf,final,_,_,rec,hRec,hOp,hReplay⟩ := firstRuntime_replay hPlan hKeys
  obtain ⟨added,hAdded,hSorted,hFresh⟩ := (visit_record_ids tree (firstRuntime tree height)).issued
  have hRaw : raw = rec := by
    change walked.out.records = rec.reverse ++ (firstRuntime tree height).records at hRec
    simp only [firstRuntime, List.append_nil] at hRec
    simp [raw, hRec]
  have hRaw' : raw = added.reverse := by
    change walked.out.records = added ++ (firstRuntime tree height).records at hAdded
    simp only [firstRuntime, List.append_nil] at hAdded
    simp [raw, hAdded]
  refine ⟨hf, hRaw ▸ (hOp.trans hOrder), ?_, ?_, final, hRaw ▸ hReplay⟩
  · rw [hRaw', List.filterMap_reverse, List.nodup_reverse]
    exact hSorted.imp fun h => Nat.ne_of_gt h
  · rw [hRaw', List.filterMap_reverse]
    exact fun i hi => (hFresh i (List.mem_reverse.mp hi)).2

/-- The replay specification gives an output vertex for every write. For each
query, it gives exactly one path from every value current in the interval and
no path from any other output. Every operation has a distinct vertex ID. -/
theorem runSequence_correct {side : ℕ} (ops : Array Operation) (hLength : ops.size ≤ 6 * side)
    (hBounds : ∀ op ∈ ops.toList, OperationInBounds side op) :
    let ans := (runSequence side ops).out
    Forward ans.store ∧ Binary ans.store ∧ ans.records.map Prod.fst = ops.toList ∧
      (ans.records.filterMap Prod.snd).Nodup ∧
      (ans.records.filterMap Prod.snd).length = ops.size ∧
      ∃ final, Replay ans.store (List.replicate (2 ^ padHeight side) none) ans.records final := by
  intro ans
  let height := padHeight side
  let tree := (build (fun i => ops[i]?) 0 height).out
  let walked := visit tree (firstRuntime tree height)
  let raw := walked.out.records.reverse
  let g := walked.out.store
  obtain ⟨hf,hOps,hn,hIds,final,hReplay⟩ := rawSequence ops hLength hBounds
  have hRawSize : raw.length = ops.size := by
    simpa [raw] using congrArg List.length hOps
  have hb : Binary g := (visit_store_budget tree (firstRuntime tree height) (by
    intro v hv
    simp [firstRuntime] at hv)).1
  obtain ⟨he,hf',hb',hSize,_,hEmpty⟩ := appendIsolated_spec g ops.size hf hb
  obtain ⟨hMap,hComplete,_⟩ := completeRecords_shape g.size raw
  refine ⟨hf',hb',hMap.trans hOps,completeRecords_nodup hn hIds,hComplete.trans hRawSize,
    final, hReplay.complete he hf' g.size ?_⟩
  intro i hlo hhi
  apply hEmpty i hlo
  rw [hSize]
  change i < g.size + raw.length at hhi
  simpa only [hRawSize] using hhi

theorem runSequence_query_paths {side : ℕ} (ops : Array Operation) (hLength : ops.size ≤ 6 * side)
    (hBounds : ∀ op ∈ ops.toList, OperationInBounds side op) {k time lo hi node : ℕ}
    (hQuery : (runSequence side ops).out.records[k]? = some (.query time lo hi, some node)) :
    let ans := (runSequence side ops).out
    ∃ current, Replay ans.store (List.replicate (2 ^ padHeight side) none)
        (ans.records.take k) current ∧ node < ans.store.size ∧
      (∀ x ∈ present (slice current lo hi), ∃! route, Walk (Arc ans.store) x node route) ∧
      (∀ x, Output ans.store x → x ∉ present (slice current lo hi) →
        ¬ ∃ route, Walk (Arc ans.store) x node route) := by
  intro ans
  obtain ⟨_,_,_,_,_,_,hReplay⟩ := runSequence_correct ops hLength hBounds
  obtain ⟨current,hPrefix,hMatch⟩ := hReplay.query_at hQuery
  change Matches ans.store (present (slice current lo hi)) node at hMatch
  refine ⟨current,hPrefix,hMatch.valid,hMatch.unique,?_⟩
  rintro x hx hAbsent ⟨route,hRoute⟩
  exact hAbsent (hMatch.sound hx hRoute)

/-- A statically counted bound on node-and-record storage, accounting for at
most two parents per DAG node. This excludes the caller's operation array. -/
def SequenceResult.words (r : SequenceResult) : ℕ :=
  4 * r.store.size + 4 * r.records.length

/-- Fixed-size records, arrays initialized by charged slot writes, and the
counted runtime give linear bounds in the side and occupied-square count. -/
theorem runSequence_bounds {side : ℕ} (ops : Array Operation) (hLength : ops.size ≤ 6 * side)
    (hBounds : ∀ op ∈ ops.toList, OperationInBounds side op) :
    let ans := runSequence side ops
    let Q := sequenceSquares side ops
    ans.steps ≤ 544 * Q + 9000 * (side + 1) ∧
      ans.out.words ≤ 2176 * Q + 36000 * (side + 1) := by
  intro ans Q
  let height := padHeight side
  let plan := build (fun i => ops[i]?) 0 height
  let walked := visit plan.out (firstRuntime plan.out height)
  let raw := walked.out.records.reverse
  let fresh := appendIsolated walked.out.store ops.size
  let complete := completeRecords walked.out.store.size raw
  have hSquare : plan.out.q = Q := q_eq_total (fun i => ops[i]?) 0 height
  have hNodes : plan.out.nodes = 2 * 2 ^ height - 1 := build_nodes (fun i => ops[i]?) 0 height
  have hPad : 2 ^ height ≤ 12 * side + 1 := padHeight_size side
  have hPlan := build_steps (fun i => ops[i]?) 0 height
  have hWalk := visit_steps plan.out _ (firstRuntime_length plan.out height)
  change plan.steps + 24 * plan.out.keys.length ≤ 24 * plan.out.q + 28 * plan.out.nodes at hPlan
  change walked.steps + 8 * plan.out.keys.length ≤ 520 * plan.out.q + 310 * plan.out.nodes at hWalk
  have hStore := visit_store_budget plan.out (firstRuntime plan.out height) (by
    intro v hv
    simp [firstRuntime] at hv)
  have hStoreSize : walked.out.store.size ≤ walked.steps := by
    have hSize := hStore.2
    change walked.out.store.size ≤ (#[] : Store).size + walked.steps at hSize
    simpa using hSize
  obtain ⟨hf,hOps,_,_,_⟩ := rawSequence ops hLength hBounds
  have hRawSize : raw.length = ops.size := by simpa [raw] using congrArg List.length hOps
  obtain ⟨_,_,_,hFreshSize,hFreshSteps,_⟩ := appendIsolated_spec walked.out.store ops.size hf hStore.1
  obtain ⟨hMap,_,hCompleteSteps⟩ := completeRecords_shape walked.out.store.size raw
  change fresh.out.size = walked.out.store.size + ops.size at hFreshSize
  change fresh.steps = 8 * ops.size + 4 at hFreshSteps
  change complete.out.map Prod.fst = raw.map Prod.fst at hMap
  change complete.steps = 12 * raw.length + 4 at hCompleteSteps
  have hCompleteSize : complete.out.length = ops.size := by simpa using congrArg List.length (hMap.trans hOps)
  constructor
  · change plan.steps + walked.steps + fresh.steps + complete.steps + 16 * 2 ^ height +
      16 * raw.length + 16 ≤ _
    omega
  · change 4 * fresh.out.size + 4 * complete.out.length ≤ _
    omega

/-- Space for all intermediate fixed-size cells and all slots allocated by
the word-RAM instruction ledger. Reserving each allocation for the whole
execution bounds the peak by the same asymptotic expression. -/
theorem runSequence_workspace {side : ℕ} (ops : Array Operation) (hLength : ops.size ≤ 6 * side)
    (hBounds : ∀ op ∈ ops.toList, OperationInBounds side op) (allocation : List ℕ)
    (hInstructions : allocation.length ≤ (runSequence side ops).steps)
    (hCell : ∀ words ∈ allocation, words ≤ 64) :
    allocation.sum ≤ 34816 * sequenceSquares side ops + 576000 * (side + 1) := by
  have hWords := EmptySparseSpace.regionWords_bounds_allocations allocation hInstructions hCell
  have hTime := (runSequence_bounds ops hLength hBounds).1
  unfold EmptySparseSpace.regionWords at hWords
  omega

end ConvexLean.CutSchedule.OfflineTimeTree
