import ConvexLean.VisibleArrays
import ConvexLean.OfflineStoreBudget
import ConvexLean.OfflineTrace

/-! Execute the suffix queries using the occupied-cell range sweep and
    evaluate the resulting aggregates numerically. -/

namespace ConvexLean.CutSchedule.VisibleSweep

open Cost (Counted)
open QueryAggregates QueryAggregates.OfflineGaps
open OfflineTimeTree

def height (A : Arrays) : ℕ := padHeight A.side

def planned (ops : List Operation) (h : ℕ) : Counted OfflineTimeTree.Tree :=
  let indexed := ops.toArray
  build (fun i => indexed[i]?) 0 h

def cutPlan (A : Arrays) (first : ℕ → ℕ) : Counted OfflineTimeTree.Tree :=
  planned (VisibleArrays.program A first).out (height A)

def readQueries (values : Array ℕ) (records : List (Operation × Option ℕ)) : List (ℕ × ℕ) :=
  records.filterMap fun
    | (.write .., _) => none
    | (.query y _ _, node) => some (y, VisibleTotals.read values node)

def run (A : Arrays) (first : ℕ → ℕ) : Counted (List (ℕ × ℕ)) :=
  let ops := VisibleArrays.program A first
  let plan := planned ops.out (height A)
  let sweep := visit plan.out (firstRuntime plan.out (height A))
  let values := VisibleTotals.totals sweep.out.store
  ⟨readQueries values.out sweep.out.records.reverse,
    ops.steps + 4 * ops.out.length + plan.steps + 16 * 2 ^ height A + sweep.steps +
      values.steps + 16 * sweep.out.records.length + 4⟩

private theorem filterMap_getElem_take (xs : List α) (n : ℕ) :
    ((List.range n).filterMap (fun i => xs[i]?)) = xs.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.filterMap_cons, List.filterMap_nil]
    by_cases h : n < xs.length
    · rw [List.getElem?_eq_getElem h, List.take_succ_eq_append_getElem h]
    · rw [List.getElem?_eq_none (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp

theorem cutPlan_operations (A : Arrays) (first : ℕ → ℕ) :
    (cutPlan A first).out.operations = (VisibleArrays.program A first).out := by
  have hLen := VisibleArrays.program_length_le A first
  have hPad := padHeight_fits A.side
  have hFits : (VisibleArrays.program A first).out.length ≤ 2 ^ height A :=
    hLen.trans ((by omega : 2 * A.side ≤ 6 * A.side).trans hPad)
  unfold cutPlan planned
  rw [build_operations, ← List.range_eq_range']
  simpa [List.take_of_length_le hFits] using
    filterMap_getElem_take (VisibleArrays.program A first).out (2 ^ height A)

private theorem nth_mem {ops : List Operation} {i : ℕ} {op : Operation} (he : ops.toArray[i]? = some op) :
    op ∈ ops := by
  have he' : ops[i]? = some op := by simpa using he
  exact List.mem_of_getElem? he'

private theorem wellOp {A : Arrays} {first : ℕ → ℕ} {op : Operation}
    (ho : op ∈ (VisibleArrays.program A first).out) : WellOp (some op) := by
  cases op with
  | write => trivial
  | query y lo hi =>
    obtain ⟨_, _, last, _, hl, _, rfl⟩ := VisibleArrays.program_query_iff.mp ho
    exact Nat.lt_succ_of_le hl

private theorem key_bound {A : Arrays} {first : ℕ → ℕ} {op : Operation}
    (ho : op ∈ (VisibleArrays.program A first).out) {k : ℕ} (hk : k ∈ keysAt (some op)) : k < A.side := by
  cases op with
  | write y key b =>
    obtain ⟨_, _, h, _⟩ := VisibleArrays.program_write_iff.mp ho
    have he : k = key := by simpa [keysAt] using hk
    exact he ▸ h
  | query y lo hi =>
    obtain ⟨_, _, last, _, hlo, hHi, rfl⟩ := VisibleArrays.program_query_iff.mp ho
    simp [keysAt, squash_mem, min_eq_left hlo, max_eq_right hlo] at hk
    rcases hk with rfl | rfl <;> omega

theorem plan_good (A : Arrays) (first : ℕ → ℕ) :
    Plan (height A) (cutPlan A first).out ∧
      keys (firstRuntime (cutPlan A first).out (height A)).pieces = (cutPlan A first).out.keys := by
  let indexed := (VisibleArrays.program A first).out.toArray
  let H := height A
  let t := (cutPlan A first).out
  have hOp (i : ℕ) : WellOp indexed[i]? := by
    cases he : indexed[i]? with
    | none => trivial
    | some op => exact wellOp (nth_mem he)
  have hPlan : Plan H t := build_plan (fun i => indexed[i]?) 0 H hOp
  have hKey₀ : ∀ j ∈ t.keys, j = 0 := by
    intro j hj
    obtain ⟨i, _, _, key, hk, hDiv⟩ := (build_keys (fun i => indexed[i]?) 0 H j).mp hj
    cases he : indexed[i]? with
    | none => simp [he, keysAt] at hk
    | some op =>
      have hk' : key ∈ keysAt (some op) := by simpa only [he] using hk
      have hKey := key_bound (nth_mem he) hk'
      have hSize : A.side ≤ 2 ^ H := (show A.side ≤ 6 * A.side by omega).trans (padHeight_fits A.side)
      exact hDiv.symm.trans (Nat.div_eq_of_lt (hKey.trans_le hSize))
  refine ⟨hPlan, ?_⟩
  change keys (firstRuntime t H).pieces = t.keys
  cases hList : t.keys with
  | nil => simp [firstRuntime, hList, keys]
  | cons a as =>
    have ha : a = 0 := hKey₀ a (hList.symm ▸ List.mem_cons_self)
    have hEmpty : as = [] := by
      cases as with
      | nil => rfl
      | cons b bs =>
        have hb : b = 0 := hKey₀ b (hList.symm ▸ (by simp))
        have ho := hPlan.ordered
        rw [hList] at ho
        exact (((List.pairwise_cons.mp ho).1 b (by simp)).ne (ha.trans hb.symm)).elim
    simp [firstRuntime, hList, ha, hEmpty, keys]

theorem visit_records (A : Arrays) (first : ℕ → ℕ) :
    let plan := (cutPlan A first).out
    let sweep := visit plan (firstRuntime plan (height A))
    sweep.out.records.reverse.map Prod.fst = (VisibleArrays.program A first).out := by
  dsimp only
  obtain ⟨hPlan, hKeys⟩ := plan_good A first
  obtain ⟨_, _, hRecords⟩ := visit_trace hPlan (firstRuntime (cutPlan A first).out (height A))
    (firstRuntime_frame _ _) hKeys
  change (visit _ _).out.records.map Prod.fst = (cutPlan A first).out.operations.reverse ++ [] at hRecords
  rw [List.map_reverse, hRecords, List.append_nil, List.reverse_reverse, cutPlan_operations]

theorem run_steps (A : Arrays) (first : ℕ → ℕ) :
    (run A first).steps ≤ 25504 * (cutPlan A first).out.q + 366000 * A.side + 30400 := by
  let ops := VisibleArrays.program A first
  let H := height A
  let plan := cutPlan A first
  let t := plan.out
  let sweep := visit t (firstRuntime t H)
  let values := VisibleTotals.totals sweep.out.store
  have hLen : ops.out.length ≤ 2 * A.side := VisibleArrays.program_length_le A first
  have hOps : ops.steps ≤ 60 * A.side + 12 := VisibleArrays.program_steps_le A first
  have hPow : 2 ^ H ≤ 12 * A.side + 1 := padHeight_size A.side
  have hPlan := build_steps (fun i => ops.out.toArray[i]?) 0 H
  change plan.steps + 24 * t.keys.length ≤ 24 * t.q + 28 * t.nodes at hPlan
  have hNodes : t.nodes = 2 * 2 ^ H - 1 := build_nodes (fun i => ops.out.toArray[i]?) 0 H
  have hVisit := visit_steps t _ (firstRuntime_length t H)
  change sweep.steps + 8 * t.keys.length ≤ 520 * t.q + 310 * t.nodes at hVisit
  have hb : VisibleTotals.Binary (firstRuntime t H).store := by intro _ h; simp [firstRuntime] at h
  have hStore := (visit_store_budget t (firstRuntime t H) hb).2
  change sweep.out.store.size ≤ 0 + sweep.steps at hStore
  have hValue : values.steps = 48 * sweep.out.store.size + 4 := VisibleTotals.totals_steps _
  have hRecords := congrArg List.length (visit_records A first)
  change (sweep.out.records.reverse.map Prod.fst).length = ops.out.length at hRecords
  simp only [List.length_map, List.length_reverse] at hRecords
  change ops.steps + 4 * ops.out.length + plan.steps + 16 * 2 ^ H + sweep.steps +
    values.steps + 16 * sweep.out.records.length + 4 ≤ 25504 * t.q + 366000 * A.side + 30400
  omega

def marks (A : Arrays) (first : ℕ → ℕ) : List OccupiedCells.Mark :=
  let indexed := (VisibleArrays.program A first).out.toArray
  OfflineTimeTree.marks (fun i => indexed[i]?) 0 (height A)

theorem run_steps_occupied (A : Arrays) (first : ℕ → ℕ) :
    (run A first).steps ≤ 25504 * OccupiedCells.total (height A) (marks A first) +
      366000 * A.side + 30400 := by
  have hEq : (cutPlan A first).out.q = OccupiedCells.total (height A) (marks A first) :=
    q_eq_total _ _ _
  rw [← hEq]
  exact run_steps A first

end ConvexLean.CutSchedule.VisibleSweep
