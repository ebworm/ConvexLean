import ConvexLean.OfflineTimeTree
import ConvexLean.OfflineLeaf
import ConvexLean.OfflineSelect
import ConvexLean.CutSweep

/-! Counted depth-first execution of the offline time tree. The state
    carries the current key blocks, the gap aggregates and the append-only
    query DAG. Records are collected in reverse chronological order. -/
namespace ConvexLean.CutSchedule.OfflineTimeTree

open Cost (Counted)
open QueryAggregates QueryAggregates.OfflineGaps

structure Runtime where
  store : Store
  pieces : List Piece
  records : List (Operation × Option ℕ)

private def idle (s : Runtime) : Counted Runtime := ⟨s, 4⟩

def record (s : Runtime) (op : Operation) (g : Store) (a : Option ℕ) : Runtime :=
  ⟨g, s.pieces, (op, a) :: s.records⟩

def runLeaf (s : Runtime) (op : Option Operation) : Counted Runtime :=
  match op, s.pieces with
  | some (o@(.write _ key _)), [.gap a, .block i (.leaf _), .gap b] =>
    if i = key then
      let ans := installLeaf s.store key a b
      ⟨⟨ans.out.1, ans.out.2, (o, some s.store.size) :: s.records⟩, ans.steps + 8⟩
    else idle s
  | some (o@(.query _ lo hi)), [.gap _, .block i (.leaf a), .gap _] =>
    if lo = i ∧ hi = i + 1 then
      let ans := attachArrival s.store a
      ⟨record s o ans.out.1 ans.out.2, ans.steps + 8⟩
    else idle s
  | some (o@(.query _ lo hi)), [.gap _, .block i (.leaf a), .gap m, .block j (.leaf b), .gap _] =>
    if lo = i ∧ hi = j + 1 then
      let ans := queryEndpoints s.store a m b
      ⟨record s o ans.out.1 ans.out.2, ans.steps + 8⟩
    else idle s
  | _, _ => idle s

theorem runLeaf_steps (s : Runtime) (op : Option Operation) : (runLeaf s op).steps ≤ 44 := by
  unfold runLeaf
  split
  · split <;> simp [installLeaf, idle]
  · split
    · exact (Nat.add_le_add_right (attachArrival_steps _ _) 8).trans (by decide)
    · simp [idle]
  · split
    · exact Nat.add_le_add_right (queryEndpoints_steps _ _ _ _) 8
    · simp [idle]
  · simp [idle]

theorem runLeaf_length (s : Runtime) (op : Option Operation) :
    (runLeaf s op).out.pieces.length = s.pieces.length := by
  unfold runLeaf
  split
  · split <;> simp_all [installLeaf, idle]
  · split <;> rfl
  · split <;> rfl
  · rfl

def visit : Tree → Runtime → Counted Runtime
  | .leaf op, s => runLeaf s op
  | .fork _ l r, s =>
    let dl := refineListed s.store l.keys s.pieces
    let l' := visit l ⟨dl.out.1, dl.out.2, s.records⟩
    let ul := restore l'.out.store s.pieces (blocks l'.out.pieces)
    let dr := refineListed ul.out.store r.keys ul.out.pieces
    let r' := visit r ⟨dr.out.1, dr.out.2, l'.out.records⟩
    let ur := restore r'.out.store ul.out.pieces (blocks r'.out.pieces)
    ⟨⟨ur.out.store, ur.out.pieces, r'.out.records⟩,
      dl.steps + l'.steps + ul.steps + dr.steps + r'.steps + ur.steps +
        4 * l'.out.pieces.length + 4 * r'.out.pieces.length + 16⟩

theorem visit_pieces_length (t : Tree) (s : Runtime) :
    (visit t s).out.pieces.length = s.pieces.length := by
  cases t with
  | leaf op => exact runLeaf_length s op
  | fork k l r => simp only [visit, restore_length]

/-- The complete implementation visits each time node once. Preparation
    and restoration of both children cost a constant per stored piece. -/
theorem visit_steps (t : Tree) (s : Runtime) (h : s.pieces.length ≤ 2 * t.keys.length + 1) :
    (visit t s).steps + 8 * t.keys.length ≤ 520 * t.q + 310 * t.nodes := by
  induction t generalizing s with
  | leaf op =>
    have h := runLeaf_steps s op
    simp only [visit, Tree.q, Tree.nodes, Tree.keys]
    omega
  | fork k l r ihL ihR =>
    let dl := refineListed s.store l.keys s.pieces
    let l' := visit l ⟨dl.out.1, dl.out.2, s.records⟩
    let ul := restore l'.out.store s.pieces (blocks l'.out.pieces)
    let dr := refineListed ul.out.store r.keys ul.out.pieces
    let r' := visit r ⟨dr.out.1, dr.out.2, l'.out.records⟩
    let ur := restore r'.out.store ul.out.pieces (blocks r'.out.pieces)
    have hDL : dl.steps ≤ 82 * s.pieces.length + 8 := refineListed_steps _ _ _
    have hUL : ul.steps ≤ 36 * s.pieces.length + 4 := restore_steps _ _ _
    have hULen : ul.out.pieces.length = s.pieces.length := restore_length _ _ _
    have hDR : dr.steps ≤ 82 * s.pieces.length + 8 := (refineListed_steps _ _ _).trans_eq (by rw [hULen])
    have hUR : ur.steps ≤ 36 * s.pieces.length + 4 := (restore_steps _ _ _).trans_eq (by rw [hULen])
    have hDL' : dl.out.2.length ≤ 2 * l.keys.length + 1 := refineListed_length_le _ _ _
    have hDR' : dr.out.2.length ≤ 2 * r.keys.length + 1 := refineListed_length_le _ _ _
    have hL := ihL ⟨dl.out.1, dl.out.2, s.records⟩ hDL'
    have hR := ihR ⟨dr.out.1, dr.out.2, l'.out.records⟩ hDR'
    have hLL : l'.out.pieces.length = dl.out.2.length := visit_pieces_length _ _
    have hRL : r'.out.pieces.length = dr.out.2.length := visit_pieces_length _ _
    change l'.steps + 8 * l.keys.length ≤ 520 * l.q + 310 * l.nodes at hL
    change r'.steps + 8 * r.keys.length ≤ 520 * r.q + 310 * r.nodes at hR
    change s.pieces.length ≤ 2 * k.length + 1 at h
    change dl.steps + l'.steps + ul.steps + dr.steps + r'.steps + ur.steps +
      4 * l'.out.pieces.length + 4 * r'.out.pieces.length + 16 + 8 * k.length ≤
      520 * (k.length + l.q + r.q) + 310 * (l.nodes + r.nodes + 1)
    omega

def padHeight (side : ℕ) : ℕ := if side = 0 then 0 else (6 * side - 1).log2 + 1

theorem padHeight_fits (side : ℕ) : 6 * side ≤ 2 ^ padHeight side := by
  by_cases hs : side = 0
  · simp [hs]
  · have h := Nat.lt_log2_self (n := 6 * side - 1)
    simp only [padHeight, ite_eq_right hs]
    omega

theorem padHeight_size (side : ℕ) : (2 : ℕ) ^ padHeight side ≤ 12 * side + 1 := by
  by_cases hs : side = 0
  · simp [padHeight, hs]
  · have hn : 6 * side - 1 ≠ 0 := by omega
    have h := Nat.log2_self_le hn
    simp only [padHeight, ite_eq_right hs, Nat.pow_succ]
    omega

def firstRuntime (t : Tree) (height : ℕ) : Runtime :=
  ⟨#[], if t.keys.isEmpty then [.gap none] else
    [.gap none, .block 0 (CutSweep.emptyKeys height), .gap none], []⟩

theorem firstRuntime_length (t : Tree) (height : ℕ) :
    (firstRuntime t height).pieces.length ≤ 2 * t.keys.length + 1 := by
  by_cases h : t.keys.isEmpty = true
  · simp [firstRuntime, h]
  · have hn : 0 < t.keys.length := List.length_pos_of_ne_nil (fun he => h (by simp [he]))
    simp [firstRuntime, h]
    omega

def cutPlan (A : Arrays) : Counted Tree :=
  let ops := (program A).out.toArray
  build (fun i => ops[i]?) 0 (padHeight A.side)

def runCut (A : Arrays) : Counted Runtime :=
  let ops := program A
  let tree := cutPlan A
  let ran := visit tree.out (firstRuntime tree.out (padHeight A.side))
  ⟨ran.out, ops.steps + 4 * ops.out.length + tree.steps + 16 * 2 ^ padHeight A.side + ran.steps⟩

theorem runCut_steps (A : Arrays) : (runCut A).steps ≤
    544 * (cutPlan A).out.q + 8664 * A.side + 712 := by
  let ops := program A
  let h := padHeight A.side
  let plan := cutPlan A
  let ran := visit plan.out (firstRuntime plan.out h)
  have hOps : ops.steps ≤ 336 * A.side + 20 := program_steps_le A
  have hSize : ops.out.length ≤ 6 * A.side := program_length_le A
  have hPow : 2 ^ h ≤ 12 * A.side + 1 := padHeight_size A.side
  have hPlan := build_steps (fun i => ops.out.toArray[i]?) 0 h
  change plan.steps + 24 * plan.out.keys.length ≤ 24 * plan.out.q + 28 * plan.out.nodes at hPlan
  have hNodes : plan.out.nodes = 2 * 2 ^ h - 1 := build_nodes (fun i => ops.out.toArray[i]?) 0 h
  have hRun := visit_steps plan.out _ (firstRuntime_length plan.out h)
  change ran.steps + 8 * plan.out.keys.length ≤ 520 * plan.out.q + 310 * plan.out.nodes at hRun
  change ops.steps + 4 * ops.out.length + plan.steps + 16 * 2 ^ h + ran.steps ≤
    544 * plan.out.q + 8664 * A.side + 712
  omega

end ConvexLean.CutSchedule.OfflineTimeTree
