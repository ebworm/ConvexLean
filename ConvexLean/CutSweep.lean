import ConvexLean.CutGraphSchedule
import ConvexLean.OfflineLeaf

/-! Execute consecutive cut operations with the range-aggregate DAG.
    The baseline uses individual segment-tree paths. The execution
    specification also applies to the shared offline traversal. -/
namespace ConvexLean.CutSchedule.CutSweep

open Cost (Counted)
open QueryAggregates
open QueryAggregates.OfflineGaps (attachArrival attachArrival_sound attachArrival_steps)
open QueryAggregates.SegmentQueries (Tree present slice intervalQuery writeFresh)

structure State where
  store : Store
  keys : Tree

def State.Valid (s : State) : Prop := Forward s.store ∧ s.keys.Valid s.store

def emptyKeys : ℕ → Tree
  | 0 => .leaf none
  | h+1 => let child := emptyKeys h; .branch (2 ^ h) none child child

theorem emptyKeys_contents (h : ℕ) : (emptyKeys h).contents = List.replicate (2 ^ h) none := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change (emptyKeys h).contents ++ (emptyKeys h).contents = _
    rw [ih, Nat.pow_succ, Nat.mul_two, List.replicate_add]

theorem emptyKeys_height (h : ℕ) : (emptyKeys h).height = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [emptyKeys, Tree.height, ih, max_self]

private theorem present_emptyKeys (h : ℕ) : present (emptyKeys h).contents = ∅ := by
  rw [emptyKeys_contents]
  simp [present, List.filterMap_replicate]

theorem emptyKeys_valid (g : Store) (h : ℕ) : (emptyKeys h).Valid g := by
  induction h with
  | zero => simp [emptyKeys, Tree.Valid, present, OptionalMatches]
  | succ h ih =>
    refine ⟨?_, ih, ih, ?_, ?_⟩
    · simp [emptyKeys_contents]
    · rw [present_emptyKeys]
      simp
    · change present ((emptyKeys h).contents ++ (emptyKeys h).contents) = ∅
      simp [present_emptyKeys]

def empty (h : ℕ) : State := ⟨#[], emptyKeys h⟩

theorem empty_valid (h : ℕ) : (empty h).Valid := by
  refine ⟨?_, emptyKeys_valid _ _⟩
  rintro a b ⟨h, _⟩
  simp [empty] at h

structure Executed where
  state : State
  node : Option ℕ

def execute (s : State) : Operation → Counted Executed
  | .write _ key _ =>
    let a := writeFresh s.store s.keys key
    ⟨⟨⟨a.out.1, a.out.2⟩, some s.store.size⟩, a.steps + 4⟩
  | .query _ lo hi =>
    let a := intervalQuery s.store s.keys lo hi
    let b := attachArrival a.out.1 a.out.2
    ⟨⟨⟨b.out.1, s.keys⟩, b.out.2⟩, a.steps + b.steps⟩

structure StepSound (before : State) (op : Operation) (after : Executed) : Prop where
  growth : Extends before.store after.state.store
  valid : after.state.Valid
  height : after.state.keys.height = before.keys.height
  details : match op with
    | .write _ key _ => after.node = some before.store.size ∧
      after.state.keys.contents = before.keys.replace key (some before.store.size) ∧
      Matches after.state.store {before.store.size} before.store.size
    | .query _ lo hi => after.state.keys = before.keys ∧
      OptionalMatches after.state.store (present (slice before.keys.contents lo hi)) after.node

theorem execute_sound (s : State) (h : s.Valid) (op : Operation) :
    StepSound s op (execute s op).out ∧ (execute s op).steps ≤ 40 * s.keys.height + 52 := by
  cases op with
  | write y k first =>
    let a := writeFresh s.store s.keys k
    obtain ⟨hW, hCost⟩ := QueryAggregates.SegmentQueries.writeFresh_verified h.1 h.2 k
    have hP : Extends (s.store.push ⟨true, []⟩) a.out.1 := by
      change Extends (s.store.push ⟨true, []⟩) (QueryAggregates.SegmentQueries.writeAt
        (s.store.push ⟨true, []⟩) s.keys k s.store.size).out.1
      have hn := matches_fresh_output s.store h.1
      have hp := forward_push (entry := ⟨true, []⟩) h.1 (by simp)
      have he := Extends.push s.store ⟨true, []⟩
      have hFresh : s.store.size ∉ present s.keys.contents := fun hv =>
        (Nat.lt_irrefl _ (Tree.Valid.output h.2 hv).1)
      exact (QueryAggregates.SegmentQueries.writeAt_sound hp (h.2.extend he hp) hn hFresh k).growth
    refine ⟨⟨hW.growth, ⟨hW.forward, hW.valid⟩, hW.height, rfl, hW.contents,
      (matches_fresh_output _ h.1).extend hP hW.forward⟩, ?_⟩
    simp only [execute]
    omega
  | query y lo hi =>
    let a := intervalQuery s.store s.keys lo hi
    have hA := QueryAggregates.SegmentQueries.interval_sound h.1 h.2 lo hi
    have hCost := QueryAggregates.SegmentQueries.interval_steps s.store s.keys lo hi
    have hB := attachArrival_sound hA.forward hA.tracks
    let b := attachArrival a.out.1 a.out.2
    refine ⟨⟨hA.growth.trans hB.growth, ⟨hB.forward, h.2.extend (hA.growth.trans hB.growth) hB.forward⟩,
      rfl, rfl, hB.paths⟩, ?_⟩
    exact (Nat.add_le_add hCost (attachArrival_steps a.out.1 a.out.2)).trans (by omega)

structure Finished where
  state : State
  nodes : List (Option ℕ)

def run (s : State) : List Operation → Counted Finished
  | [] => ⟨⟨s, []⟩, 4⟩
  | op :: rest =>
    let a := execute s op
    let r := run a.out.state rest
    ⟨⟨r.out.state, a.out.node :: r.out.nodes⟩, a.steps + r.steps + 4⟩

inductive History : State → List Operation → Finished → Prop
  | nil (s : State) : History s [] ⟨s, []⟩
  | cons {s m : State} {op : Operation} {rest : List Operation} {out : Finished} {node : Option ℕ} :
      StepSound s op ⟨m, node⟩ → History m rest out → History s (op :: rest) ⟨out.state, node :: out.nodes⟩

theorem run_verified (s : State) (h : s.Valid) (ops : List Operation) :
    let r := run s ops
    History s ops r.out ∧ Extends s.store r.out.state.store ∧ r.out.state.Valid ∧
      r.steps ≤ (40 * s.keys.height + 56) * ops.length + 4 := by
  induction ops generalizing s with
  | nil => exact ⟨.nil s, Extends.refl _, h, by simp [run]⟩
  | cons op rest ih =>
    let a := execute s op
    let r := run a.out.state rest
    obtain ⟨hA, hCost⟩ := execute_sound s h op
    obtain ⟨hR, hExt, hValid, hSteps⟩ := ih a.out.state hA.valid
    refine ⟨History.cons hA hR, hA.growth.trans hExt, hValid, ?_⟩
    rw [hA.height] at hSteps
    change a.steps + r.steps + 4 ≤ (40 * s.keys.height + 56) * (rest.length+1) + 4
    calc
      _ ≤ (40 * s.keys.height + 52) + ((40 * s.keys.height + 56) * rest.length + 4) + 4 :=
        Nat.add_le_add_right (Nat.add_le_add hCost hSteps) 4
      _ = _ := by rw [Nat.mul_succ]; omega

theorem History.growth {s : State} {ops : List Operation} {out : Finished} (h : History s ops out) :
    Extends s.store out.state.store := by
  induction h with
  | nil => exact Extends.refl _
  | cons hStep _ ih => exact hStep.growth.trans ih

theorem History.step_at {s : State} {ops : List Operation} {out : Finished} (h : History s ops out)
    (i : ℕ) {op : Operation} (hOp : ops[i]? = some op) :
    ∃ before after, History s (ops.take i) ⟨before, out.nodes.take i⟩ ∧
      StepSound before op ⟨after, (out.nodes[i]?).getD none⟩ ∧ Extends after.store out.state.store := by
  induction h generalizing i with
  | nil => simp at hOp
  | @cons s middle o rest out node hStep hRest ih =>
    cases i with
    | zero =>
      have he : o = op := by simpa using hOp
      subst op
      exact ⟨s, middle, .nil s, hStep, hRest.growth⟩
    | succ i =>
      have hOp' : rest[i]? = some op := by simpa using hOp
      obtain ⟨before, after, hPrefix, hNth, hGrowth⟩ := ih i hOp'
      exact ⟨before, after, .cons hStep hPrefix, hNth, hGrowth⟩

theorem run_query_paths (s : State) (hS : s.Valid) (ops : List Operation) (i y lo hi : ℕ)
    (hOp : ops[i]? = some (.query y lo hi)) :
    let out := (run s ops).out
    ∃ before, History s (ops.take i) ⟨before, out.nodes.take i⟩ ∧
      OptionalMatches out.state.store (present (slice before.keys.contents lo hi)) ((out.nodes[i]?).getD none) := by
  intro out
  obtain ⟨hH, _, hValid, _⟩ := run_verified s hS ops
  obtain ⟨before, _, hPrefix, hStep, he⟩ := hH.step_at i hOp
  exact ⟨before, hPrefix, hStep.details.2.extend he hValid.1⟩

end ConvexLean.CutSchedule.CutSweep
