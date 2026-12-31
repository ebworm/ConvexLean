import ConvexLean.ExplicitCutFamily
import ConvexLean.CompactLabeledGraph
import ConvexLean.EmptySparseSpace

/-! The general ordered X-graph constructor, with a complete input edge list
    and a compact topologically numbered result. -/
namespace ConvexLean.DyadicCuts.ExplicitClique

open Cost (Counted)
open OrderedGraph CutSchedule PathRepresentation
open SparseCutRuns

variable {n H : ℕ}

structure Result (G : OrderedGraph (Fin n)) where
  size : ℕ
  indexed : DagDP.Indexed size
  graph : LabeledDAG (Fin size) (Fin n)
  adjacency : ∀ a b, graph.arc a b ↔ indexed.Arc a b
  ranked : ∀ a, graph.rank a = a.val
  language : graph.Represents G.Clique
  unambiguous : graph.Unambiguous
  direct : graph.arc graph.source graph.sink

private def emptyIndex : DagDP.Indexed 2 where
  successors i := if i = 0 then [1] else []
  advances := by
    intro a b h
    by_cases he : a = 0
    · simp [he] at h
      subst a
      subst b
      decide
    · simp [he] at h
  successors_nodup i := by by_cases he : i = 0 <;> simp [he]

private theorem emptyIndex_arc {a b : Fin 2} : emptyIndex.Arc a b ↔ a = 0 ∧ b = 1 := by
  by_cases h : a = 0 <;> simp [DagDP.Indexed.Arc,emptyIndex,h]

private def emptyGraph : LabeledDAG (Fin 2) (Fin n) where
  arc := emptyIndex.Arc
  rank := Fin.val
  advances := emptyIndex.advances
  label := fun _ => none
  source := 0
  sink := 1
  source_ne_sink := by decide
  source_empty := rfl
  sink_empty := rfl

private theorem emptyGraph_path {xs : List (Fin 2)} (h : (emptyGraph (n := n)).Path xs) : xs = [1] := by
  have hWalk {a b : Fin 2} {zs : List (Fin 2)} (walk : Walk emptyIndex.Arc a b zs) :
      (a = b ∧ zs = []) ∨ (a = 0 ∧ b = 1 ∧ zs = [1]) := by
    induction walk with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons he _ ih =>
      obtain ⟨rfl,rfl⟩ := emptyIndex_arc.mp he
      rcases ih with ⟨rfl,rfl⟩ | ⟨he,_,_⟩
      · exact Or.inr ⟨rfl,rfl,rfl⟩
      · exact ((by decide : (1 : Fin 2) ≠ 0) he).elim
  rcases hWalk h with ⟨he,_⟩ | ⟨_,_,he⟩
  · exact ((by decide : (0 : Fin 2) ≠ 1) he).elim
  · exact he

private def emptyResult (G : OrderedGraph (Fin n)) (h0 : n = 0) : Result G where
  size := 2
  indexed := emptyIndex
  graph := emptyGraph
  adjacency := fun _ _ => Iff.rfl
  ranked := fun _ => rfl
  language word := by
    have he : word = [] := by
      cases word with
      | nil => rfl
      | cons a _ => exact (Nat.not_lt_zero a.val (h0 ▸ a.isLt)).elim
    subst word
    exact ⟨fun _ => .nil, fun _ => ⟨[1], .cons (emptyIndex_arc.mpr ⟨rfl,rfl⟩) (.nil _),rfl⟩⟩
  unambiguous _ _ hx hy _ := (emptyGraph_path hx).trans (emptyGraph_path hy).symm
  direct := emptyIndex_arc.mpr ⟨rfl,rfl⟩

variable {G : OrderedGraph (Fin n)}

theorem lastBound {F : CutFamily G H} (hB : ∀ i, CutValuesBounded (F.arrays i)) :
    ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side :=
  fun i _ _ h => (hB i).lastTotal h

theorem internalBound {F : CutFamily G H} (hB : ∀ i, CutValuesBounded (F.arrays i)) :
    ∀ i x r, x < (F.arrays i).side → (F.arrays i).r x = some r → r < (F.arrays i).side :=
  fun i _ _ hx hr => (hB i).internalLeft hx hr

private theorem arena_eq {F : CutFamily G H}
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (q : SparseLiveAssembly.Prepared H)
    (hq : q = (SparseLiveAssembly.prepare F hG fallback test).out) :
    (arenaNodes n q).length = 2+q.offsets.total+n+
      SparseEntryTable.volume n q.ports.rightPorts+SparseEntryTable.volume n q.ports.leftPorts := by
  have hTotal : q.offsets.total = (q.runs.map fun r => r.runtime.store.size).sum := by
    rw [hq]
    unfold SparseLiveAssembly.prepare SparsePortOffsets.build
    rw [SparsePortOffsets.fill_total,Nat.zero_add]
  have hL : (q.runs.flatMap auxNodes).length = q.offsets.total := by
    rw [List.flatMap_def,List.length_flatten,List.map_map,hTotal]
    simp [Function.comp_def,auxNodes]
  have hR : ((List.range n).flatMap (localNodes q.ports)).length = n+
      SparseEntryTable.volume n q.ports.rightPorts+SparseEntryTable.volume n q.ports.leftPorts := by
    have hRange : List.ofFn (fun v : Fin n => v.val) = List.range n := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [List.getElem_ofFn]
    rw [← hRange,List.flatMap_def,List.length_flatten,List.map_map,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,localNodes,List.length_append,List.length_singleton,List.length_map,
      List.length_range,Lists.inputs,Lists.outputs,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,SparseEntryTable.volume]
    rfl
  simp only [arenaNodes,List.length_append,List.length_cons,List.length_nil,hL,hR]
  omega

private def test {F : CutFamily G H} (logs : Array ℕ) (a b : Fin n) : Counted Bool :=
  SparseCutAdjacency.testMeasured F logs a b

private theorem test_spec (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (logs : Array ℕ) (hLogs : logs = (SparseCutAdjacency.logarithms (2^H)).out) :
    ∀ a b, (test (F := F) logs a b).out = true ↔ G.edge a b := by
  intro a b
  unfold test SparseCutAdjacency.testMeasured
  rw [hLogs]
  exact SparseCutAdjacency.test_iff F hPad hX a b

noncomputable def fromFamily (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hB : ∀ i, CutValuesBounded (F.arrays i)) (fallback : Fin n) (logs : Array ℕ)
    (hLogs : logs = (SparseCutAdjacency.logarithms (2^H)).out) : Counted (Result G) := by
  let meter := test (F := F) logs
  let compare := fun a b => (meter a b).out
  let hG := lastBound hB
  let q := SparseMeasuredEntry.prepare F hG fallback meter
  have hq := SparseMeasuredEntry.prepare_out F hG fallback meter
  let layout := SparseLiveAssembly.layout F hPad hX hG fallback compare (test_spec F hPad hX logs hLogs)
  let arc := SparseCutRuns.assemble n true q.out.runs q.out.ports q.out.entry
  let phase := indexedPhase hG fallback compare q.out hq true layout
  let order := phase.order
  let D := order.labeled
  have hLang (word : List (Fin n)) : D.Spells word ↔ G.Clique word :=
    (order.labeled_spells word).trans ((indexedGraph_spells hG fallback compare q.out hq true layout hX word).trans
      (by simp [Accepts]))
  have hUnique : D.Unambiguous := by
    apply order.labeled_unambiguous
    intro xs ys hx hy he
    exact indexedGraph_unambiguous hG fallback compare q.out hq true layout hX hx hy he
  have hDirect : D.arc D.source D.sink := by
    apply order.labeled_direct
    change (Node.source,Node.sink) ∈ arc.out
    simp [arc,SparseCutRuns.assemble]
  exact ⟨⟨order.nodes.size,order.indexed,D,fun _ _ => Iff.rfl,fun _ => rfl,hLang,hUnique,hDirect⟩,
    q.steps+arc.steps+phase.run.steps+order.rows.steps+2*order.addresses.steps+
      32*(phase.nodes.length+q.out.runs.length+n)+28⟩

set_option maxHeartbeats 850000 in
theorem fromFamily_bounds (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hB : ∀ i, CutValuesBounded (F.arrays i)) (fallback : Fin n) (logs : Array ℕ)
    (hLogs : logs = (SparseCutAdjacency.logarithms (2^H)).out) :
    let D := fromFamily F hPad hX hB fallback logs hLogs
    let cap := (H+1)*2^H
    D.steps ≤ 7000000000*cap ∧ D.out.size ≤ 561003*cap ∧ D.out.indexed.arcCount ≤ 75000000*cap := by
  let cap := (H+1)*2^H
  let meter := test (F := F) logs
  let compare := fun a b => (meter a b).out
  let hG := lastBound hB
  let q := SparseMeasuredEntry.prepare F hG fallback meter
  have hq := SparseMeasuredEntry.prepare_out F hG fallback meter
  let layout := SparseLiveAssembly.layout F hPad hX hG fallback compare (test_spec F hPad hX logs hLogs)
  let arc := SparseCutRuns.assemble n true q.out.runs q.out.ports q.out.entry
  let phase := indexedPhase hG fallback compare q.out hq true layout
  let order := phase.order
  have hQ := SparseMeasuredEntry.prepare_steps F hG fallback meter 42 (fun _ _ => le_rfl)
  have hPrep := SparseLiveCosts.prepare_steps F hPad hX hG (internalBound hB) fallback compare
  change q.steps ≤ 43*(SparseLiveAssembly.prepare F hG fallback compare).steps at hQ
  change (SparseLiveAssembly.prepare F hG fallback compare).steps ≤ 57000000*cap at hPrep
  have hQ' : q.steps ≤ 2451000000*cap := hQ.trans ((Nat.mul_le_mul_left 43 hPrep).trans_eq (by ring))
  have hAssembly := SparseLiveCosts.assemble_steps F hPad hX hG (internalBound hB) fallback compare true
  change (SparseLiveAssembly.assemble F hG fallback compare true).steps ≤ 75000000*cap at hAssembly
  have hq' : q.out = (SparseLiveAssembly.prepare F hG fallback compare).out := hq
  have hArcOut : arc.out = (SparseLiveAssembly.assemble F hG fallback compare true).out := by
    simp only [arc, hq', SparseLiveAssembly.assemble]
  have hArcSteps : arc.steps ≤ 75000000*cap := by
    have hStep : arc.steps ≤ (SparseLiveAssembly.assemble F hG fallback compare true).steps := by
      simp only [arc, hq', SparseLiveAssembly.assemble]
      omega
    exact hStep.trans hAssembly
  have hLength : arc.out.length ≤ 75000000*cap := by
    rw [hArcOut]
    exact (SparseLiveCosts.assemble_length_le_steps F hG fallback compare true).trans hAssembly
  have hMass : SparseLiveCosts.footprint n q.out ≤ 561000*cap := by
    rw [hq]
    exact SparseLiveCosts.footprint_bound F hPad hX hG (internalBound hB) fallback compare
  have hPos : 0 < cap := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  have hWidth : 2^H ≤ cap := by dsimp [cap]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hN : n ≤ cap := hPad.trans hWidth
  have hNodes : phase.nodes.length ≤ 561003*cap := by
    have he := arena_eq hG fallback compare q.out hq
    change (arenaNodes n q.out).length ≤ _
    unfold SparseLiveCosts.footprint at hMass
    omega
  have hSize : order.nodes.size = phase.nodes.length := by
    change phase.run.out.toArray.size = phase.nodes.length
    simpa only [List.size_toArray] using phase.perm.length_eq
  have hRaw : phase.capacity ≤ 1683003*cap := by
    unfold SparseLiveCosts.footprint at hMass
    change 2+n+3*q.out.offsets.total ≤ _
    omega
  have hPhase : phase.phaseCapacity ≤ 5*cap := by
    change 2*2^H+3 ≤ _
    omega
  have hCuts : q.out.runs.length ≤ 561000*cap := by
    unfold SparseLiveCosts.footprint at hMass
    omega
  have hArrange := phase.steps
  change phase.run.steps+order.rows.steps ≤
    52*arc.out.length+48*phase.nodes.length+8*phase.phaseCapacity+4*phase.capacity+40 at hArrange
  have hAddr : order.addresses.steps = 12*phase.nodes.length+4+4*phase.capacity := by
    calc
      _ = 12*order.nodes.size+4+4*order.capacity := by
        simp [ArcList.BoundedOrder.addresses,CutSchedule.bucket,CutSchedule.scatter_steps]
      _ = _ := congrArg (fun k => 12*k+4+4*phase.capacity) hSize
  have hCount : order.indexed.arcCount ≤ arc.out.length := order.arcCount_le
  refine ⟨?_,?_,hCount.trans hLength⟩
  · change q.steps+arc.steps+phase.run.steps+order.rows.steps+2*order.addresses.steps+
      32*(phase.nodes.length+q.out.runs.length+n)+28 ≤ 7000000000*cap
    rw [hAddr]
    omega
  · change order.nodes.size ≤ 561003*cap
    exact hSize.trans_le hNodes

noncomputable def run (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (es : List (ExplicitCrossing.Edge n)) (hList : ExplicitCrossing.Complete G es) : Counted (Result G) :=
  if h0 : n = 0 then ⟨emptyResult G h0,8⟩
  else
    let H := n.log2+1
    let cut := ExplicitCrossing.prepare H hX Nat.lt_log2_self.le es hList
    let logs := SparseCutAdjacency.logarithms (2^H)
    let graph := fromFamily cut.out Nat.lt_log2_self.le hX
      (ExplicitCrossing.prepare_bounded hX Nat.lt_log2_self.le es hList) ⟨0,Nat.pos_of_ne_zero h0⟩ logs.out rfl
    ⟨graph.out,cut.steps+logs.steps+graph.steps+8⟩

set_option maxHeartbeats 500000 in
theorem run_bounds (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (es : List (ExplicitCrossing.Edge n)) (hList : ExplicitCrossing.Complete G es) :
    let D := run G hX es hList
    let cap := (n+1)*(n.log2+2)
    64*es.length ≤ D.steps ∧ D.steps ≤ 64*es.length+15000000000*cap ∧
      D.out.size ≤ 1122006*cap ∧ D.out.indexed.arcCount ≤ 150000000*cap := by
  dsimp only
  by_cases h0 : n = 0
  · have hRun : run G hX es hList = ⟨emptyResult G h0,8⟩ := by simp only [run,dif_pos h0]
    rw [hRun]
    subst n
    have hech : es = [] := by
      cases es with
      | nil => rfl
      | cons e _ => exact (Fin.elim0 e.1)
    subst es
    change 0 ≤ 8 ∧ 8 ≤ 15000000000*2 ∧ 2 ≤ 1122006*2 ∧ emptyIndex.arcCount ≤ 150000000*2
    decide
  · let H := n.log2+1
    let cut := ExplicitCrossing.prepare H hX Nat.lt_log2_self.le es hList
    let logs := SparseCutAdjacency.logarithms (2^H)
    let graph := fromFamily cut.out Nat.lt_log2_self.le hX
      (ExplicitCrossing.prepare_bounded hX Nat.lt_log2_self.le es hList) ⟨0,Nat.pos_of_ne_zero h0⟩ logs.out rfl
    have hRun : run G hX es hList = ⟨graph.out,cut.steps+logs.steps+graph.steps+8⟩ := by
      simp only [run,dif_neg h0,graph,cut,logs,H]
    rw [hRun]
    let cap := (n+1)*(n.log2+2)
    have hGrid : 2^H ≤ 2*n := by
      dsimp [H]
      rw [Nat.pow_succ,Nat.mul_comm 2 n]
      exact Nat.mul_le_mul_right _ (Nat.log2_self_le h0)
    have hPadCost : (H+1)*2^H ≤ 2*cap := by
      have he := Nat.mul_le_mul_left (H+1) (hGrid.trans (Nat.mul_le_mul_left 2 (Nat.le_succ n)))
      exact he.trans_eq (by dsimp [cap,H]; ring)
    have hCap : n+1 ≤ cap := Nat.le_mul_of_pos_right _ (by omega)
    have hPos : 0 < cap := Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hRead : 64*es.length ≤ cut.steps := by
      dsimp only [cut,ExplicitCrossing.prepare,ExplicitCrossing.hierarchy]
      rw [ExplicitCrossing.fill_steps]
      omega
    have hCut := ExplicitCrossing.prepare_steps_input hX es hList
    change cut.steps ≤ 64*es.length+880*cap at hCut
    have hLogs : logs.steps = 12*2^H+4 := SparseCutAdjacency.logarithms_steps _
    obtain ⟨hSteps,hSize,hArcs⟩ := fromFamily_bounds cut.out Nat.lt_log2_self.le hX
      (ExplicitCrossing.prepare_bounded hX Nat.lt_log2_self.le es hList) ⟨0,Nat.pos_of_ne_zero h0⟩ logs.out rfl
    change graph.steps ≤ 7000000000*((H+1)*2^H) at hSteps
    change graph.out.size ≤ 561003*((H+1)*2^H) at hSize
    change graph.out.indexed.arcCount ≤ 75000000*((H+1)*2^H) at hArcs
    change 64*es.length ≤ cut.steps+logs.steps+graph.steps+8 ∧
      cut.steps+logs.steps+graph.steps+8 ≤ 64*es.length+15000000000*cap ∧
      graph.out.size ≤ 1122006*cap ∧ graph.out.indexed.arcCount ≤ 150000000*cap
    refine ⟨by omega,by omega,?_,?_⟩
    · exact hSize.trans ((Nat.mul_le_mul_left _ hPadCost).trans_eq (by ring))
    · exact hArcs.trans ((Nat.mul_le_mul_left _ hPadCost).trans_eq (by ring))

/-- The streaming edge updates reuse the two dense arrays and keep only
    the input cursor and a single update live. All other allocations are
    charged in a single region by its counted instructions. -/
def scanWords (H : ℕ) : ℕ := 2*H*2^H+2^H+32

theorem edge_update_words (logs : Array ℕ) (width : ℕ)
    (e : ExplicitCrossing.Edge n) (T : ExplicitCrossing.Table) :
    let next := ExplicitCrossing.add logs width e T
    next.first.size+next.last.size+logs.size+32 = T.first.size+T.last.size+logs.size+32 := by
  simp only [ExplicitCrossing.add,ExplicitCrossing.put_size]

theorem edge_scan_words (logs : Array ℕ) (width : ℕ) (es : List (ExplicitCrossing.Edge n))
    (T : ExplicitCrossing.Table) (fee : ℕ) :
    let next := (ExplicitCrossing.scatter logs width es T fee).out
    next.first.size+next.last.size+logs.size+32 = T.first.size+T.last.size+logs.size+32 := by
  induction es generalizing T fee with
  | nil => rfl
  | cons e es ih =>
    dsimp only [ExplicitCrossing.scatter]
    exact (ih (ExplicitCrossing.add logs width e T) (fee+64)).trans (edge_update_words logs width e T)

theorem fill_words {n H : ℕ} (hPad : n ≤ 2^H) (es : List (ExplicitCrossing.Edge n)) :
    (ExplicitCrossing.fill H es).out.first.size+(ExplicitCrossing.fill H es).out.last.size+
      (SparseCutAdjacency.logarithms (2^H)).out.size+32 = scanWords H := by
  have h := ExplicitCrossing.fill_valid hPad es
  rw [h.first_size,h.last_size,SparseCutAdjacency.logarithms_size,scanWords]
  ring

noncomputable def spaceRun (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (es : List (ExplicitCrossing.Edge n)) (hList : ExplicitCrossing.Complete G es) :
    EmptySparseSpace.SpaceRun (Result G) :=
  let result := run G hX es hList
  ⟨result,scanWords (n.log2+1)+EmptySparseSpace.regionWords (result.steps-64*es.length)⟩

theorem spaceRun_contains (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (es : List (ExplicitCrossing.Edge n)) (hList : ExplicitCrossing.Complete G es) (allocation : List ℕ)
    (hCount : allocation.length ≤ (run G hX es hList).steps-64*es.length)
    (hCell : ∀ words ∈ allocation, words ≤ 64) :
    scanWords (n.log2+1)+allocation.sum ≤ (spaceRun G hX es hList).words :=
  Nat.add_le_add_left (EmptySparseSpace.regionWords_bounds_allocations allocation hCount hCell) _

theorem spaceRun_words (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (es : List (ExplicitCrossing.Edge n)) (hList : ExplicitCrossing.Complete G es) :
    (spaceRun G hX es hList).words ≤ 1000000000000*((n+1)*(n.log2+2)) := by
  let cap := (n+1)*(n.log2+2)
  let H := n.log2+1
  have hGrid : 2^H ≤ 2*(n+1) := by
    dsimp [H]
    cases n with
    | zero => decide
    | succ n =>
      rw [Nat.pow_succ,Nat.mul_comm 2 (n+1+1)]
      exact Nat.mul_le_mul_right _ ((Nat.log2_self_le (Nat.succ_ne_zero n)).trans (Nat.le_succ _))
  have hWork : H*2^H ≤ 2*cap := by
    calc
      _ ≤ H*(2*(n+1)) := Nat.mul_le_mul_left _ hGrid
      _ = 2*((n+1)*H) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp [H]; omega))
  have hN : n+1 ≤ cap := Nat.le_mul_of_pos_right _ (by omega)
  have hP : 0 < cap := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hRegion : (run G hX es hList).steps-64*es.length ≤ 15000000000*cap := by
    have hStep := (run_bounds G hX es hList).2.1
    change (run G hX es hList).steps ≤ 64*es.length+15000000000*cap at hStep
    omega
  change 2*H*2^H+2^H+32+64*((run G hX es hList).steps-64*es.length) ≤ 1000000000000*cap
  rw [Nat.mul_assoc 2 H (2^H)]
  omega

theorem run_verified (G : OrderedGraph (Fin n)) (hX : G.Capped)
    (es : List (ExplicitCrossing.Edge n)) (hList : ExplicitCrossing.Complete G es) :
    let program := spaceRun G hX es hList
    let graph := program.run.out
    let cap := (n+1)*(n.log2+2)
    graph.graph.Represents G.Clique ∧ graph.graph.Unambiguous ∧
      program.run.steps ≤ 64*es.length+15000000000*cap ∧
      program.words ≤ 1000000000000*cap ∧
      graph.size ≤ 1122006*cap ∧ graph.indexed.arcCount ≤ 150000000*cap := by
  obtain ⟨_,hSteps,hNodes,hArcs⟩ := run_bounds G hX es hList
  let graph := (run G hX es hList).out
  exact ⟨graph.language,graph.unambiguous,hSteps,spaceRun_words G hX es hList,hNodes,hArcs⟩

end ConvexLean.DyadicCuts.ExplicitClique

