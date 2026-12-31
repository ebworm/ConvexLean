import ConvexLean.EmptyTriangleQueues
import ConvexLean.MonotoneHoleRow
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! One sparse length layer for a right-anchored empty-polygon count. Each
    edge has one shared address in the incoming and outgoing incidence rows. -/
namespace ConvexLean.EmptyTriangleSparseLayer

open Cost (Counted)
open EmptyTriangleQueues (Incidence State)
open scoped BigOperators

variable {n : Nat}

private def save : List (Incidence n) → List Nat → Array Nat → Counted (Array Nat)
  | e::edges, v::values, table =>
    let later := save edges values (table.setIfInBounds e.2 v)
    ⟨later.out,later.steps+12⟩
  | _, _, table => ⟨table,4⟩

private theorem save_map (edges : List (Incidence n)) (f : Incidence n → Nat) (table : Array Nat) :
    (save edges (edges.map f) table).out = edges.foldl (fun acc e => acc.setIfInBounds e.2 (f e)) table ∧
      (save edges (edges.map f) table).steps = 12*edges.length+4 := by
  induction edges generalizing table with
  | nil => exact ⟨rfl,rfl⟩
  | cons e edges ih =>
    obtain ⟨hOut,hTime⟩ := ih (table.setIfInBounds e.2 (f e))
    refine ⟨hOut,?_⟩
    simp only [List.map_cons, save, List.length_cons, hTime]
    omega

abbrev Turn (n : Nat) := Fin n → Fin n → Fin n → Bool

def accepts (turn : Turn n) (middle : Fin n) (incoming outgoing : Incidence n) : Bool :=
  decide (middle < outgoing.1) && turn incoming.1 middle outgoing.1

def rowValue (s : State n) (turn : Turn n) (previous : Array Nat) (base : Nat)
    (middle : Fin n) (incoming : Incidence n) : Nat :=
  base + (((s.outgoing.get middle).filter (accepts turn middle incoming)).map (fun e => previous.getD e.2 0)).sum

def row (s : State n) (turn : Turn n) (previous : Array Nat) (base : Nat)
    (middle : Fin n) (table : Array Nat) : Counted (Array Nat) :=
  let incoming := s.incoming.get middle
  let outgoing := s.outgoing.get middle
  let values := MonotoneHoleRow.run (accepts turn middle) (fun e => previous.getD e.2 0) base incoming outgoing
  let written := save incoming values.out table
  ⟨written.out,values.steps+written.steps+12⟩

structure OrderedTests (s : State n) (turn : Turn n) : Prop where
  expanding : ∀ b, (s.incoming.get b).Pairwise
    (fun a a' => ∀ c, accepts turn b a c = true → accepts turn b a' c = true)
  prefixClosed : ∀ b a, a ∈ s.incoming.get b → (s.outgoing.get b).Pairwise
    (fun c c' => accepts turn b a c' = true → accepts turn b a c = true)

theorem row_ref (s : State n) (turn : Turn n) (h : OrderedTests s turn) (previous : Array Nat) (base : Nat)
    (middle : Fin n) (table : Array Nat) :
    (row s turn previous base middle table).out =
      (s.incoming.get middle).foldl (fun acc e => acc.setIfInBounds e.2 (rowValue s turn previous base middle e)) table ∧
    (row s turn previous base middle table).steps ≤
      36*(s.incoming.get middle).length+12*(s.outgoing.get middle).length+20 := by
  obtain ⟨hValues,hWork⟩ := MonotoneHoleRow.run_ref (accepts turn middle) (fun e => previous.getD e.2 0) base
    (s.incoming.get middle) (s.outgoing.get middle) (h.expanding middle) (h.prefixClosed middle)
  change _ = (s.incoming.get middle).map (rowValue s turn previous base middle) at hValues
  obtain ⟨hWrite,hWriteSteps⟩ := save_map (s.incoming.get middle) (rowValue s turn previous base middle) table
  refine ⟨by simpa only [row,hValues] using hWrite,?_⟩
  simp only [row,hValues,hWriteSteps]
  calc
    _ ≤ (24*(s.incoming.get middle).length+12*(s.outgoing.get middle).length+4)+
        (12*(s.incoming.get middle).length+4)+12 := Nat.add_le_add_right (Nat.add_le_add_right hWork _) _
    _ = _ := by omega

def rows (s : State n) (turn : Turn n) (previous : Array Nat) (base : Nat) :
    List (Fin n) → Array Nat → Counted (Array Nat)
  | [], table => ⟨table,4⟩
  | b::bs, table =>
    let here := row s turn previous base b table
    let later := rows s turn previous base bs here.out
    ⟨later.out,here.steps+later.steps+8⟩

private theorem rows_ref (s : State n) (turn : Turn n) (h : OrderedTests s turn) (previous : Array Nat) (base : Nat)
    (middles : List (Fin n)) (table : Array Nat) :
    (rows s turn previous base middles table).out =
      middles.foldl (fun acc b =>
        (s.incoming.get b).foldl (fun acc e => acc.setIfInBounds e.2 (rowValue s turn previous base b e)) acc) table ∧
    (rows s turn previous base middles table).steps ≤
      36*(middles.map fun b => (s.incoming.get b).length).sum+
        12*(middles.map fun b => (s.outgoing.get b).length).sum+28*middles.length+4 := by
  induction middles generalizing table with
  | nil => simp [rows]
  | cons b bs ih =>
    let here := row s turn previous base b table
    let later := rows s turn previous base bs here.out
    have ⟨hHere,hHereSteps⟩ := row_ref s turn h previous base b table
    have ⟨hLater,hLaterSteps⟩ := ih here.out
    change here.out = _ at hHere
    change later.out = _ at hLater
    change here.steps ≤ _ at hHereSteps
    change later.steps ≤ _ at hLaterSteps
    refine ⟨?_,?_⟩
    · change later.out = _
      simp only [List.foldl_cons, hLater, hHere]
    · change here.steps+later.steps+8 ≤ _
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Read the previous layer and write the current layer in dense edge slots. -/
def layer (s : State n) (turn : Turn n) (previous : Array Nat) (base : Nat) : Counted (Array Nat) :=
  let table := Array.replicate s.nextId 0
  let result := rows s turn previous base (List.finRange n) table
  ⟨result.out,result.steps+16*s.nextId+8*n+8⟩

theorem layer_ref (s : State n) (turn : Turn n) (h : OrderedTests s turn) (previous : Array Nat) (base : Nat) :
    (layer s turn previous base).out =
      (List.finRange n).foldl (fun acc b =>
        (s.incoming.get b).foldl (fun acc e => acc.setIfInBounds e.2 (rowValue s turn previous base b e)) acc)
        (Array.replicate s.nextId 0) ∧
    (layer s turn previous base).steps ≤
      36*(∑ b : Fin n, (s.incoming.get b).length)+12*(∑ b : Fin n, (s.outgoing.get b).length)+
        16*s.nextId+36*n+12 := by
  have ⟨hOut,hSteps⟩ := rows_ref s turn h previous base (List.finRange n) (Array.replicate s.nextId 0)
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange n), ← List.sum_toFinset _ (List.nodup_finRange n), hAll] at hSteps
  simp only [List.length_finRange] at hSteps
  refine ⟨hOut, ?_⟩
  simp only [layer]
  omega

theorem reported_layer_rate (turn : Turn n) (h : OrderedTests (EmptyTriangleQueues.report turn).out turn)
    (previous : Array Nat) (base : Nat) :
    let s := (EmptyTriangleQueues.report turn).out
    (layer s turn previous base).steps ≤ 64*s.edges.length+36*n+12 := by
  have hWork := (layer_ref _ turn h previous base).2
  obtain ⟨hIn,hOut⟩ := EmptyTriangleQueues.report_incidence_volume turn
  rw [hIn,hOut,(EmptyTriangleQueues.report_incidence_ids turn).1] at hWork
  change _ ≤ 64*(EmptyTriangleQueues.report turn).out.edges.length+36*n+12
  omega

private theorem set_get (table : Array Nat) {id : Nat} (w : Nat × Nat) (hId : id < table.size) :
    (table.setIfInBounds w.1 w.2).getD id 0 = if id = w.1 then w.2 else table.getD id 0 := by
  have hNew : id < (table.setIfInBounds w.1 w.2).size := by simpa using hId
  by_cases he : id = w.1
  · subst id
    rw [← Array.getElem_eq_getD (h := hNew), Array.getElem_setIfInBounds_self]
    simp
  · rw [← Array.getElem_eq_getD (h := hNew), Array.getElem_setIfInBounds_ne hId (Ne.symm he),
      ← Array.getElem_eq_getD (h := hId), ite_eq_right he]

private theorem fold_set_get (ws : List (Nat × Nat)) (table : Array Nat) {id value : Nat}
    (hId : id < table.size) (hValue : ∀ w ∈ ws, w.1 = id → w.2 = value) :
    (ws.foldl (fun a w => a.setIfInBounds w.1 w.2) table).getD id 0 =
      if id ∈ ws.map Prod.fst then value else table.getD id 0 := by
  induction ws generalizing table with
  | nil => simp
  | cons w ws ih =>
    let next := table.setIfInBounds w.1 w.2
    have hNextId : id < next.size := by simpa [next] using hId
    rw [List.foldl_cons, ih next hNextId (fun x hx => hValue x (List.mem_cons_of_mem _ hx))]
    change (if id ∈ ws.map Prod.fst then value else next.getD id 0) = _
    by_cases hh : id ∈ ws.map Prod.fst
    · simp [hh]
    · rw [ite_eq_right hh, show next.getD id 0 = _ from set_get table w hId]
      by_cases he : id = w.1
      · simp [he, hValue w List.mem_cons_self he.symm]
      · simp [he,hh]

/-- Reading the written slot of any reported edge gives the geometric
    recurrence for that edge, with no alias between different edges. -/
theorem reported_layer_at (turn : Turn n) (h : OrderedTests (EmptyTriangleQueues.report turn).out turn)
    (previous : Array Nat) (base : Nat) (a b : Fin n) (id : Nat)
    (hEdge : (a,id) ∈ (EmptyTriangleQueues.report turn).out.incoming.get b) :
    ((layer (EmptyTriangleQueues.report turn).out turn previous base).out).getD id 0 =
      rowValue (EmptyTriangleQueues.report turn).out turn previous base b (a,id) := by
  let s := (EmptyTriangleQueues.report turn).out
  let writes := (List.finRange n).flatMap fun k =>
    (s.incoming.get k).map fun e => (e.2,rowValue s turn previous base k e)
  let table := Array.replicate s.nextId 0
  have hRef : (layer s turn previous base).out = writes.foldl (fun acc w => acc.setIfInBounds w.1 w.2) table := by
    rw [(layer_ref s turn h previous base).1]
    simp [writes,table,List.foldl_flatMap,List.foldl_map]
  have hTrace := (EmptyTriangleQueues.incoming_id_iff turn a b id).mp hEdge
  have hId : id < table.size := by
    have hLt := EmptyTriangleQueues.stamp_lt hTrace
    simpa [table,s,(EmptyTriangleQueues.report_incidence_ids turn).1] using hLt
  have hWrite : (id,rowValue s turn previous base b (a,id)) ∈ writes :=
    List.mem_flatMap.mpr ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨(a,id), hEdge, rfl⟩⟩
  have hValue (x : Nat × Nat) (hx : x ∈ writes) (hAt : x.1 = id) :
      x.2 = rowValue s turn previous base b (a,id) := by
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨a',id'⟩,ha',rfl⟩ := List.mem_map.mp hk
    change id' = id at hAt
    subst id'
    have hOther := (EmptyTriangleQueues.incoming_id_iff turn a' k id).mp ha'
    have hPair := EmptyTriangleQueues.stamp_unique_edge hOther hTrace
    rcases Prod.mk.inj hPair with ⟨rfl,rfl⟩
    rfl
  change ((layer s turn previous base).out).getD id 0 = _
  rw [hRef, fold_set_get writes table hId hValue, ite_eq_left (List.mem_map.mpr ⟨_,hWrite,rfl⟩)]

private theorem fold_set_size (ws : List (Nat × Nat)) (table : Array Nat) :
    (ws.foldl (fun acc w => acc.setIfInBounds w.1 w.2) table).size = table.size := by
  induction ws generalizing table with
  | nil => rfl
  | cons w ws ih => simp [List.foldl_cons,ih]

theorem row_size (s : State n) (turn : Turn n) (h : OrderedTests s turn) (previous : Array Nat) (base : Nat)
    (middle : Fin n) (table : Array Nat) : (row s turn previous base middle table).out.size = table.size := by
  rw [(row_ref s turn h previous base middle table).1]
  simpa [List.foldl_map] using fold_set_size
    ((s.incoming.get middle).map fun e => (e.2,rowValue s turn previous base middle e)) table

theorem reported_row_access (turn : Turn n) (h : OrderedTests (EmptyTriangleQueues.report turn).out turn)
    (previous : Array Nat) (base : Nat) (middle : Fin n) (table : Array Nat)
    (hSize : table.size = (EmptyTriangleQueues.report turn).out.nextId)
    (a b : Fin n) (id : Nat) (hEdge : (a,id) ∈ (EmptyTriangleQueues.report turn).out.incoming.get b) :
    (row (EmptyTriangleQueues.report turn).out turn previous base middle table).out.getD id 0 =
      if middle = b then rowValue (EmptyTriangleQueues.report turn).out turn previous base b (a,id)
      else table.getD id 0 := by
  let s := (EmptyTriangleQueues.report turn).out
  let ws := (s.incoming.get middle).map fun e => (e.2,rowValue s turn previous base middle e)
  have hRef : (row s turn previous base middle table).out = ws.foldl (fun acc w => acc.setIfInBounds w.1 w.2) table := by
    rw [(row_ref s turn h previous base middle table).1]
    simp [ws,List.foldl_map]
  have hTrace := (EmptyTriangleQueues.incoming_id_iff turn a b id).mp hEdge
  have hId : id < table.size := by
    rw [hSize,(EmptyTriangleQueues.report_incidence_ids turn).1]
    exact EmptyTriangleQueues.stamp_lt hTrace
  have hSame (w : Nat × Nat) (hw : w ∈ ws) (he : w.1 = id) :
      middle = b ∧ w.2 = rowValue s turn previous base b (a,id) := by
    obtain ⟨⟨a',id'⟩,ha',rfl⟩ := List.mem_map.mp hw
    change id' = id at he
    subst id'
    have hStamp := (EmptyTriangleQueues.incoming_id_iff turn a' middle id).mp ha'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (EmptyTriangleQueues.stamp_unique_edge hStamp hTrace)
    exact ⟨rfl,rfl⟩
  have hMem : id ∈ ws.map Prod.fst ↔ middle = b := by
    constructor
    · rintro hw
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hw
      exact (hSame w hw he).1
    · intro he
      subst middle
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨(a,id),hEdge,rfl⟩,rfl⟩
  change (row s turn previous base middle table).out.getD id 0 = _
  rw [hRef,fold_set_get ws table hId (fun w hw he => (hSame w hw he).2)]
  by_cases he : middle = b <;> simp [hMem,he,s]

end ConvexLean.EmptyTriangleSparseLayer
