import ConvexLean.SparsePortRepresentatives
import ConvexLean.SparseCutOnlyEdges
import ConvexLean.SparsePortOffsets

/-! Mark the actual recorded endpoints of a cut sweep, propagate their
    IDs, and decode each chosen representative as a terrain vertex. -/

namespace ConvexLean.CutSchedule.SparseLivePorts

open Cost (Counted)
open DyadicCuts OfflineTimeTree SparseCutRuns SparsePortRepresentatives QueryAggregates PathRepresentation

abbrev Record := Operation × Option ℕ

def recordsAt (size : ℕ) (records : List Record) : Counted (Array (Option Operation)) :=
  let rows := bucket size (fun item => item.2.getD size) records
  ⟨rows.out.map (fun row => row.head?.map Prod.fst), rows.steps+12*size+4⟩

theorem recordsAt_steps (size : ℕ) (records : List Record) :
    (recordsAt size records).steps = 12*records.length+16*size+8 := by
  simp only [recordsAt,bucket,scatter_steps]
  omega

theorem recordAt_iff {size : ℕ} {records : List Record} {i : ℕ} (hi : i < size)
    (hN : (records.filterMap Prod.snd).Nodup) {op : Operation} :
    (recordsAt size records).out.getD i none = some op ↔ (op,some i) ∈ records := by
  let f := fun r : Record => r.2.getD size
  let a := (bucket size f records).out
  have ha : a.size = size := by simp [a,bucket,scatter_size]
  have hk : i < a.size := ha.symm ▸ hi
  have hm : i < (a.map (fun row => row.head?.map Prod.fst)).size := by simpa
  have hGet : (recordsAt size records).out.getD i none =
      ((records.filter fun r : Record => decide (f r = i)).head?).map Prod.fst := by
    change (a.map (fun row => row.head?.map Prod.fst)).getD i none = _
    rw [← Array.getElem_eq_getD (h := hm),Array.getElem_map,Array.getElem_eq_getD (h := hk),bucket_get _ _ _ hi]
  rw [hGet]
  constructor
  · intro h
    obtain ⟨⟨value,tag⟩,hHead,hValue⟩ := Option.map_eq_some_iff.mp h
    change value = op at hValue
    subst value
    obtain ⟨hMem,he⟩ := List.mem_filter.mp (List.mem_of_head? hHead)
    have hEq : tag = some i := by
      cases tag with
      | none =>
        have hBad : size = i := of_decide_eq_true he
        omega
      | some j =>
        have e : j = i := of_decide_eq_true he
        rw [e]
    exact hEq ▸ hMem
  · intro h
    let rs := records.filter fun r : Record => decide (f r = i)
    have hMem : (op,some i) ∈ rs := List.mem_filter.mpr ⟨h,by simp [f]⟩
    match eq : rs with
    | [] => simp at hMem
    | (first,tag) :: rest =>
      have hFront : (first,tag) ∈ rs := eq.symm ▸ List.mem_cons_self
      obtain ⟨hFound,he⟩ := List.mem_filter.mp hFront
      have hTag : tag = some i := by
        cases tag with
        | none =>
          have hBad : size = i := of_decide_eq_true he
          omega
        | some j =>
          have e : j = i := of_decide_eq_true he
          rw [e]
      have hOp := recorded_id_injective hN h (hTag ▸ hFound)
      change rs.head?.map Prod.fst = _
      rw [eq,← hOp]
      rfl

def isOutput : Option Operation → Bool
  | some (.write ..) => true
  | _ => false

def isInput : Option Operation → Bool
  | some (.query ..) => true
  | _ => false

structure Tagged (m : ℕ) where
  ops : Array (Option Operation)
  chosen : Selection m

def runCutTags (r : Runtime) (hF : Forward r.store) (hB : VisibleTotals.Binary r.store) :
    Counted (Tagged r.store.size) :=
  let ops := recordsAt r.store.size r.records
  let selected := choose r.store hF hB
    (fun i => isOutput (ops.out.getD i.val none)) (fun i => isInput (ops.out.getD i.val none))
  ⟨⟨ops.out,selected.out⟩,ops.steps+selected.steps+8⟩

theorem runCutTags_steps (r : Runtime) (hF : Forward r.store) (hB : VisibleTotals.Binary r.store) :
    (runCutTags r hF hB).steps ≤ 12*r.records.length+156*r.store.size+36 := by
  have hOps := recordsAt_steps r.store.size r.records
  let o := recordsAt r.store.size r.records
  let s := choose r.store hF hB (fun i => isOutput (o.out.getD i.val none)) (fun i => isInput (o.out.getD i.val none))
  have hs : s.steps ≤ 140*r.store.size+20 := choose_steps _ _ _ _ _
  change o.steps+s.steps+8 ≤ _
  change o.steps = 12*r.records.length+16*r.store.size+8 at hOps
  omega

theorem record_id_valid {A : Arrays} {op : Operation} {id : ℕ}
    (h : (op,some id) ∈ (runCut A).out.records) : id < (runCut A).out.store.size := by
  have hRecord := visit_record_ids (cutPlan A).out (firstRuntime (cutPlan A).out (padHeight A.side))
  obtain ⟨added,hAdded,_,hBounds⟩ := hRecord.issued
  change (runCut A).out.records = added ++ [] at hAdded
  rw [hAdded,List.append_nil] at h
  exact (hBounds id (List.mem_filterMap.mpr ⟨(op,some id),h,rfl⟩)).2

def ofCut (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side) :
    Counted (Tagged (runCut A).out.store.size) :=
  runCutTags (runCut A).out (runCut_replay A hG).forward (runCut_shape A).1

def outMate {H m : ℕ} (i : CutIndex H) (tags : Tagged m) (id : Fin m) : Option (AtVertex H) := do
  let target ← SparsePortRepresentatives.target tags.chosen id
  let op ← tags.ops.getD target.val none
  input i (op,some target.val)

def inMate {H m : ℕ} (i : CutIndex H) (tags : Tagged m) (id : Fin m) : Option (AtVertex H) := do
  let source ← SparsePortRepresentatives.source tags.chosen id
  let op ← tags.ops.getD source.val none
  output i (op,some source.val)

theorem outMate_spec {H : ℕ} (i : CutIndex H) (A : Arrays)
    (hG : ∀ y x, A.g y = some x → x < A.side)
    (id : Fin (runCut A).out.store.size) {p : AtVertex H}
    (h : outMate i (ofCut A hG).out id = some p) :
    ∃ y lo hi, p = ⟨base i+side i+y,p.port,.query y lo hi⟩ ∧ p.port.cut = i ∧
      (.query y lo hi,some p.port.id) ∈ (runCut A).out.records ∧
      ∃ path, Walk (Arc (runCut A).out.store) id.val p.port.id path := by
  unfold outMate at h
  obtain ⟨v,hV,hNext⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨op,hOp,hIn⟩ := Option.bind_eq_some_iff.mp hNext
  cases op with
  | write => simp [input] at hIn
  | query y lo hi =>
    obtain rfl := (Option.some.inj hIn).symm
    have hRecorded : (Operation.query y lo hi,some v.val) ∈ (runCut A).out.records :=
      (recordAt_iff v.isLt (runCut_record_ids A)).mp hOp
    obtain ⟨_,path,hw⟩ := target_spec _ _ _ _ hV
    exact ⟨y,lo,hi,rfl,rfl,hRecorded,_,walk_to_nat hw⟩

theorem inMate_spec {H : ℕ} (i : CutIndex H) (A : Arrays)
    (hG : ∀ y x, A.g y = some x → x < A.side)
    (id : Fin (runCut A).out.store.size) {p : AtVertex H}
    (h : inMate i (ofCut A hG).out id = some p) :
    ∃ t x flag, p = ⟨base i+x,p.port,.write t x flag⟩ ∧ p.port.cut = i ∧
      (.write t x flag,some p.port.id) ∈ (runCut A).out.records ∧
      ∃ path, Walk (Arc (runCut A).out.store) p.port.id id.val path := by
  unfold inMate at h
  obtain ⟨v,hV,hNext⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨op,hOp,hIn⟩ := Option.bind_eq_some_iff.mp hNext
  cases op with
  | query => simp [output] at hIn
  | write t x flag =>
    obtain rfl := (Option.some.inj hIn).symm
    have hRecorded : (Operation.write t x flag,some v.val) ∈ (runCut A).out.records :=
      (recordAt_iff v.isLt (runCut_record_ids A)).mp hOp
    obtain ⟨_,path,hw⟩ := source_spec _ _ _ _ hV
    exact ⟨t,x,flag,rfl,rfl,hRecorded,_,walk_to_nat hw⟩

theorem outMate_complete {H : ℕ} (i : CutIndex H) (A : Arrays)
    (hG : ∀ y x, A.g y = some x → x < A.side)
    (id : Fin (runCut A).out.store.size) {j y lo hi : ℕ} {path : List ℕ}
    (hQ : (Operation.query y lo hi,some j) ∈ (runCut A).out.records)
    (hPath : Walk (Arc (runCut A).out.store) id.val j path) :
    (outMate i (ofCut A hG).out id).isSome := by
  let tags := (ofCut A hG).out
  let j' : Fin (runCut A).out.store.size := ⟨j,record_id_valid hQ⟩
  have hQ' : tags.ops.getD j'.val none = some (.query y lo hi) :=
    (recordAt_iff j'.isLt (runCut_record_ids A)).mpr hQ
  obtain ⟨trace,hTrace⟩ := walk_to_fin hPath id.isLt j'.isLt
  have hTag : isInput (tags.ops.getD j'.val none) = true := by rw [hQ']; rfl
  obtain ⟨target,hTarget⟩ := Option.isSome_iff_exists.mp
    (target_complete (runCut_replay A hG).forward (runCut_shape A).1
      (fun i => isOutput (tags.ops.getD i.val none)) (fun i => isInput (tags.ops.getD i.val none)) hTrace hTag)
  obtain ⟨hMark,_,_⟩ := target_spec (runCut_replay A hG).forward (runCut_shape A).1 _ _ hTarget
  change isInput (tags.ops.getD target.val none) = true at hMark
  have he : ∃ y lo hi, tags.ops.getD target.val none = some (.query y lo hi) := by
    cases hOp : tags.ops.getD target.val none with
    | none => simp [hOp,isInput] at hMark
    | some op =>
      cases op with
      | write => simp [hOp,isInput] at hMark
      | query y lo hi => exact ⟨y,lo,hi,rfl⟩
  obtain ⟨y',lo',hi',hOp⟩ := he
  change SparsePortRepresentatives.target tags.chosen id = some target at hTarget
  change (outMate i tags id).isSome
  unfold outMate
  rw [hTarget]
  change ((tags.ops.getD target.val none).bind
    (fun op => input i (op,some target.val))).isSome = true
  rw [hOp]
  rfl

theorem inMate_complete {H : ℕ} (i : CutIndex H) (A : Arrays)
    (hG : ∀ y x, A.g y = some x → x < A.side)
    (id : Fin (runCut A).out.store.size) {j t x : ℕ} {flag : Bool} {path : List ℕ}
    (hW : (Operation.write t x flag,some j) ∈ (runCut A).out.records)
    (hPath : Walk (Arc (runCut A).out.store) j id.val path) :
    (inMate i (ofCut A hG).out id).isSome := by
  let tags := (ofCut A hG).out
  let j' : Fin (runCut A).out.store.size := ⟨j,record_id_valid hW⟩
  have hW' : tags.ops.getD j'.val none = some (.write t x flag) :=
    (recordAt_iff j'.isLt (runCut_record_ids A)).mpr hW
  obtain ⟨trace,hTrace⟩ := walk_to_fin hPath j'.isLt id.isLt
  have hTag : isOutput (tags.ops.getD j'.val none) = true := by rw [hW']; rfl
  obtain ⟨source,hSource⟩ := Option.isSome_iff_exists.mp
    (source_complete (runCut_replay A hG).forward (runCut_shape A).1
      (fun i => isOutput (tags.ops.getD i.val none)) (fun i => isInput (tags.ops.getD i.val none)) hTrace hTag)
  obtain ⟨hMark,_,_⟩ := source_spec (runCut_replay A hG).forward (runCut_shape A).1 _ _ hSource
  change isOutput (tags.ops.getD source.val none) = true at hMark
  have he : ∃ t x flag, tags.ops.getD source.val none = some (.write t x flag) := by
    cases hOp : tags.ops.getD source.val none with
    | none => simp [hOp,isOutput] at hMark
    | some op =>
      cases op with
      | query => simp [hOp,isOutput] at hMark
      | write t x flag => exact ⟨t,x,flag,rfl⟩
  obtain ⟨t',x',flag',hOp⟩ := he
  change SparsePortRepresentatives.source tags.chosen id = some source at hSource
  change (inMate i tags id).isSome
  unfold inMate
  rw [hSource]
  change ((tags.ops.getD source.val none).bind
    (fun op => output i (op,some source.val))).isSome = true
  rw [hOp]
  rfl

structure Mates (H : ℕ) where
  outs : Array (Option (AtVertex H))
  ins : Array (Option (AtVertex H))

def make {H : ℕ} (i : CutIndex H) (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side) :
    Counted (Mates H) :=
  let tags := ofCut A hG
  let outs := Array.ofFn (outMate i tags.out)
  let ins := Array.ofFn (inMate i tags.out)
  ⟨⟨outs,ins⟩,(runCut A).steps+tags.steps+40*(runCut A).out.store.size+8⟩

theorem make_out {H : ℕ} (i : CutIndex H) (A : Arrays)
    (hG : ∀ y x, A.g y = some x → x < A.side) (j : Fin (runCut A).out.store.size) :
    (make i A hG).out.outs.getD j.val none = outMate i (ofCut A hG).out j := by
  have hj : j.val < (make i A hG).out.outs.size := by simp [make]
  rw [← Array.getElem_eq_getD (h := hj)]
  simp [make]

theorem make_in {H : ℕ} (i : CutIndex H) (A : Arrays)
    (hG : ∀ y x, A.g y = some x → x < A.side) (j : Fin (runCut A).out.store.size) :
    (make i A hG).out.ins.getD j.val none = inMate i (ofCut A hG).out j := by
  have hj : j.val < (make i A hG).out.ins.size := by simp [make]
  rw [← Array.getElem_eq_getD (h := hj)]
  simp [make]

theorem make_steps {H : ℕ} (i : CutIndex H) (A : Arrays)
    (hG : ∀ y x, A.g y = some x → x < A.side) :
    (make i A hG).steps ≤ 197*(runCut A).steps+72*A.side+44 := by
  have hRep := runCutTags_steps (runCut A).out (runCut_replay A hG).forward (runCut_shape A).1
  have hStore := (runCut_shape A).2
  have hRecord := congrArg List.length (runCut_trace A hG)
  simp only [List.length_reverse,List.length_map] at hRecord
  have hProgram := program_length_le A
  change (runCut A).steps+(ofCut A hG).steps+40*(runCut A).out.store.size+8 ≤ _
  change (ofCut A hG).steps ≤ _ at hRep
  omega

def makeAll {H : ℕ} (tables : CutIndex H → Arrays)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side) : Counted (Array (Option (Mates H))) :=
  let cuts := VisibleHierarchy.cutList H
  let cutRows := cuts.map fun i => (i, make i (tables i) (hG i))
  let ls := bucket (2^H) (fun r => SparsePortOffsets.slot r.1) cutRows
  ⟨ls.out.map (fun row => row.head?.map fun r => r.2.out),
    (cutRows.map fun r => r.2.steps).sum+ls.steps+16*cuts.length+8*2^H+8⟩

theorem makeAll_lookup {H : ℕ} (tables : CutIndex H → Arrays)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side) (i : CutIndex H) :
    (makeAll tables hG).out.getD (SparsePortOffsets.slot i) none = some (make i (tables i) (hG i)).out := by
  let cuts := VisibleHierarchy.cutList H
  let cutRows := cuts.map fun j => (j, make j (tables j) (hG j))
  let bucketed := bucket (2^H) (fun r => SparsePortOffsets.slot r.1) cutRows
  have hi : SparsePortOffsets.slot i < 2^H := SparsePortOffsets.slot_lt i
  have hSize : bucketed.out.size = 2^H := by simp [bucketed,bucket,scatter_size]
  have hPos : SparsePortOffsets.slot i < bucketed.out.size := hSize.symm ▸ hi
  have hPos' : SparsePortOffsets.slot i <
      (bucketed.out.map (fun row => row.head?.map fun r => r.2.out)).size := by simpa
  change (bucketed.out.map (fun row => row.head?.map fun r => r.2.out)).getD (SparsePortOffsets.slot i) none = _
  rw [← Array.getElem_eq_getD (h := hPos'),Array.getElem_map,Array.getElem_eq_getD (h := hPos)]
  change (((bucket (2^H) _ cutRows).out.getD (SparsePortOffsets.slot i) []).head?).map _ = _
  rw [bucket_get _ _ _ hi]
  let row := cutRows.filter fun r => decide (SparsePortOffsets.slot r.1 = SparsePortOffsets.slot i)
  have hMem : (i,make i (tables i) (hG i)) ∈ row := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨i, VisibleHierarchy.cutList_mem i, rfl⟩, by simp⟩
  cases he : row with
  | nil => rw [he] at hMem; simp at hMem
  | cons r rs =>
    have hR : r ∈ row := he.symm ▸ List.mem_cons_self
    obtain ⟨hr,hSlot⟩ := List.mem_filter.mp hR
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    have e : j = i := SparsePortOffsets.slot_injective (of_decide_eq_true hSlot)
    subst j
    change row.head?.map (fun r => r.2.out) = _
    rw [he]
    rfl

def outputRepresentative {H : ℕ} (table : Array (Option (Mates H))) (p : AtVertex H) : Option (AtVertex H) := do
  let cut ← table.getD (SparsePortOffsets.slot p.port.cut) none
  cut.outs.getD p.port.id none

def inputRepresentative {H : ℕ} (table : Array (Option (Mates H))) (p : AtVertex H) : Option (AtVertex H) := do
  let cut ← table.getD (SparsePortOffsets.slot p.port.cut) none
  cut.ins.getD p.port.id none

private theorem mate_port_eq {H : ℕ} {p : AtVertex H} {i : CutIndex H} (h : p.port.cut = i) :
    p.port = ⟨i,p.port.id⟩ := by
  cases p with
  | mk v q op =>
    cases q
    simp_all

open OrderedGraph in
theorem output_match {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {v : Fin n} {p q : AtVertex H} (hp : p ∈ (prepare n F.arrays).out.2.leftPorts.getD v.val [])
    (hq : outputRepresentative (makeAll F.arrays hG).out p = some q) :
    ∃ u : Fin n, u.val = q.vertex ∧ SparseCutChoices.MatchedOutput F hPad v p u ∧
      q ∈ (prepare n F.arrays).out.2.rightPorts.getD u.val [] := by
  obtain ⟨hV,i,t,x,id,flag,hW,rfl⟩ := (prepare_out_mem F.arrays v.isLt).mp hp
  let A := F.arrays i
  let here : Fin (runCut A).out.store.size := ⟨id,record_id_valid hW⟩
  change ((makeAll F.arrays hG).out.getD (SparsePortOffsets.slot i) none).bind
    (fun row => row.outs.getD here.val none) = some q at hq
  rw [makeAll_lookup] at hq
  change (make i A (hG i)).out.outs.getD here.val none = some q at hq
  rw [make_out] at hq
  obtain ⟨y,lo,hi,hqV,hCut,hQ,path,hPath⟩ := outMate_spec i A (hG i) here hq
  have hQE : q = ⟨base i+side i+y,⟨i,q.port.id⟩,.query y lo hi⟩ :=
    hqV.trans (by rw [← mate_port_eq hCut])
  obtain ⟨hEdge,_,_,_⟩ := only_cut_edges (F.models i) (padNat_capped hX) (hG i) hW hQ hPath
  have hY : q.vertex < n := by
    obtain ⟨_,hYU,_⟩ := hEdge
    rw [show q.vertex = base i+side i+y from congrArg AtVertex.vertex hQE,← F.side_eq i]
    exact hYU
  let u : Fin n := ⟨q.vertex,hY⟩
  have hUMem : q ∈ (prepare n F.arrays).out.2.rightPorts.getD u.val [] :=
    (prepare_in_mem F.arrays u.isLt).mpr ⟨rfl,i,y,lo,hi,q.port.id,hQ,hQE⟩
  have hAux := local_path F.arrays hPath
  have hAux' : Walk (aux F.arrays) ⟨i,id⟩ q.port (path.map (Port.mk i)) := by
    rw [mate_port_eq hCut]
    exact hAux
  obtain ⟨he,hCode,_⟩ := only_edges_codes F hPad hX hG hp hUMem hAux'
  exact ⟨u,rfl,⟨he,hCode⟩,hUMem⟩

open OrderedGraph in
theorem input_match {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {v : Fin n} {p q : AtVertex H} (hp : p ∈ (prepare n F.arrays).out.2.rightPorts.getD v.val [])
    (hq : inputRepresentative (makeAll F.arrays hG).out p = some q) :
    ∃ u : Fin n, u.val = q.vertex ∧ SparseCutChoices.MatchedInput F hPad v p u ∧
      q ∈ (prepare n F.arrays).out.2.leftPorts.getD u.val [] := by
  obtain ⟨hV,i,y,lo,hi,id,hQ,rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp hp
  let A := F.arrays i
  let here : Fin (runCut A).out.store.size := ⟨id,record_id_valid hQ⟩
  change ((makeAll F.arrays hG).out.getD (SparsePortOffsets.slot i) none).bind
    (fun row => row.ins.getD here.val none) = some q at hq
  rw [makeAll_lookup] at hq
  change (make i A (hG i)).out.ins.getD here.val none = some q at hq
  rw [make_in] at hq
  obtain ⟨t,x,flag,hqV,hCut,hW,path,hPath⟩ := inMate_spec i A (hG i) here hq
  have hQE : q = ⟨base i+x,⟨i,q.port.id⟩,.write t x flag⟩ :=
    hqV.trans (by rw [← mate_port_eq hCut])
  obtain ⟨hEdge,_,_,_⟩ := only_cut_edges (F.models i) (padNat_capped hX) (hG i) hW hQ hPath
  have hXv : q.vertex < n := by
    rw [show q.vertex = base i+x from congrArg AtVertex.vertex hQE]
    exact hEdge.1
  let u : Fin n := ⟨q.vertex,hXv⟩
  have hUMem : q ∈ (prepare n F.arrays).out.2.leftPorts.getD u.val [] :=
    (prepare_out_mem F.arrays u.isLt).mpr ⟨rfl,i,t,x,q.port.id,flag,hW,hQE⟩
  have hAux := local_path F.arrays hPath
  have hAux' : Walk (aux F.arrays) q.port ⟨i,id⟩ (path.map (Port.mk i)) := by
    rw [mate_port_eq hCut]
    exact hAux
  obtain ⟨he,_,hCode⟩ := only_edges_codes F hPad hX hG hUMem hp hAux'
  exact ⟨u,rfl,⟨he,hCode⟩,hUMem⟩

open OrderedGraph in
theorem edge_survives {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {u v : Fin n} (he : G.edge u v) :
    let lists := (prepare n F.arrays).out.2
    let mates := (makeAll F.arrays hG).out
    ∃ p ∈ lists.leftPorts.getD u.val [], ∃ q ∈ lists.rightPorts.getD v.val [],
      (outputRepresentative mates p).isSome ∧ (inputRepresentative mates q).isSome ∧
        ∃! path, Walk (aux F.arrays) p.port q.port path := by
  intro lists mates
  obtain ⟨p,hp,q,hq,path,hPath,hUnique⟩ := edge_ports F hPad hG he
  refine ⟨p,hp,q,hq,?_,?_,⟨path,hPath,hUnique⟩⟩
  all_goals
    obtain ⟨_,i,t,x,id,flag,hW,rfl⟩ := (prepare_out_mem F.arrays u.isLt).mp hp
    obtain ⟨_,j,y,lo,hi,root,hQ,rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp hq
    obtain ⟨hIJ,_,hWalk,_⟩ := global_path F.arrays hPath
    change i = j at hIJ
    subst j
  · let start : Fin (runCut (F.arrays i)).out.store.size := ⟨id,record_id_valid hW⟩
    change (((makeAll F.arrays hG).out.getD (SparsePortOffsets.slot i) none).bind
      (fun row => row.outs.getD start.val none)).isSome
    rw [makeAll_lookup]
    change ((make i (F.arrays i) (hG i)).out.outs.getD start.val none).isSome
    rw [make_out]
    exact outMate_complete i (F.arrays i) (hG i) start hQ hWalk
  · let stop : Fin (runCut (F.arrays i)).out.store.size := ⟨root,record_id_valid hQ⟩
    change (((makeAll F.arrays hG).out.getD (SparsePortOffsets.slot i) none).bind
      (fun row => row.ins.getD stop.val none)).isSome
    rw [makeAll_lookup]
    change ((make i (F.arrays i) (hG i)).out.ins.getD stop.val none).isSome
    rw [make_in]
    exact inMate_complete i (F.arrays i) (hG i) stop hW hWalk

def keepOutput {H : ℕ} (mates : Array (Option (Mates H))) (p : AtVertex H) : Bool :=
  (outputRepresentative mates p).isSome

def keepInput {H : ℕ} (mates : Array (Option (Mates H))) (p : AtVertex H) : Bool :=
  (inputRepresentative mates p).isSome

def representativeRank {H n : ℕ} (fallback : Fin n) : Option (AtVertex H) → Fin n
  | none => fallback
  | some p => if h : p.vertex < n then ⟨p.vertex,h⟩ else fallback

theorem representativeRank_of {H n : ℕ} (fallback : Fin n) (p : AtVertex H) (v : Fin n)
    (h : v.val = p.vertex) : representativeRank fallback (some p) = v := by
  have hp : p.vertex < n := h ▸ v.isLt
  apply Fin.ext
  simp [representativeRank,hp,h]

open OrderedGraph in
theorem keepOutput_matched {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {v : Fin n} {p : AtVertex H} (hp : p ∈ (prepare n F.arrays).out.2.leftPorts.getD v.val [])
    (hKeep : keepOutput (makeAll F.arrays hG).out p = true) (fallback : Fin n) :
    SparseCutChoices.MatchedOutput F hPad v p
      (representativeRank fallback (outputRepresentative (makeAll F.arrays hG).out p)) := by
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hKeep
  obtain ⟨u,hu,hM,_⟩ := output_match F hPad hX hG hp hq
  rw [hq,representativeRank_of fallback q u hu]
  exact hM

open OrderedGraph in
theorem keepInput_matched {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {v : Fin n} {p : AtVertex H} (hp : p ∈ (prepare n F.arrays).out.2.rightPorts.getD v.val [])
    (hKeep : keepInput (makeAll F.arrays hG).out p = true) (fallback : Fin n) :
    SparseCutChoices.MatchedInput F hPad v p
      (representativeRank fallback (inputRepresentative (makeAll F.arrays hG).out p)) := by
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hKeep
  obtain ⟨u,hu,hM,_⟩ := input_match F hPad hX hG hp hq
  rw [hq,representativeRank_of fallback q u hu]
  exact hM

theorem makeAll_steps {H : ℕ} (tables : CutIndex H → Arrays)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    (hSide : ∀ i, (tables i).side = side i) :
    (makeAll tables hG).steps ≤ 197*(∑ i, (runCut (tables i)).steps)+144*(H*2^H)+12*2^H+12 := by
  let cuts := VisibleHierarchy.cutList H
  have hAll : cuts.toFinset = Finset.univ := by
    ext i
    simp [cuts,VisibleHierarchy.cutList_mem]
  have hSum (f : CutIndex H → ℕ) : (cuts.map f).sum = ∑ i, f i := by
    rw [← List.sum_toFinset _ (VisibleHierarchy.cutList_nodup H),hAll]
  have hLen : cuts.length ≤ (cuts.map (fun i => (tables i).side)).sum := by
    induction cuts with
    | nil => rfl
    | cons i is ih =>
      have hp : 0 < (tables i).side := by rw [hSide]; exact Nat.pow_pos (by decide)
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have hTotal : (cuts.map (fun i => (tables i).side)).sum ≤ H*2^H := by
    rw [hSum]
    simpa [hSide] using VisibleHierarchyCosts.cutList_side_budget H
  have hCost : (cuts.map fun i => (make i (tables i) (hG i)).steps).sum ≤
      ∑ i, (197*(runCut (tables i)).steps+72*(tables i).side+44) := by
    rw [hSum]
    exact Finset.sum_le_sum fun i _ => make_steps i (tables i) (hG i)
  have hCount : (∑ _ : CutIndex H, 44) = 44*cuts.length := by
    rw [← hSum]
    simp [Nat.mul_comm]
  have hSideSum : (∑ i, (tables i).side) ≤ H*2^H := by rwa [hSum] at hTotal
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hCount] at hCost
  simp only [makeAll,bucket,scatter_steps,List.length_map,List.map_map]
  change (cuts.map fun i => (make i (tables i) (hG i)).steps).sum +
    (12*cuts.length+4+4*2^H)+16*cuts.length+8*2^H+8 ≤ _
  omega

end ConvexLean.CutSchedule.SparseLivePorts
