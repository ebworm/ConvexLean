import ConvexLean.SparseLivePorts
import ConvexLean.SparseEntryTable
import ConvexLean.SparseAssembly

/-! Discharge the assembly's entry map by the measured representative
    passes, stable live-port filtering, and dense cursor table. -/

namespace ConvexLean.CutSchedule.SparseLiveAssembly

open Cost (Counted)
open DyadicCuts SparseCutRuns SparseLivePorts SparseCutChoices SparseEntryTable
open PathRepresentation OfflineTimeTree

variable {n H : ℕ} {G : OrderedGraph (Fin n)}

def prune (n : ℕ) (lists : Lists H) (mates : Array (Option (Mates H))) : Counted (Lists H) :=
  let ins := Array.ofFn fun v : Fin n => (lists.rightPorts.getD v.val []).filter (keepInput mates)
  let outs := Array.ofFn fun v : Fin n => (lists.leftPorts.getD v.val []).filter (keepOutput mates)
  ⟨⟨outs,ins⟩,4*volume n lists.leftPorts+4*volume n lists.rightPorts+8*n+4⟩

theorem prune_in (lists : Lists H) (mates : Array (Option (Mates H))) (v : Fin n) :
    (prune n lists mates).out.rightPorts.getD v.val [] =
      (lists.rightPorts.getD v.val []).filter (keepInput mates) := by
  have hv : v.val < (prune n lists mates).out.rightPorts.size := by simp [prune]
  rw [← Array.getElem_eq_getD (h := hv)]
  simp [prune]

theorem prune_out (lists : Lists H) (mates : Array (Option (Mates H))) (v : Fin n) :
    (prune n lists mates).out.leftPorts.getD v.val [] =
      (lists.leftPorts.getD v.val []).filter (keepOutput mates) := by
  have hv : v.val < (prune n lists mates).out.leftPorts.size := by simp [prune]
  rw [← Array.getElem_eq_getD (h := hv)]
  simp [prune]

def inputRank (fallback : Fin n) (mates : Array (Option (Mates H))) (p : AtVertex H) : Fin n :=
  representativeRank fallback (inputRepresentative mates p)

def outputRank (fallback : Fin n) (mates : Array (Option (Mates H))) (p : AtVertex H) : Fin n :=
  representativeRank fallback (outputRepresentative mates p)

structure Prepared (H : ℕ) where
  runs : List (Result H)
  ports : Lists H
  offsets : SparsePortOffsets.Layout
  entries : Array (Option ℕ)

def Prepared.entry (prep : Prepared H) : ℕ → Port H → Option ℕ :=
  lookup prep.offsets prep.entries

def prepare (F : CutFamily G H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) : Counted (Prepared H) :=
  let raw := SparseCutRuns.prepare n F.arrays
  let mates := makeAll F.arrays hG
  let trim := prune n raw.out.2 mates.out
  let offsets := SparsePortOffsets.build raw.out.1
  let entries := build offsets.out raw.out.2 n (keepInput mates.out) (keepOutput mates.out)
    test (inputRank fallback mates.out) (outputRank fallback mates.out)
  ⟨⟨raw.out.1,trim.out,offsets.out,entries.out⟩,
    raw.steps+mates.steps+trim.steps+offsets.steps+entries.steps+8⟩

private theorem equal_entry {I O : Type*} {ok : I → O → Bool} {outputs : List O} {p : I} {a b : ℕ}
    (ha : ChoiceSweep.CorrectEntry ok outputs p a) (hb : ChoiceSweep.CorrectEntry ok outputs p b) : a = b := by
  rcases lt_trichotomy a b with hLt | he | hGt
  · have hA : a < outputs.length := hLt.trans_le hb.1
    have he := List.getElem?_eq_getElem hA
    have hYes := (ha.2 a _ he).mpr le_rfl
    exact (hLt.not_ge ((hb.2 a _ he).mp hYes)).elim
  · exact he
  · have hB : b < outputs.length := hGt.trans_le ha.1
    have he := List.getElem?_eq_getElem hB
    have hYes := (hb.2 b _ he).mpr le_rfl
    exact (hGt.not_ge ((ha.2 b _ he).mp hYes)).elim

private theorem same_input_record (F : CutFamily G H) {v w : Fin n} {p q : AtVertex H}
    (hp : p ∈ (SparseCutRuns.prepare n F.arrays).out.2.rightPorts.getD v.val [])
    (hq : q ∈ (SparseCutRuns.prepare n F.arrays).out.2.rightPorts.getD w.val [])
    (he : p.port = q.port) : v = w ∧ p = q := by
  obtain ⟨hV,i,y,lo,hi,id,hP,rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp hp
  obtain ⟨hW,j,z,lo',hi',root,hQ,rfl⟩ := (prepare_in_mem F.arrays w.isLt).mp hq
  have hI : i = j := congrArg Port.cut he
  have hId : id = root := congrArg Port.id he
  subst j root
  have hOp := recorded_id_injective (runCut_record_ids (F.arrays i)) hP hQ
  cases hOp
  exact ⟨Fin.ext (hV.symm.trans hW),rfl⟩

private theorem row_spec (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (v : Fin n) :
    let raw := (SparseCutRuns.prepare n F.arrays).out.2
    let mates := (makeAll F.arrays hG).out
    ∀ r ∈ (runAt raw v (keepInput mates) (keepOutput mates) test
      (inputRank fallback mates) (outputRank fallback mates)).out,
      ChoiceSweep.CorrectEntry (fun a b => test (inputRank fallback mates a) (outputRank fallback mates b))
        ((raw.leftPorts.getD v.val []).filter (keepOutput mates)) r.1 r.2 := by
  intro raw mates
  have hI (p : AtVertex H) (hp : p ∈ (raw.rightPorts.getD v.val []).filter (keepInput mates)) :
      MatchedInput F hPad v p (inputRank fallback mates p) := by
    obtain ⟨hRaw,hKeep⟩ := List.mem_filter.mp hp
    exact keepInput_matched F hPad hX hG hRaw hKeep fallback
  have hO (p : AtVertex H) (hp : p ∈ (raw.leftPorts.getD v.val []).filter (keepOutput mates)) :
      MatchedOutput F hPad v p (outputRank fallback mates p) := by
    obtain ⟨hRaw,hKeep⟩ := List.mem_filter.mp hp
    exact keepOutput_matched F hPad hX hG hRaw hKeep fallback
  exact (SparseCutChoices.prepared_spec F hPad hX v hG (keepInput mates) (keepOutput mates) test hTest
    (inputRank fallback mates) (outputRank fallback mates) hI hO).2.1

theorem entry_is_first (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    (v : Fin n) {p : AtVertex H}
    (hp : p ∈ (prepare F hG fallback test).out.ports.rightPorts.getD v.val []) :
    let prep := (prepare F hG fallback test).out
    let mates := (makeAll F.arrays hG).out
    ∃ k, prep.entry v.val p.port = some k ∧
      ChoiceSweep.CorrectEntry (fun a b => test (inputRank fallback mates a) (outputRank fallback mates b))
        (prep.ports.leftPorts.getD v.val []) p k := by
  intro prep mates
  let raw := (SparseCutRuns.prepare n F.arrays).out
  let layout := (SparsePortOffsets.build raw.1).out
  let inRep := inputRank fallback mates
  let outRep := outputRank fallback mates
  let ins := (raw.2.rightPorts.getD v.val []).filter (keepInput mates)
  let outs := (raw.2.leftPorts.getD v.val []).filter (keepOutput mates)
  let scanRow := runAt raw.2 v (keepInput mates) (keepOutput mates) test inRep outRep
  have hIn : p ∈ ins := by simpa only [prepare,prune_in] using hp
  have hRaw : p ∈ raw.2.rightPorts.getD v.val [] := (List.mem_filter.mp hIn).1
  have hMem : p ∈ scanRow.out.map Prod.fst := by rw [row_keys]; exact hIn
  obtain ⟨⟨q,k⟩,hRow,he⟩ := List.mem_map.mp hMem
  change q = p at he
  subst q
  have hValid := row_spec F hPad hX hG fallback test hTest v (p,k) hRow
  obtain ⟨j,hAddress⟩ := Option.isSome_iff_exists.mp (show (SparsePortOffsets.address layout p.port).isSome by
    obtain ⟨_,i,_,_,_,id,hQ,rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp hRaw
    exact SparsePortOffsets.build_address_some F.arrays (VisibleHierarchy.cutList H)
      (VisibleHierarchy.cutList_mem i) (record_id_valid hQ))
  let all := rows raw.2 n (keepInput mates) (keepOutput mates) test inRep outRep
  have hA : (p,k) ∈ all.out := (mem_rows raw.2 n _ _ _ _ _).mpr ⟨v,hRow⟩
  have hUnique (r : Row H) (hr : r ∈ all.out) (hPort : r.1.port = p.port) : r.2 = k := by
    obtain ⟨w,hRowW⟩ := (mem_rows raw.2 n _ _ _ _ _).mp hr
    have hW : r.1 ∈ raw.2.rightPorts.getD w.val [] := by
      have hKeys := row_keys raw.2 w (keepInput mates) (keepOutput mates) test inRep outRep
      exact (List.mem_filter.mp (hKeys ▸ List.mem_map_of_mem (f := Prod.fst) hRowW)).1
    obtain ⟨rfl,he⟩ := same_input_record F hW hRaw hPort
    have hRow' := row_spec F hPad hX hG fallback test hTest w r hRowW
    rw [he] at hRow'
    exact equal_entry hRow' hValid
  have hLookup := lookup_of_row (keepInput mates) (keepOutput mates) test inRep outRep
    (v := v.val) hA hAddress hUnique
  refine ⟨k,hLookup,?_⟩
  simpa only [prep,prepare,prune_out] using hValid

def assemble (F : CutFamily G H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (allowShort : Bool) :
    Counted (List (SparseCutRuns.Edge H)) :=
  let built := prepare F hG fallback test
  let result := SparseCutRuns.assemble n allowShort built.out.runs built.out.ports built.out.entry
  ⟨result.out,built.steps+result.steps+4⟩

theorem edge_ports (F : CutFamily G H) (hPad : n ≤ 2^H)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) {u v : Fin n} (he : G.edge u v) :
    let prep := (prepare F hG fallback test).out
    ∃ p ∈ prep.ports.leftPorts.getD u.val [], ∃ q ∈ prep.ports.rightPorts.getD v.val [],
      ∃! path, Walk (aux F.arrays) p.port q.port path := by
  intro prep
  obtain ⟨p,hP,q,hQ,hO,hI,hPath⟩ := edge_survives F hPad hG he
  refine ⟨p,?_,q,?_,hPath⟩
  · change p ∈ (prune n (SparseCutRuns.prepare n F.arrays).out.2 (makeAll F.arrays hG).out).out.leftPorts.getD u.val []
    rw [prune_out]
    exact List.mem_filter.mpr ⟨hP,hO⟩
  · change q ∈ (prune n (SparseCutRuns.prepare n F.arrays).out.2 (makeAll F.arrays hG).out).out.rightPorts.getD v.val []
    rw [prune_in]
    exact List.mem_filter.mpr ⟨hQ,hI⟩

theorem compatible_entry (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    {x v y : Fin n} (hx : G.edge x v) (hy : G.edge v y) {p q : AtVertex H} {idx : ℕ}
    (hp : p ∈ (prepare F hG fallback test).out.ports.rightPorts.getD v.val [])
    (hq : ((prepare F hG fallback test).out.ports.leftPorts.getD v.val [])[idx]? = some q)
    (hCodeP : F.inCode hPad v x = physicalInput p)
    (hCodeQ : F.outCode hPad v y = physicalOutput q) :
    let prep := (prepare F hG fallback test).out
    ∃ k, prep.entry v.val p.port = some k ∧
      ((∃! path, CliquePrefix.SuffixList.Route (prep.ports.leftPorts.getD v.val []).length k idx path) ↔ G.edge x y) := by
  intro prep
  obtain ⟨k,hK,hEntry⟩ := entry_is_first F hPad hX hG fallback test hTest v hp
  have hp' : p ∈ ((SparseCutRuns.prepare n F.arrays).out.2.rightPorts.getD v.val []).filter
      (keepInput (makeAll F.arrays hG).out) := by simpa only [prepare,prune_in] using hp
  have hq' : q ∈ ((SparseCutRuns.prepare n F.arrays).out.2.leftPorts.getD v.val []).filter
      (keepOutput (makeAll F.arrays hG).out) := by
    simpa only [prepare,prune_out] using List.mem_of_getElem? hq
  obtain ⟨hP,hKeepP⟩ := List.mem_filter.mp hp'
  obtain ⟨hQ,hKeepQ⟩ := List.mem_filter.mp hq'
  have hIn := keepInput_matched F hPad hX hG hP hKeepP fallback
  have hOut := keepOutput_matched F hPad hX hG hQ hKeepQ fallback
  exact ⟨k,hK,entry_for_edge F hPad hX hx hy hTest hIn hOut hCodeP hCodeQ hEntry hq⟩

end ConvexLean.CutSchedule.SparseLiveAssembly
