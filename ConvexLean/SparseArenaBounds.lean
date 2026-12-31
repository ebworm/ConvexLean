import ConvexLean.SparseArenaNodes

/-! Every emitted arena vertex has a valid word address and bounded
    secondary rank. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts OfflineTimeTree SparsePortOffsets

section Concrete

variable {n H : ℕ} {G : OrderedGraph (Fin n)} {F : CutFamily G H} {hPad : n ≤ 2^H}
variable (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
variable (fallback : Fin n) (test : Fin n → Fin n → Bool)


theorem actual_address {p : Port H} (hp : p.id < (runCut (F.arrays p.cut)).out.store.size) :
    ∃ i, address (SparseLiveAssembly.prepare F hG fallback test).out.offsets p = some i ∧ i < (SparseLiveAssembly.prepare F hG fallback test).out.offsets.total ∧ p.id ≤ i := by
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp
    (build_address_some F.arrays (VisibleHierarchy.cutList H) (VisibleHierarchy.cutList_mem p.cut) hp)
  have hl := build_address_valid hi
  refine ⟨i,hi,hl,?_⟩
  obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp hi
  split at h
  · rw [← Option.some.inj h]
    exact Nat.le_add_left ..
  · contradiction

theorem actual_aux_address {p : Port H} (hp : Present n (SparseLiveAssembly.prepare F hG fallback test).out (.auxiliary p)) :
    ∃ i, address (SparseLiveAssembly.prepare F hG fallback test).out.offsets p = some i ∧ i < (SparseLiveAssembly.prepare F hG fallback test).out.offsets.total ∧ p.id ≤ i := by
  cases hp with
  | @auxiliary r id hr hi =>
    have hEq := (run_mem F.arrays |>.mp hr).2
    exact actual_address hG fallback test (p := ⟨r.cut,id⟩) (hEq ▸ hi)

theorem output_address (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    {v : ℕ} (hv : v < n) {p : AtVertex H} (hp : p ∈ (SparseLiveAssembly.prepare F hG fallback test).out.ports.outputs v) :
    ∃ i, address (SparseLiveAssembly.prepare F hG fallback test).out.offsets p.port = some i ∧ i < (SparseLiveAssembly.prepare F hG fallback test).out.offsets.total ∧ p.port.id ≤ i := by
  obtain ⟨_,_,_,_,_,hW⟩ := live_out_side hG fallback test layout hv hp
  exact actual_address hG fallback test (SparseLivePorts.record_id_valid hW)

theorem input_address (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    {v : ℕ} (hv : v < n) {p : AtVertex H} (hp : p ∈ (SparseLiveAssembly.prepare F hG fallback test).out.ports.inputs v) :
    ∃ i, address (SparseLiveAssembly.prepare F hG fallback test).out.offsets p.port = some i ∧ i < (SparseLiveAssembly.prepare F hG fallback test).out.offsets.total ∧ p.port.id ≤ i := by
  obtain ⟨_,_,_,_,_,hQ⟩ := live_in_side hG fallback test layout hv hp
  exact actual_address hG fallback test (SparseLivePorts.record_id_valid hQ)

theorem choiceColumns_lookup {H n v j : ℕ} (ports : Lists H) (hv : v < n) :
    ((choiceColumns n ports).getD v #[])[j]? = (ports.outputs v)[j]? := by
  rw [choiceColumns,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hv,Option.getD_some,
    List.getElem?_toArray]

theorem rawBound (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    {node : Node H} (h : Present n (SparseLiveAssembly.prepare F hG fallback test).out node) :
    rawCode n (SparseLiveAssembly.prepare F hG fallback test).out (choiceColumns n (SparseLiveAssembly.prepare F hG fallback test).out.ports) node < rawCapacity n (SparseLiveAssembly.prepare F hG fallback test).out := by
  cases h with
  | source => simp [rawCode,rawCapacity]
  | sink => simp only [rawCode,rawCapacity]; omega
  | initial hv => simp only [rawCode,rawCapacity]; omega
  | @arrived v p hv hp =>
    obtain ⟨j,hA,hJ,_⟩ := input_address hG fallback test layout hv hp
    simp only [rawCode,hA,Option.getD_some,rawCapacity]
    omega
  | @auxiliary r id hr hId =>
    obtain ⟨j,hA,hJ,_⟩ := actual_aux_address hG fallback test (.auxiliary hr hId)
    simp only [rawCode,hA,Option.getD_some,rawCapacity]
    omega
  | @choice v j hv hj =>
    let p := ((SparseLiveAssembly.prepare F hG fallback test).out.ports.outputs v)[j]'hj
    have hP : ((SparseLiveAssembly.prepare F hG fallback test).out.ports.outputs v)[j]? = some p := List.getElem?_eq_getElem hj
    obtain ⟨i,hA,hI,_⟩ := output_address hG fallback test layout hv (List.mem_of_getElem? hP)
    simp only [rawCode,choiceColumns_lookup _ hv,hP,Option.map_some,Option.bind,hA,Option.getD_some,rawCapacity]
    omega

theorem subrank_bound (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    {node : Node H} (h : Present n (SparseLiveAssembly.prepare F hG fallback test).out node) : subrank node < arenaStride (SparseLiveAssembly.prepare F hG fallback test).out := by
  cases h with
  | source => simp [subrank,arenaStride]
  | sink => simp [subrank,arenaStride]
  | initial hv => simp [subrank,arenaStride]
  | arrived hv hp => simp [subrank,arenaStride]
  | @auxiliary r id hr hId =>
    obtain ⟨j,_,hJ,hi⟩ := actual_aux_address hG fallback test (.auxiliary hr hId)
    change id ≤ j at hi
    change id < (SparseLiveAssembly.prepare F hG fallback test).out.offsets.total+totalRecords (SparseLiveAssembly.prepare F hG fallback test).out.runs+4
    omega
  | @choice v j hv hj =>
    let raw := (SparseCutRuns.prepare n F.arrays).out
    have hL := (layout.outputs ⟨v,hv⟩).length_le
    change ((SparseLiveAssembly.prepare F hG fallback test).out.ports.outputs v).length ≤ (raw.2.leftPorts.getD v []).length at hL
    have hLen : (raw.2.leftPorts.getD v []).length ≤ totalRecords raw.1 := by
      dsimp only [raw,SparseCutRuns.prepare]
      rw [outgoing_get _ hv]
      exact (List.length_filter_le _ _).trans (outgoing_length _)
    change 2+j < (SparseLiveAssembly.prepare F hG fallback test).out.offsets.total+totalRecords (SparseLiveAssembly.prepare F hG fallback test).out.runs+4
    change (raw.2.leftPorts.getD v []).length ≤ totalRecords (SparseLiveAssembly.prepare F hG fallback test).out.runs at hLen
    omega

end Concrete
end ConvexLean.CutSchedule.SparseCutRuns
