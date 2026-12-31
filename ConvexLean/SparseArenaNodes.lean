import ConvexLean.SparseArena

/-! The arena enumerates every endpoint in the concrete sparse edge list. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts OfflineTimeTree QueryAggregates

inductive Present {H : ℕ} (n : ℕ) (q : SparseLiveAssembly.Prepared H) : Node H → Prop
  | source : Present n q .source
  | sink : Present n q .sink
  | initial {v} : v < n → Present n q (.initial v)
  | arrived {v p} : v < n → p ∈ q.ports.inputs v → Present n q (.arrived v p.port)
  | choice {v j} : v < n → j < (q.ports.outputs v).length → Present n q (.choice v j)
  | auxiliary {r id} : r ∈ q.runs → id < r.runtime.store.size → Present n q (.auxiliary ⟨r.cut,id⟩)

theorem present_iff_mem {H n : ℕ} {q : SparseLiveAssembly.Prepared H} {node : Node H} :
    Present n q node ↔ node ∈ arenaNodes n q := by
  simp only [arenaNodes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,
    List.mem_range]
  constructor
  · intro h
    cases h with
    | source => exact Or.inl (Or.inl (Or.inl rfl))
    | sink => exact Or.inl (Or.inl (Or.inr rfl))
    | initial hv => exact Or.inr ⟨_,hv,by simp [localNodes]⟩
    | arrived hv hp =>
      refine Or.inr ⟨_,hv,?_⟩
      simp only [localNodes,List.mem_append,List.mem_map]
      exact Or.inl (Or.inr ⟨_,hp,rfl⟩)
    | choice hv hj => exact Or.inr ⟨_,hv,by simp [localNodes,hj]⟩
    | auxiliary hr hj => exact Or.inl (Or.inr ⟨_,hr,by simp [auxNodes,hj]⟩)
  · rintro (((rfl | rfl) | ⟨r,hr,hR⟩) | ⟨v,hv,hV⟩)
    · exact .source
    · exact .sink
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hR
      exact .auxiliary hr (List.mem_range.mp hj)
    · simp only [localNodes,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at hV
      rcases hV with (rfl | ⟨p,hp,rfl⟩) | ⟨j,hj,rfl⟩
      · exact .initial hv
      · exact .arrived hv hp
      · exact .choice hv hj

section Concrete

variable {n H : ℕ} {G : OrderedGraph (Fin n)} {F : CutFamily G H} {hPad : n ≤ 2^H}
variable (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
variable (fallback : Fin n) (test : Fin n → Fin n → Bool)


theorem actual_run_mem (i : CutIndex H) : (⟨i,(runCut (F.arrays i)).out⟩ : Result H) ∈ (SparseLiveAssembly.prepare F hG fallback test).out.runs :=
  (run_mem F.arrays).mpr ⟨VisibleHierarchy.cutList_mem _,rfl⟩

theorem live_out_side (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    {v : ℕ} (hv : v < n) {p : AtVertex H} (hp : p ∈ (SparseLiveAssembly.prepare F hG fallback test).out.ports.outputs v) :
    ∃ x t flag, v = base p.port.cut+x ∧ x < side p.port.cut ∧
      (Operation.write t x flag,some p.port.id) ∈ (runCut (F.arrays p.port.cut)).out.records := by
  have hm := (layout.outputs ⟨v,hv⟩).subset hp
  obtain ⟨hV,i,t,x,id,first,hWrite,rfl⟩ := (prepare_out_mem F.arrays hv).mp hm
  have hOp : Operation.write t x first ∈ (program (F.arrays i)).out := by
    rw [← runCut_trace (F.arrays i) (hG i)]
    exact List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mpr hWrite)
  have hx : x < (F.arrays i).side := (raw_bounded (raw_mem.mpr (write_generated hOp))).2
  refine ⟨x,t,first,hV.symm,?_,hWrite⟩
  simpa only [F.side_eq] using hx

theorem live_in_side (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    {v : ℕ} (hv : v < n) {p : AtVertex H} (hp : p ∈ (SparseLiveAssembly.prepare F hG fallback test).out.ports.inputs v) :
    ∃ y lo hi, v = base p.port.cut+side p.port.cut+y ∧ y < side p.port.cut ∧
      (Operation.query y lo hi,some p.port.id) ∈ (runCut (F.arrays p.port.cut)).out.records := by
  have hm := (layout.inputs ⟨v,hv⟩).subset hp
  obtain ⟨hV,i,y,lo,hi,id,hQuery,rfl⟩ := (prepare_in_mem F.arrays hv).mp hm
  have hOp : Operation.query y lo hi ∈ (program (F.arrays i)).out := by
    rw [← runCut_trace (F.arrays i) (hG i)]
    exact List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mpr hQuery)
  have hy : y < (F.arrays i).side := ((program_mem (F.arrays i)).mp hOp).1
  refine ⟨y,lo,hi,hV.symm,?_,hQuery⟩
  simpa only [F.side_eq] using hy

theorem aux_present {p : Port H} (hp : p.id < (runCut (F.arrays p.cut)).out.store.size) :
    Present n (SparseLiveAssembly.prepare F hG fallback test).out (.auxiliary p) := by
  cases p
  exact .auxiliary (actual_run_mem hG fallback test _) hp

theorem step_endpoints (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry) {short : Bool} {a b : Node H}
    (h : Step n short (SparseLiveAssembly.prepare F hG fallback test).out.runs (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry a b) :
    Present n (SparseLiveAssembly.prepare F hG fallback test).out a ∧ Present n (SparseLiveAssembly.prepare F hG fallback test).out b := by
  cases h with
  | empty _ => exact ⟨.source,.sink⟩
  | init hv => exact ⟨.source,.initial hv⟩
  | stopInit hv _ => exact ⟨.initial hv,.sink⟩
  | startChoice hv hj => exact ⟨.initial hv,.choice hv hj⟩
  | nextChoice hv hj => exact ⟨.choice hv ((Nat.lt_succ_self _).trans hj),.choice hv hj⟩
  | exitChoice hv hp =>
    obtain ⟨_,_,_,_,_,hOut⟩ := live_out_side hG fallback test layout hv (List.mem_of_getElem? hp)
    exact ⟨.choice hv (List.getElem?_eq_some_iff.mp hp).choose,
      aux_present hG fallback test (SparseLivePorts.record_id_valid hOut)⟩
  | internal hm =>
    obtain ⟨r,hr,ha,hb,hArc⟩ := allArcs_mem.mp hm
    have hRun := (run_mem F.arrays |>.mp hr).2
    have hF := (runCut_replay (F.arrays r.cut) (hG r.cut)).forward
    rw [hRun] at hArc
    have hu := (hF hArc).trans hArc.1
    exact ⟨aux_present hG fallback test (ha.symm ▸ hu),
      aux_present hG fallback test (hb.symm ▸ hArc.1)⟩
  | emit hv hp =>
    obtain ⟨_,_,_,_,_,hIn⟩ := live_in_side hG fallback test layout hv hp
    exact ⟨aux_present hG fallback test (SparseLivePorts.record_id_valid hIn),.arrived hv hp⟩
  | stopArrived hv hp => exact ⟨.arrived hv hp,.sink⟩
  | useEntry hv hp _ hj => exact ⟨.arrived hv hp,.choice hv hj⟩

end Concrete
end ConvexLean.CutSchedule.SparseCutRuns
