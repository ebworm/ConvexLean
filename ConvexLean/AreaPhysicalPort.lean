import ConvexLean.AreaStateShape
import ConvexLean.SparsePortsNodup
import ConvexLean.SparseCutOnlyEdges

/-! The prepared ports name their original records uniquely. Addressing
the rectangular score state retains both the physical rank and port kind. -/

namespace ConvexLean.AreaRecurrence

open DyadicCuts (CutFamily base side)
open CutSchedule (Operation)
open CutSchedule.OfflineTimeTree (runCut runCut_record_ids)
open CutSchedule.SparseCutRuns (Port AtVertex prepare_out_mem prepare_in_mem recorded_id_injective)
open CutSchedule.SparsePortOffsets (address build_address_valid build_address_injective)

variable {n H : Nat} {G : OrderedGraph (Fin n)}

section Live

variable (F : CutFamily G H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Bool)

local notation "prep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)

theorem prepared_output_raw {v : Fin n} {p : AtVertex H} (hp : p ∈ (prep).ports.leftPorts.getD v.val []) :
    p ∈ (CutSchedule.SparseCutRuns.prepare n F.arrays).out.2.leftPorts.getD v.val [] := by
  change p ∈ (CutSchedule.SparseLiveAssembly.prune n (CutSchedule.SparseCutRuns.prepare n F.arrays).out.2
    (CutSchedule.SparseLivePorts.makeAll F.arrays hG).out).out.leftPorts.getD v.val [] at hp
  rw [CutSchedule.SparseLiveAssembly.prune_out] at hp
  exact (List.mem_filter.mp hp).1

theorem prepared_input_raw {v : Fin n} {p : AtVertex H} (hp : p ∈ (prep).ports.rightPorts.getD v.val []) :
    p ∈ (CutSchedule.SparseCutRuns.prepare n F.arrays).out.2.rightPorts.getD v.val [] := by
  change p ∈ (CutSchedule.SparseLiveAssembly.prune n (CutSchedule.SparseCutRuns.prepare n F.arrays).out.2
    (CutSchedule.SparseLivePorts.makeAll F.arrays hG).out).out.rightPorts.getD v.val [] at hp
  rw [CutSchedule.SparseLiveAssembly.prune_in] at hp
  exact (List.mem_filter.mp hp).1

theorem prepared_output_unique {v w : Fin n} {p q : AtVertex H}
    (hp : p ∈ (prep).ports.leftPorts.getD v.val []) (hq : q ∈ (prep).ports.leftPorts.getD w.val []) (he : p.port = q.port) :
    v = w ∧ p = q := by
  obtain ⟨hV, i, t, x, id, flag, hWrite, rfl⟩ := (prepare_out_mem F.arrays v.isLt).mp (prepared_output_raw F hG fallback test hp)
  obtain ⟨hW, j, u, y, jd, flag', hWrite', rfl⟩ := (prepare_out_mem F.arrays w.isLt).mp (prepared_output_raw F hG fallback test hq)
  have hI : i = j := congrArg Port.cut he
  have hId : id = jd := congrArg Port.id he
  subst j jd
  have hOp := recorded_id_injective (runCut_record_ids (F.arrays i)) hWrite hWrite'
  cases hOp
  exact ⟨Fin.ext (hV.symm.trans hW), rfl⟩

theorem prepared_input_unique {v w : Fin n} {p q : AtVertex H}
    (hp : p ∈ (prep).ports.rightPorts.getD v.val []) (hq : q ∈ (prep).ports.rightPorts.getD w.val []) (he : p.port = q.port) :
    v = w ∧ p = q := by
  obtain ⟨hV, i, y, lo, hi, id, hQuery, rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp (prepared_input_raw F hG fallback test hp)
  obtain ⟨hW, j, z, lo', hi', jd, hQuery', rfl⟩ := (prepare_in_mem F.arrays w.isLt).mp (prepared_input_raw F hG fallback test hq)
  have hI : i = j := congrArg Port.cut he
  have hId : id = jd := congrArg Port.id he
  subst j jd
  have hOp := recorded_id_injective (runCut_record_ids (F.arrays i)) hQuery hQuery'
  cases hOp
  exact ⟨Fin.ext (hV.symm.trans hW), rfl⟩

theorem prepared_input_output_distinct {v w : Fin n} {p q : AtVertex H}
    (hp : p ∈ (prep).ports.rightPorts.getD v.val []) (hq : q ∈ (prep).ports.leftPorts.getD w.val []) : p.port ≠ q.port := by
  intro he
  obtain ⟨_, i, y, lo, hi, id, hQuery, rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp (prepared_input_raw F hG fallback test hp)
  obtain ⟨_, j, t, x, jd, flag, hWrite, rfl⟩ := (prepare_out_mem F.arrays w.isLt).mp (prepared_output_raw F hG fallback test hq)
  have hI : i = j := congrArg Port.cut he
  have hId : id = jd := congrArg Port.id he
  subst j jd
  cases recorded_id_injective (runCut_record_ids (F.arrays i)) hQuery hWrite

theorem prepared_output_nodup (v : Fin n) : ((prep).ports.leftPorts.getD v.val []).Nodup := by
  change ((CutSchedule.SparseLiveAssembly.prune n (CutSchedule.SparseCutRuns.prepare n F.arrays).out.2
    (CutSchedule.SparseLivePorts.makeAll F.arrays hG).out).out.leftPorts.getD v.val []).Nodup
  rw [CutSchedule.SparseLiveAssembly.prune_out]
  exact (CutSchedule.SparseCutRuns.prepared_out_nodup F.arrays v.isLt).filter _

theorem prepared_address_injective (p q : Port H) (a : Nat)
    (hp : address (prep).offsets p = some a) (hq : address (prep).offsets q = some a) : p = q :=
  build_address_injective hp hq

theorem prepared_address_within (p : Port H) (a : Nat) (hp : address (prep).offsets p = some a) :
    a < (prep).offsets.total := build_address_valid hp

theorem prepared_output_address {v : Fin n} {p : AtVertex H} (hp : p ∈ (prep).ports.leftPorts.getD v.val []) :
    (address (prep).offsets p.port).isSome := by
  obtain ⟨_, i, t, x, id, flag, hWrite, rfl⟩ :=
    (prepare_out_mem F.arrays v.isLt).mp (prepared_output_raw F hG fallback test hp)
  exact CutSchedule.SparsePortOffsets.build_address_some F.arrays (CutSchedule.VisibleHierarchy.cutList H)
    (CutSchedule.VisibleHierarchy.cutList_mem i) (CutSchedule.SparseLivePorts.record_id_valid hWrite)

theorem prepared_input_address {v : Fin n} {p : AtVertex H} (hp : p ∈ (prep).ports.rightPorts.getD v.val []) :
    (address (prep).offsets p.port).isSome := by
  obtain ⟨_, i, y, lo, hi, id, hQuery, rfl⟩ :=
    (prepare_in_mem F.arrays v.isLt).mp (prepared_input_raw F hG fallback test hp)
  exact CutSchedule.SparsePortOffsets.build_address_some F.arrays (CutSchedule.VisibleHierarchy.cutList H)
    (CutSchedule.VisibleHierarchy.cutList_mem i) (CutSchedule.SparseLivePorts.record_id_valid hQuery)

theorem prepared_output_cannot_query {v : Fin n} {p : AtVertex H} (hp : p ∈ (prep).ports.leftPorts.getD v.val [])
    (r : CutSchedule.SparseCutRuns.Result H) (hr : r ∈ (prep).runs) :
    p.port.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.port.id) ∉ r.runtime.records := by
  obtain ⟨_, i, t, x, id, flag, hWrite, rfl⟩ :=
    (prepare_out_mem F.arrays v.isLt).mp (prepared_output_raw F hG fallback test hp)
  have hRuntime := (CutSchedule.SparseCutRuns.run_mem F.arrays |>.mp hr).2
  by_cases hi : i = r.cut
  · refine Or.inr fun y lo hi' hQuery => ?_
    rw [hRuntime, ← hi] at hQuery
    cases recorded_id_injective (runCut_record_ids (F.arrays i)) hWrite hQuery
  · exact Or.inl hi

end Live

end ConvexLean.AreaRecurrence
