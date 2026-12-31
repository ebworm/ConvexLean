import ConvexLean.AreaRuntimeHistories
import ConvexLean.SparseArenaNodes

/-! Each physical dependency goes from an earlier traversal job to its
consumer. Exact-size layers use the same producer order. -/

namespace ConvexLean.AreaRecurrence

open AreaTraversal (TerrainScore)
open CutSchedule.SparseCutRuns (Assembly AtVertex Layout Port forFamily global_arcs global_path live_out_side live_in_side aux)
open CutSchedule.SparseCutRuns (only_cut_edges)
open CutSchedule.SparseLivePorts (record_id_valid makeAll_lookup make_out outMate_complete)
open CutSchedule.OfflineTimeTree (runCut)
open QueryAggregates (Arc)
open CutSchedule.SparseLiveAssembly (Prepared)
open DyadicCuts (CutFamily)
open PathRepresentation (Walk)

variable {H n k : Nat} {G : OrderedGraph (Fin k)}

def ArrivingPort.scoreTag {C : Assembly H} (i : ArrivingPort C) (h : C.vertices ≤ 2 ^ H) (layer : Nat) : TerrainScore H :=
  .input i.physical.port.cut i.physical.port.id layer ⟨i.rank.val, i.rank.isLt.trans_le h⟩

def DepartingPort.scoreTag {C : Assembly H} (o : DepartingPort C) (h : C.vertices ≤ 2 ^ H) (layer : Nat) : TerrainScore H :=
  .output o.physical.port.cut o.physical.port.id layer ⟨o.rank.val, o.rank.isLt.trans_le h⟩

section Concrete

variable (F : CutFamily G H) (hPad : k ≤ 2 ^ H)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool)

def preparedAssembly : Assembly H :=
  let prep := (CutSchedule.SparseLiveAssembly.prepare F hG fallback test).out
  forFamily F false prep.ports prep.entry

variable (layout : Layout F hPad (CutSchedule.SparseLiveAssembly.prepare F hG fallback test).out.ports
    (CutSchedule.SparseLiveAssembly.prepare F hG fallback test).out.entry)

theorem prepared_to_aux {a b : Port H} {path : List (Port H)}
    (hPath : Walk (preparedAssembly F hG fallback test).CutArc a b path) :
    Walk (aux F.arrays) a b path := by
  induction hPath with
  | nil => exact .nil _
  | cons hArc _ ih => exact .cons ((global_arcs F.arrays).mp hArc) ih

theorem prepared_of_aux {a b : Port H} {path : List (Port H)}
    (hPath : Walk (aux F.arrays) a b path) :
    Walk (preparedAssembly F hG fallback test).CutArc a b path := by
  induction hPath with
  | nil => exact .nil _
  | cons hArc _ ih => exact .cons ((global_arcs F.arrays).mpr hArc) ih

theorem prepared_cross_cut_eq (vertex : Fin k → Fin n)
    (o : DepartingPort (preparedAssembly F hG fallback test)) (i : ArrivingPort (preparedAssembly F hG fallback test))
    (h : (physicalPorts (preparedAssembly F hG fallback test) vertex).cross o i) :
    o.physical.port.cut = i.physical.port.cut := by
  obtain ⟨path, hPath⟩ := h
  exact (global_path F.arrays (prepared_to_aux F hG fallback test hPath)).1

include layout in
theorem prepared_cross_before (vertex : Fin k → Fin n)
    (o : DepartingPort (preparedAssembly F hG fallback test)) (i : ArrivingPort (preparedAssembly F hG fallback test))
    (readLayer writeLayer : Nat) (h : (physicalPorts (preparedAssembly F hG fallback test) vertex).cross o i) :
    (o.scoreTag hPad readLayer).RequiredBefore (i.scoreTag hPad writeLayer) := by
  obtain ⟨path, hPath⟩ := h
  obtain ⟨hCut, _, _, _⟩ := global_path F.arrays (prepared_to_aux F hG fallback test hPath)
  have ho := live_out_side hG fallback test layout o.rank.isLt (List.mem_of_getElem? o.atIndex)
  obtain ⟨x, t, flag, hRank, hBound, _⟩ := ho
  change DyadicCuts.base i.physical.port.cut ≤ o.rank.val ∧
    o.rank.val < DyadicCuts.base i.physical.port.cut + DyadicCuts.side i.physical.port.cut
  rw [← hCut, hRank]
  omega

include layout in
theorem prepared_local_before (vertex : Fin k → Fin n)
    (i : ArrivingPort (preparedAssembly F hG fallback test)) (o : DepartingPort (preparedAssembly F hG fallback test))
    (readLayer writeLayer : Nat) (h : (physicalPorts (preparedAssembly F hG fallback test) vertex).localMatch i o) :
    (i.scoreTag hPad readLayer).RequiredBefore (o.scoreTag hPad writeLayer) := by
  obtain ⟨y, lo, hi, hRank, hBound, _⟩ := live_in_side hG fallback test layout i.rank.isLt i.retained
  change DyadicCuts.base i.physical.port.cut + DyadicCuts.side i.physical.port.cut ≤ o.rank.val ∧
    o.rank.val < DyadicCuts.base i.physical.port.cut + 2 * DyadicCuts.side i.physical.port.cut
  have he : i.rank.val = o.rank.val := congrArg Fin.val h.1
  rw [← he, hRank]
  omega

theorem prepared_linked_output_retained (hX : G.Capped) (cut : DyadicCuts.CutIndex H)
    {t key id y lo hi input : Nat} {flag : Bool} {path : List Nat}
    (hWrite : (.write t key flag, some id) ∈ (runCut (F.arrays cut)).out.records)
    (hQuery : (.query y lo hi, some input) ∈ (runCut (F.arrays cut)).out.records)
    (hPath : Walk (Arc (runCut (F.arrays cut)).out.store) id input path) :
    ∃ o : DepartingPort (preparedAssembly F hG fallback test),
      o.rank.val = DyadicCuts.base cut + key ∧ o.physical =
        ⟨DyadicCuts.base cut + key, ⟨cut, id⟩, .write t key flag⟩ := by
  obtain ⟨hRank, _, _⟩ := (only_cut_edges (F.models cut) (OrderedGraph.padNat_capped hX) (hG cut) hWrite hQuery hPath).1
  let v : Fin k := ⟨DyadicCuts.base cut + key, hRank⟩
  let p : AtVertex H := ⟨v.val, ⟨cut, id⟩, .write t key flag⟩
  have hRaw : p ∈ (CutSchedule.SparseCutRuns.prepare k F.arrays).out.2.leftPorts.getD v.val [] :=
    (CutSchedule.SparseCutRuns.prepare_out_mem F.arrays v.isLt).mpr ⟨rfl, cut, t, key, id, flag, hWrite, rfl⟩
  let mates := (CutSchedule.SparseLivePorts.makeAll F.arrays hG).out
  have hKeep : CutSchedule.SparseLivePorts.keepOutput mates p = true := by
    let site : Fin (runCut (F.arrays cut)).out.store.size := ⟨id, record_id_valid hWrite⟩
    change ((mates.getD (CutSchedule.SparsePortOffsets.slot cut) none).bind
      (fun row => row.outs.getD site.val none)).isSome = true
    rw [makeAll_lookup F.arrays hG cut]
    simp only [Option.bind_some, make_out cut (F.arrays cut) (hG cut) site]
    exact outMate_complete cut (F.arrays cut) (hG cut) site hQuery hPath
  have hLive : p ∈ (preparedAssembly F hG fallback test).ports.outputs v.val := by
    change p ∈ ((CutSchedule.SparseLiveAssembly.prune k (CutSchedule.SparseCutRuns.prepare k F.arrays).out.2 mates).out.leftPorts.getD v.val [])
    rw [CutSchedule.SparseLiveAssembly.prune_out]
    exact List.mem_filter.mpr ⟨hRaw, hKeep⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hLive
  let o : DepartingPort (preparedAssembly F hG fallback test) := ⟨v, ⟨j, (List.getElem?_eq_some_iff.mp hj).1⟩⟩
  exact ⟨o, rfl, Option.some.inj (o.atIndex.symm.trans hj)⟩

end Concrete

end ConvexLean.AreaRecurrence
