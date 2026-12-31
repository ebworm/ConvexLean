import ConvexLean.AreaHistoryOrder

/-! Physical write records and reachable cut paths determine the live
departure selected by a query. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open CutSchedule.SparseCutRuns (Layout local_path global_path global_arcs live_out_side)
open CutSchedule.OfflineTimeTree (runCut)
open QueryAggregates (Arc)
open PathRepresentation (Walk)
open DyadicCuts (CutFamily base)

variable {H k n : Nat} {G : OrderedGraph (Fin k)}

section Prepared

variable (F : CutFamily G H) (hPad : k ≤ 2 ^ H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)

local notation "prep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "terrain" => preparedAssembly F hG fallback test

theorem prepared_departure_id_injective (o q : DepartingPort terrain) (h : o.physical.port = q.physical.port) : o = q := by
  have hSame := prepared_output_unique F hG fallback test (v := o.rank) (w := q.rank)
    (List.mem_of_getElem? o.atIndex) (List.mem_of_getElem? q.atIndex) h
  cases o with
  | mk v i =>
    cases q with
    | mk w j =>
      obtain ⟨hRank, hPhysical⟩ := hSame
      change v = w at hRank
      subst w
      have hNodup := prepared_output_nodup F hG fallback test v
      have hIndex := hNodup.eq_of_getElem?_eq i.isLt (DepartingPort.atIndex ⟨v, i⟩ |>.trans
        ((congrArg some hPhysical).trans (DepartingPort.atIndex ⟨v, j⟩).symm))
      obtain rfl := Fin.ext hIndex
      rfl

include hPad hX hTest in
private theorem prepared_has_departure (i : ArrivingPort terrain) : Nonempty (DepartingPort terrain) := by
  let mates := (CutSchedule.SparseLivePorts.makeAll F.arrays hG).out
  have hI : i.physical ∈ (prep).ports.rightPorts.getD i.rank.val [] := i.retained
  change i.physical ∈ (CutSchedule.SparseLiveAssembly.prune k (CutSchedule.SparseCutRuns.prepare k F.arrays).out.2 mates).out.rightPorts.getD i.rank.val [] at hI
  rw [CutSchedule.SparseLiveAssembly.prune_in (n := k)
    (CutSchedule.SparseCutRuns.prepare k F.arrays).out.2 mates i.rank] at hI
  obtain ⟨hRaw, hKeep⟩ := List.mem_filter.mp hI
  have hMatched := CutSchedule.SparseLivePorts.keepInput_matched F hPad hX hG (v := i.rank) hRaw hKeep fallback
  let layout := CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  let model := CutSchedule.SparseCutRuns.connection_language F hPad hX hG false layout
  obtain ⟨link⟩ := model.complete hMatched.1
  exact ⟨⟨_, ⟨link.outIndex, (List.getElem?_eq_some_iff.mp link.outAt).1⟩⟩⟩

structure PreparedCutDecode (vertex : Fin k → Fin n) (i : ArrivingPort terrain) where
  decode : Nat → DepartingPort terrain
  decode_record : ∀ t key id flag,
    (.write t key flag, some id) ∈ (runCut (F.arrays i.physical.port.cut)).out.records →
    (∃ path, Walk (Arc (runCut (F.arrays i.physical.port.cut)).out.store) id i.physical.port.id path) →
    (decode id).physical.port.id = id ∧ (physicalPorts terrain vertex).cross (decode id) i ∧
      (decode id).rank.val = base i.physical.port.cut + key
  encode_port : ∀ o, (physicalPorts terrain vertex).cross o i → ∃ t key flag,
    (.write t key flag, some o.physical.port.id) ∈ (runCut (F.arrays i.physical.port.cut)).out.records ∧
    (∃ path, Walk (Arc (runCut (F.arrays i.physical.port.cut)).out.store) o.physical.port.id i.physical.port.id path) ∧
    decode o.physical.port.id = o

def prepareCutDecode (vertex : Fin k → Fin n) (i : ArrivingPort terrain)
    (y lo hi : Nat) (hQuery : (.query y lo hi, some i.physical.port.id) ∈ (runCut (F.arrays i.physical.port.cut)).out.records) :
    PreparedCutDecode F hG fallback test vertex i := by
  classical
  let cut := i.physical.port.cut
  let default := Classical.choice (prepared_has_departure F hPad hX hG fallback test hTest i)
  let valid := fun id (o : DepartingPort terrain) => o.physical.port = ⟨cut, id⟩
  let decode := fun id => if h : ∃ o, valid id o then Classical.choose h else default
  have hPick (id : Nat) (o : DepartingPort terrain) (ho : valid id o) : decode id = o := by
    have h : ∃ o, valid id o := ⟨o, ho⟩
    simp only [decode, dite_eq_left h]
    exact prepared_departure_id_injective F hG fallback test _ _ ((Classical.choose_spec h).trans ho.symm)
  refine ⟨decode, ?_, ?_⟩
  · rintro t key id flag hRecord ⟨path, hPath⟩
    obtain ⟨o, hRank, hPhysical⟩ := prepared_linked_output_retained F hG fallback test hX cut hRecord hQuery hPath
    have ho : valid id o := congrArg CutSchedule.SparseCutRuns.AtVertex.port hPhysical
    rw [hPick id o ho]
    change o.physical.port = ⟨cut, id⟩ at ho
    refine ⟨congrArg CutSchedule.SparseCutRuns.Port.id ho, ?_, hRank⟩
    change ∃ path, Walk (preparedAssembly F hG fallback test).CutArc o.physical.port i.physical.port path
    have hAux : Walk (CutSchedule.SparseCutRuns.aux F.arrays) o.physical.port i.physical.port
        (path.map (CutSchedule.SparseCutRuns.Port.mk cut)) := by
      have he : i.physical.port = ⟨cut, i.physical.port.id⟩ := rfl
      rw [ho, he]
      exact local_path F.arrays hPath
    exact ⟨_, prepared_of_aux F hG fallback test hAux⟩
  · intro o hCross
    obtain ⟨path, hPath⟩ := hCross
    have hAux := prepared_to_aux F hG fallback test hPath
    obtain ⟨hCut, path', hPath', _⟩ := global_path F.arrays hAux
    let layout : Layout F hPad (prep).ports (prep).entry := CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
    obtain ⟨key, t, flag, _, _, hWrite⟩ := live_out_side hG fallback test layout o.rank.isLt (List.mem_of_getElem? o.atIndex)
    have ho : valid o.physical.port.id o := by
      change o.physical.port = ⟨i.physical.port.cut, o.physical.port.id⟩
      rw [← hCut]
    exact ⟨t, key, flag, by simpa only [hCut] using hWrite, ⟨path', by simpa only [hCut] using hPath'⟩, hPick _ o ho⟩

end Prepared

end ConvexLean.AreaRecurrence
