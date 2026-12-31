import ConvexLean.AreaPreparedDecode
import ConvexLean.AreaCutPhysicalEncoding
import ConvexLean.AreaRelevantFollow

/-! The original ranked cut reads finalized live departures and commits
the exact maximum prefix to its queried arriving port. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (TaggedQuery replayAreaCut replayEvents compileLives recordEvent SupportBatch)
open Cost (Counted)
open CutSchedule.SparseCutRuns (Layout Result live_in_side)
open CutSchedule.OfflineTimeTree (runCut runCut_record_ids)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily base side)

variable {H k n : Nat} {G : OrderedGraph (Fin k)}

section Prepared

variable (B : SupportBatch) (F : CutFamily G H) (hPad : k ≤ 2 ^ H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)

local notation "prep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "terrain" => preparedAssembly F hG fallback test

include hPad hX hTest in
theorem commitPreparedCut_optimal (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (read write : Scores n) (i : ArrivingPort terrain) (outputs : DepartingPort terrain → List (Fin n) → Prop)
    {a : Nat} (hAddr : address (prep).offsets i.physical.port = some a) (hWithin : a < write.size)
    (hTail : ∀ o vs, (physicalPorts terrain vertex).cross o i → outputs o vs → ∃ before, vs = before ++ [vertex o.rank])
    (hStates : ∀ o, (physicalPorts terrain vertex).cross o i →
      Best vectors (vertex o.rank) (outputs o) (getPort prep read o.physical.port))
    (chosen : Counted (Vector (Option AreaBuckets.Write) ((runCut (F.arrays i.physical.port.cut)).out.store.size)))
    (hChosen :
      let cut := i.physical.port.cut
      let r := (runCut (F.arrays cut)).out
      let score := fun id => (getPort prep read ⟨cut, id⟩).map Prefix.score
      let left := fun x => rankVector rankVertex vectors (base cut + x)
      let right := fun y => rankVector rankVertex vectors (base cut + side cut + y)
      let events := (replayEvents (F.arrays cut).side score left right r).out
      let live := (compileLives events.length 0 events).out
      ∀ q ∈ live.queries, ∀ hId : q.id < r.store.size,
        AreaBuckets.Best q.query.point (fun w => w ∈ live.writes ∧ w.fits q.query) chosen.out[q.id]) :
    let cut := i.physical.port.cut
    let r : Result H := ⟨cut, (runCut (F.arrays cut)).out⟩
    Best vectors (vertex i.rank) ((physicalPorts terrain vertex).InputWords outputs i)
      (getPort prep (commitCut prep r rankVertex vectors read write chosen).out i.physical.port) := by
  intro cut r
  let P := physicalPorts terrain vertex
  let A := F.arrays cut
  let runtimeStates := fun id => getPort prep read ⟨cut, id⟩
  let portId := fun o : DepartingPort terrain => o.physical.port.id
  let scores := fun id => (runtimeStates id).map Prefix.score
  let left := fun x => rankVector rankVertex vectors (base cut + x)
  let right := fun y => rankVector rankVertex vectors (base cut + side cut + y)
  let layout : Layout F hPad (prep).ports (prep).entry := CutSchedule.SparseLiveAssembly.layout F hPad hX hG fallback test hTest
  obtain ⟨y, lo, hi, hRank, _, hQuery⟩ := live_in_side hG fallback test layout i.rank.isLt i.retained
  obtain ⟨j, hQueryAt⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hQuery)
  let D := prepareCutDecode F hPad hX hG fallback test hTest vertex i y lo hi hQuery
  have hv : rankVertex (base cut + side cut + y) = some (vertex i.rank) := by rw [← hRank]; exact hVertex i.rank
  have hRight : right y = vectors (P.arrive i) := by simp [right, rankVector, hv, P, physicalPorts]
  let es := (replayEvents A.side scores left right r.runtime).out
  let live := (compileLives es.length 0 es).out
  let q : TaggedQuery := ⟨i.physical.port.id, ⟨j, lo, hi, right y⟩⟩
  have hTagged : es[j]? = some (.query i.physical.port.id lo hi (right y)) := by
    change (r.runtime.records.reverse.map (recordEvent A.side scores left right))[j]? = _
    rw [List.getElem?_map, hQueryAt]
    rfl
  have hQ : q ∈ live.queries := by
    simpa only [q, live, Nat.zero_add] using
      AreaBuckets.compileLives_query_mem es.length 0 es j i.physical.port.id lo hi (right y) hTagged
  have hIds := runCut_record_ids A
  have hID := CutSchedule.SparseLivePorts.record_id_valid hQuery
  let encoding := cut_live_encoding A (F.models cut) (OrderedGraph.padNat_capped hX) (hG cut)
    P vectors runtimeStates portId D.decode left right i hQueryAt hRight
    (fun t key id flag hRecord hPath => by
      obtain ⟨hId, hCross, hVal⟩ := D.decode_record t key id flag hRecord hPath
      refine ⟨hId, hCross, ?_⟩
      have hLeft : rankVertex (base cut + key) = some (vertex (D.decode id).rank) := by
        rw [← hVal]
        exact hVertex _
      simp [left, rankVector, hLeft, P, physicalPorts])
    D.encode_port
  let winner := chosen.out[i.physical.port.id]
  have hBest : AreaBuckets.Best (right y) (fun w => w ∈ live.writes ∧ w.fits q.query) winner :=
    hChosen q hQ hID
  have hWinner := encoding.scoreBest hBest
  change ScoreBest (P.crossScore vectors (fun o => runtimeStates (portId o)) i) (fun o => P.cross o i)
    (winner.map fun w => D.decode w.id) at hWinner
  have hOpt := P.followWrite_correct_at vectors (fun o => runtimeStates (portId o)) outputs i hTail
    (fun o ho => by
      have hoCut := prepared_cross_cut_eq F hG fallback test vertex o i ho
      have he : o.physical.port = ⟨cut, portId o⟩ := by
        change o.physical.port = ⟨i.physical.port.cut, o.physical.port.id⟩
        rw [← hoCut]
      change Best vectors (vertex o.rank) (outputs o) (runtimeStates (portId o))
      simpa only [runtimeStates, ← he] using hStates o ho) _ hWinner
  have he : i.physical.port = ⟨cut, i.physical.port.id⟩ := rfl
  have hCommit := commitCut_get_query prep r rankVertex vectors read write chosen (prepared_address_injective F hG fallback test)
    hIds hQuery (he ▸ hAddr) hWithin
  rw [hv] at hCommit
  rw [← Array.getElem_eq_getD (h := by simpa only [Vector.size_toArray] using hID), Vector.getElem_toArray] at hCommit
  change Best vectors (P.arrive i) (P.InputWords outputs i)
    (getPort prep (commitCut prep r rankVertex vectors read write chosen).out i.physical.port)
  rw [he, hCommit]
  change Best vectors (P.arrive i) (P.InputWords outputs i)
    ((some (P.arrive i)).bind fun v => winner.bind fun w => (runtimeStates w.id).bind fun parent => some (parent.extend vectors v).out)
  cases hWin : winner with
  | none => simpa [Ports.followWrite, hWin] using hOpt
  | some w =>
    have hB := hBest
    rw [hWin] at hB
    obtain ⟨hW, hFit⟩ := hB.1
    obtain ⟨t, flag, d, hWrite, hd, _⟩ := AreaBuckets.fittingWrite_origin A (hG cut) scores left right hQueryAt hW hFit
    have hOutput := AreaBuckets.original_write_is_output A (hG cut) hWrite
    have hLen : es.length = r.runtime.records.length := AreaBuckets.replayEvents_length A.side scores left right r.runtime
    have hw : w ∈ (compileLives r.runtime.records.length 0 es).out.writes := by simpa only [live, hLen] using hW
    obtain ⟨path, hPath, _⟩ := (AreaBuckets.scored_cut_path_iff A (F.models cut) (OrderedGraph.padNat_capped hX)
      (hG cut) scores left right hQueryAt hOutput ⟨d, hd⟩).mpr ⟨w, hw, rfl, hFit⟩
    have hID := (D.decode_record t w.key w.id flag hWrite ⟨path, hPath⟩).1
    cases hPrefix : runtimeStates w.id <;> simpa [Ports.followWrite, hWin, portId, hID, hPrefix] using hOpt

include hPad hX hTest in
theorem applyPreparedCut_optimal (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (read write : Scores n) (i : ArrivingPort terrain) (outputs : DepartingPort terrain → List (Fin n) → Prop)
    {a : Nat} (hAddr : address (prep).offsets i.physical.port = some a) (hWithin : a < write.size)
    (hTail : ∀ o vs, (physicalPorts terrain vertex).cross o i → outputs o vs → ∃ before, vs = before ++ [vertex o.rank])
    (hStates : ∀ o, (physicalPorts terrain vertex).cross o i →
      Best vectors (vertex o.rank) (outputs o) (getPort prep read o.physical.port)) :
    let cut := i.physical.port.cut
    let r : Result H := ⟨cut, (runCut (F.arrays cut)).out⟩
    Best vectors (vertex i.rank) ((physicalPorts terrain vertex).InputWords outputs i)
      (getPort prep (applyCut B prep r rankVertex vectors read write).out i.physical.port) := by
  intro cut r
  refine commitPreparedCut_optimal F hPad hX hG fallback test hTest vertex rankVertex hVertex vectors read write i outputs
    hAddr hWithin hTail hStates (cutRead B prep r rankVertex vectors read) ?_
  have hLen : r.runtime.records.length ≤ 6 * side cut := by
    have h := AreaBuckets.replayEvents_length_cut (F.arrays cut) (hG cut) (fun _ => none) (fun _ => (0, 0)) (fun _ => (0, 0))
    rw [AreaBuckets.replayEvents_length, F.side_eq cut] at h
    exact h
  intro cut' runtime score left right events live
  change ∀ q ∈ (compileLives events.length 0 events).out.queries, ∀ hId : q.id < runtime.store.size,
    AreaBuckets.Best q.query.point (fun w => w ∈ (compileLives events.length 0 events).out.writes ∧ w.fits q.query)
      (cutRead B prep r rankVertex vectors read).out[q.id]
  dsimp only [events, cut', runtime, score, left, right]
  rw [F.side_eq i.physical.port.cut]
  exact cutRead_correct B prep r rankVertex vectors read (F.arrays cut) rfl hLen

end Prepared

end ConvexLean.AreaRecurrence
