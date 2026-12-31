import ConvexLean.AreaCutOptimize
import ConvexLean.SparseConnectionUnique

/-! A cut's live score transition can decode its actual write IDs to
physical departing ports. Only writes linked to the queried input are
needed to identify a departing port. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch compileLives replayEvents Write replay_scored_cut_argmax fittingWrite_origin
  scored_cut_path_iff original_write_is_output)
open AreaEnvelope (value value_write)
open CutSchedule (Arrays Operation)
open CutSchedule.OfflineTimeTree (runCut)
open CutSchedule.SparseCutRuns (cut_route_unique)
open QueryAggregates (Arc)
open PathRepresentation (Walk)

variable {Vertex InputPort OutputPort : Type*}

def cut_live_encoding {G : OrderedGraph Nat} {base : Nat} (A : Arrays)
    (hA : CutSchedule.Offset.Models G base A) (hX : G.Capped) (hG : ∀ y x, A.g y = some x → x < A.side)
    (P : Ports Vertex InputPort OutputPort) (vectors : Vertex → Point)
    (runtimeStates : Nat → Option (Prefix Vertex)) (portId : OutputPort → Nat) (decode : Nat → OutputPort)
    (left right : Nat → Point) (i : InputPort)
    {j y lo hi input : Nat} (hQuery : (runCut A).out.records.reverse[j]? = some (.query y lo hi, some input))
    (hRight : right y = vectors (P.arrive i))
    (hDecoded : ∀ t key id flag, (.write t key flag, some id) ∈ (runCut A).out.records →
      (∃ path, Walk (Arc (runCut A).out.store) id input path) →
      portId (decode id) = id ∧ P.cross (decode id) i ∧ left key = vectors (P.depart (decode id)))
    (hReaches : ∀ o, P.cross o i → ∃ t key flag, (.write t key flag, some (portId o)) ∈ (runCut A).out.records ∧
      (∃ path, Walk (Arc (runCut A).out.store) (portId o) input path) ∧ decode (portId o) = o) :
    let r := (runCut A).out
    let score := fun out => (runtimeStates out).map Prefix.score
    let es := (replayEvents A.side score left right r).out
    let live := (compileLives es.length 0 es).out
    CutPortEncoding P vectors (fun o => runtimeStates (portId o)) i live.writes ⟨j, lo, hi, right y⟩ := by
  intro r score es live
  have hLen : es.length = r.records.length := AreaBuckets.replayEvents_length A.side score left right r
  have hQueryMember : (.query y lo hi, some input) ∈ r.records := List.mem_reverse.mp (List.mem_of_getElem? hQuery)
  refine ⟨fun w => decode w.id, ?_, ?_⟩
  · intro w hw hFit
    obtain ⟨t, flag, d, hWrite, hd, hLift⟩ := fittingWrite_origin A hG score left right hQuery hw hFit
    have hOutput := original_write_is_output A hG hWrite
    have hw' : w ∈ (compileLives r.records.length 0 es).out.writes := by
      simpa only [live, hLen] using hw
    obtain ⟨path, hPath, _⟩ := (scored_cut_path_iff A hA hX hG score left right hQuery hOutput ⟨d, hd⟩).mpr
      ⟨w, hw', rfl, hFit⟩
    obtain ⟨hId, hCross, hLeft⟩ := hDecoded t w.key w.id flag hWrite ⟨path, hPath⟩
    refine ⟨hCross, ?_⟩
    simp only [Ports.crossScore, hId, hLift, value_write, hLeft, hRight]
    cases hState : runtimeStates w.id with
    | none => simp [score, hState] at hd
    | some z =>
      have hz : z.score = d := by simpa only [score, hState, Option.map_some, Option.some.injEq] using hd
      simp [hState, hz]
  · intro o v ho hv
    obtain ⟨t, key, flag, hWrite, ⟨path, hPath⟩, hDecl⟩ := hReaches o ho
    have hOutput := original_write_is_output A hG hWrite
    have hUnique : ∃! other, Walk (Arc r.store) (portId o) input other :=
      ⟨path, hPath, fun other he => cut_route_unique hG hWrite hQueryMember he hPath⟩
    cases hState : runtimeStates (portId o) with
    | none => simp [Ports.crossScore, hState] at hv
    | some z =>
      have hz : score (portId o) = some z.score := by simp only [score, hState, Option.map_some]
      obtain ⟨w, hw, hName, hFit⟩ := (scored_cut_path_iff A hA hX hG score left right hQuery hOutput ⟨z.score, hz⟩).mp hUnique
      have hw' : w ∈ live.writes := by simpa only [live, hLen] using hw
      obtain ⟨t', flag', d, hWrite', hd, hLift⟩ := fittingWrite_origin A hG score left right hQuery hw' hFit
      have hScore : z.score = d := Option.some.inj (hz.symm.trans (hName ▸ hd))
      have hLeft : left w.key = vectors (P.depart o) := by
        have hR : ∃ path, Walk (Arc r.store) w.id input path := ⟨path, hName.symm ▸ hPath⟩
        simpa only [hName, hDecl] using (hDecoded t' w.key w.id flag' hWrite' hR).2.2
      refine ⟨w, hw', hFit, by rw [hName, hDecl], ?_⟩
      rw [hLift, value_write, hLeft, hRight, ← hScore]
      exact (Option.some.inj (by simpa only [Ports.crossScore, hState, Option.map_some] using hv))

end ConvexLean.AreaRecurrence
