import ConvexLean.AreaCutLanguage
import ConvexLean.AreaHistory
import ConvexLean.AreaPreparedCut

/-! Translate the measured cut answer from lifted coordinates to the
score recurrence for the path prefixes that enter the cut. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch Write replayAreaCut replayEvents compileLives fittingWrite_origin replay_scored_cut_argmax)
open AreaEnvelope (value value_write)
open CutSchedule (Arrays Operation)
open CutSchedule.OfflineTimeTree (runCut)
open QueryAggregates (Output Arc)
open PathRepresentation (Walk)

variable {Vertex InputPort : Type*}

theorem replay_crossScore_best {G : OrderedGraph Nat} {base : Nat}
    (B : SupportBatch) (A : Arrays) (hA : CutSchedule.Offset.Models G base A)
    (hX : G.Capped) (hG : ∀ y x, A.g y = some x → x < A.side)
    (P : Ports Vertex InputPort Nat) (vectors : Vertex → Point) (states : Nat → Option (Prefix Vertex))
    (left right : Nat → Point) (H : Nat) (i : InputPort)
    (hRecords : (runCut A).out.records.length ≤ 2 ^ H) (hKeys : A.side ≤ 2 ^ H)
    {j y lo hi input : Nat} (hQuery : (runCut A).out.records.reverse[j]? = some (.query y lo hi, some input))
    (hId : input < (runCut A).out.store.size)
    (hCross : ∀ out, P.cross out i ↔ Output (runCut A).out.store out ∧
      ∃! path, Walk (Arc (runCut A).out.store) out input path)
    (hLeft : ∀ t key id flag, (.write t key flag, some id) ∈ (runCut A).out.records →
      left key = vectors (P.depart id))
    (hRight : right y = vectors (P.arrive i)) :
    let r := (runCut A).out
    let scores := fun out => (states out).map Prefix.score
    let selected := (replayAreaCut B H A.side r.store.size scores left right r).out[input]
    ScoreBest (P.crossScore vectors states i) (fun o => P.cross o i) (selected.map Write.id) := by
  intro r scores selected
  let es := (replayEvents A.side scores left right r).out
  let live := (compileLives es.length 0 es).out
  have hArgmax := replay_scored_cut_argmax B A hA hX hG scores left right H hRecords hKeys hQuery hId
  have hScore (w : Write) (hw : w ∈ live.writes) (hFit : w.fits ⟨j, lo, hi, right y⟩) :
      P.crossScore vectors states i w.id = some (value (right y) w.lift) := by
    obtain ⟨t, flag, d, hRaw, hd, hLift⟩ := fittingWrite_origin A hG scores left right hQuery hw hFit
    have hCoord := hLeft t w.key w.id flag hRaw
    have hScore : (states w.id).map Prefix.score = some d := hd
    rw [hLift, value_write, hCoord, hRight]
    cases hs : states w.id with
    | none => simp [hs] at hScore
    | some p =>
      simp only [hs, Option.map_some, Option.some.injEq] at hScore
      simp [Ports.crossScore, hs, hScore]
  have hFinite (out : Nat) (v : ℝ) (hv : P.crossScore vectors states i out = some v) :
      ∃ d, scores out = some d := by
    cases hs : states out with
    | none => simp [Ports.crossScore, hs] at hv
    | some p => exact ⟨p.score, by simp [scores, hs]⟩
  change (match selected with
    | none => ∀ out, ¬ (Output r.store out ∧ (∃ d, scores out = some d) ∧ ∃! path, Walk (Arc r.store) out input path)
    | some w => _ ) at hArgmax
  cases hSelected : selected with
  | none =>
    rw [hSelected] at hArgmax
    intro out v hCrossOut hv
    obtain ⟨hOut, hPath⟩ := (hCross out).mp hCrossOut
    exact hArgmax out ⟨hOut, hFinite out v hv, hPath⟩
  | some w =>
    rw [hSelected] at hArgmax
    obtain ⟨⟨hOut, _, hPath⟩, ⟨hw, hFit⟩, _, hMax⟩ := hArgmax
    refine ⟨(hCross w.id).mpr ⟨hOut, hPath⟩, value (right y) w.lift, hScore w hw hFit, ?_⟩
    intro o v ho hv
    obtain ⟨hOut', hPath'⟩ := (hCross o).mp ho
    obtain ⟨other, hOther, hName, hOtherFit, hBound⟩ := hMax o ⟨hOut', hFinite o v hv, hPath'⟩
    have he := hScore other hOther hOtherFit
    rw [hName, hv] at he
    exact (Option.some.inj he).trans_le hBound

open DyadicCuts (CutIndex base side)
open CutSchedule.SparseCutRuns (Port Result)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (address)

theorem applyCut_optimal_query {n H : Nat} {G : OrderedGraph Nat} (B : SupportBatch)
    (cut : CutIndex H) (A : Arrays) (hA : CutSchedule.Offset.Models G (base cut) A)
    (hX : G.Capped) (hG : ∀ y x, A.g y = some x → x < A.side) (hSide : A.side = side cut)
    (prep : Prepared H) (vertex : RankMap n) (vectors : Fin n → Point) (read write : Scores n)
    (P : Ports (Fin n) InputPort Nat) (i : InputPort) (outputs : Nat → List (Fin n) → Prop)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    {j y lo hi input a : Nat} (hQuery : (runCut A).out.records.reverse[j]? = some (.query y lo hi, some input))
    (hId : input < (runCut A).out.store.size) (hp : address prep.offsets ⟨cut, input⟩ = some a) (hSize : a < write.size)
    (hCross : ∀ out, P.cross out i ↔ Output (runCut A).out.store out ∧
      ∃! path, Walk (Arc (runCut A).out.store) out input path)
    (hLeft : ∀ t key id flag, (.write t key flag, some id) ∈ (runCut A).out.records →
      rankVector vertex vectors (base cut + key) = vectors (P.depart id))
    (hRight : vertex (base cut + side cut + y) = some (P.arrive i))
    (hTail : ∀ o qs, outputs o qs → ∃ before, qs = before ++ [P.depart o])
    (hStates : ∀ o, Best vectors (P.depart o) (outputs o) (getPort prep read ⟨cut, o⟩)) :
    let r : Result H := ⟨cut, (runCut A).out⟩
    Best vectors (P.arrive i) (P.InputWords outputs i)
      (getPort prep (applyCut B prep r vertex vectors read write).out ⟨cut, input⟩) := by
  intro r
  have hSpan : 6 * side cut ≤ 2 ^ (cut.1.val + 3) := by
    rw [side, pow_add]
    simpa only [Nat.mul_comm (2 ^ cut.1.val) (2 ^ 3)] using
      Nat.mul_le_mul_right (2 ^ cut.1.val) (by decide : 6 ≤ 2 ^ 3)
  have hRecords' : (runCut A).out.records.length ≤ 6 * A.side := by
    have h := congrArg List.length (CutSchedule.OfflineTimeTree.runCut_trace A hG)
    simp only [List.length_reverse, List.length_map] at h
    rw [h]
    exact CutSchedule.program_length_le A
  have hRecords : (runCut A).out.records.length ≤ 2 ^ (cut.1.val + 3) := hRecords'.trans (by simpa only [hSide] using hSpan)
  have hKeys : A.side ≤ 2 ^ (cut.1.val + 3) := by
    rw [hSide]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < (6 : Nat))).trans hSpan
  let states := fun out => getPort prep read ⟨cut, out⟩
  let left := fun key => rankVector vertex vectors (base cut + key)
  let right := fun key => rankVector vertex vectors (base cut + side cut + key)
  let chosen := cutRead B prep r vertex vectors read
  have hAt : right y = vectors (P.arrive i) := by simp [right, rankVector, hRight]
  have hBest := replay_crossScore_best B A hA hX hG P vectors states left right (cut.1.val + 3) i
    hRecords hKeys hQuery hId hCross hLeft hAt
  simp only [hSide] at hBest
  change ScoreBest (P.crossScore vectors states i) (fun o => P.cross o i) (chosen.out[input].map Write.id) at hBest
  have hFollow := P.followWrite_correct vectors states outputs hTail hStates i _ hBest
  have hMember : (.query y lo hi, some input) ∈ r.runtime.records := List.mem_reverse.mp (List.mem_of_getElem? hQuery)
  have hNodup := CutSchedule.OfflineTimeTree.runCut_record_ids A
  rw [applyCut_get_query B prep r vertex vectors read write hAddress hNodup hMember hp hSize, hRight]
  change Best vectors (P.arrive i) (P.InputWords outputs i)
    ((some (P.arrive i)).bind fun v => (chosen.out.toArray.getD input none).bind fun w =>
      (states w.id).bind fun parent => some (parent.extend vectors v).out)
  rw [← Array.getElem_eq_getD (h := by simpa only [Vector.size_toArray] using hId), Vector.getElem_toArray]
  cases hPick : chosen.out[input] with
  | none => simpa [Ports.followWrite, hPick] using hFollow
  | some w => cases hPrefix : states w.id <;> simpa [Ports.followWrite, hPick, hPrefix] using hFollow

end ConvexLean.AreaRecurrence
