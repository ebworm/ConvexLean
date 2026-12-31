import ConvexLean.AreaWriteRouting
import ConvexLean.CutReplayPorts

/-! The writes admitted to one scored bucket query are exactly the
reachable original departure ports linked to that arrival in the cut DAG. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open CutSchedule (Arrays Operation program query_path_exact)
open CutSchedule.OfflineTimeTree (Runtime Replay latest padHeight runCut runCut_replay
  mem_present_slice padHeight_fits)
open QueryAggregates (Store Output Arc)
open PathRepresentation (Walk)
open AreaEnvelope (value)

private theorem Replay_writes_named {g : Store} {old cur : List (Option Nat)}
    {events : List (Operation × Option Nat)} (h : Replay g old events cur) :
    ∀ t x f, (Operation.write t x f, none) ∉ events := by
  induction h with
  | nil => simp
  | write _ _ ih => simp [ih]
  | query _ _ ih => simp [ih]

private theorem Replay_write_output {g : Store} {old cur : List (Option Nat)}
    {events : List (Operation × Option Nat)} (h : Replay g old events cur) {t x a : Nat} {flag : Bool}
    (hm : (Operation.write t x flag, some a) ∈ events) : Output g a := by
  induction h with
  | nil => simp at hm
  | write ho _ ih =>
    rcases List.mem_cons.mp hm with he | hTail
    · have he' := Option.some.inj (congrArg Prod.snd he)
      exact he'.symm ▸ ho
    · exact ih hTail
  | query _ _ ih =>
    rcases List.mem_cons.mp hm with he | hTail
    · have hm := congrArg Prod.fst he
      cases hm
    · exact ih hTail

private theorem replayRecords (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side) :
    let r := (runCut A).out
    r.records.reverse.map Prod.fst = (program A).out ∧
    ∃ cur, Replay r.store (List.replicate (2 ^ padHeight A.side) none) r.records.reverse cur := by
  intro r
  obtain ⟨cur, _, _, records, hRecords, hMap, hReplay⟩ := (runCut_replay A hG).content
  change r.records = records.reverse ++ [] at hRecords
  simp only [List.append_nil] at hRecords
  rw [hRecords, List.reverse_reverse]
  exact ⟨hMap, cur, hReplay⟩

theorem original_write_is_output (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side)
    {t x id : Nat} {flag : Bool} (h : (.write t x flag, some id) ∈ (runCut A).out.records) :
    Output (runCut A).out.store id := by
  obtain ⟨_, cur, hReplay⟩ := replayRecords A hG
  exact Replay_write_output hReplay (List.mem_reverse.mpr h)

theorem original_write_in_program (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side)
    {t x id : Nat} {flag : Bool} (h : (.write t x flag, some id) ∈ (runCut A).out.records) :
    Operation.write t x flag ∈ (program A).out := by
  rw [← (replayRecords A hG).1]
  exact List.mem_map_of_mem (List.mem_reverse.mpr h)

theorem compileLives_query_mem {keys : Nat} (stop base : Nat) (es : List (AreaEvent keys))
    (j id lo hi : Nat) (p : Point) (h : es[j]? = some (.query id lo hi p)) :
    (⟨id, ⟨base + j, lo, hi, p⟩⟩ : TaggedQuery) ∈ (compileLives stop base es).out.queries := by
  induction es generalizing base j with
  | nil => simp at h
  | cons e es ih =>
    cases j with
    | zero =>
      obtain rfl : e = .query id lo hi p := by simpa using h
      simp [compileLives]
    | succ j =>
      have hTail := ih (base + 1) j (by simpa using h)
      have he : base + (j + 1) = base + 1 + j := by omega
      rw [he]
      cases e with
      | write => exact hTail
      | query => exact List.mem_cons_of_mem _ hTail
      | discard => exact hTail

theorem scored_cut_path_iff {G : OrderedGraph Nat} {base : Nat} (A : Arrays)
    (hA : CutSchedule.Offset.Models G base A) (hX : G.Capped)
    (hG : ∀ y x, A.g y = some x → x < A.side)
    (score : Nat → Option ℝ) (left right : Nat → Point)
    {j y lo hi input output : Nat}
    (hQuery : (runCut A).out.records.reverse[j]? = some (.query y lo hi, some input))
    (hOutput : Output (runCut A).out.store output) (hFinite : ∃ d, score output = some d) :
    let r := (runCut A).out
    let live := (compileLives r.records.length 0 (replayEvents A.side score left right r).out).out
    (∃! path, Walk (Arc r.store) output input path) ↔
      ∃ w ∈ live.writes, w.id = output ∧ w.fits ⟨j, lo, hi, right y⟩ := by
  intro r live
  let records := r.records.reverse
  have hAt : records[j]? = some (.query y lo hi, some input) := hQuery
  obtain ⟨hMap, cur, hReplay⟩ := replayRecords A hG
  change records.map Prod.fst = (program A).out at hMap
  have hOp : (program A).out[j]? = some (.query y lo hi) := by
    rw [← hMap, List.getElem?_map, hAt]
    rfl
  obtain ⟨present, hPre, hMatch⟩ := hReplay.query_at hAt
  have hPrefix : (records.take j).map Prod.fst = (program A).out.take j := by rw [List.map_take, hMap]
  have hCap : A.side ≤ 2 ^ padHeight A.side := (Nat.le_mul_of_pos_left _ (by decide : 0 < (6 : Nat))).trans
    (padHeight_fits A.side)
  have hTime : j < r.records.length := by
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hAt
    simpa only [records, List.length_reverse] using hj
  have hTagged : (replayEvents A.side score left right r).out[j]? = some (.query input lo hi (right y)) := by
    change (records.map (recordEvent A.side score left right))[j]? = _
    rw [List.getElem?_map, hAt]
    rfl
  have hHiSide : hi ≤ A.side := by
    have hQ := (CutSchedule.program_mem A).mp (List.mem_of_getElem? hOp)
    obtain ⟨last, hLast, hRow⟩ := CutSchedule.row_query_iff.mp hQ.2
    obtain ⟨a, b, he, _, hb⟩ := CutSchedule.partition_nonempty y (last + 1) _ hRow
    cases he
    have := hG _ _ hLast
    omega
  constructor
  · intro hPath
    obtain ⟨x, t, hLo, hHi, _, hLast⟩ := (query_path_exact hA hX hG hCap hOp hPrefix hPre hMatch hOutput).mp hPath
    obtain ⟨d, hd⟩ := hFinite
    have hMarker : ∀ t x flag, (Operation.write t x flag, none) ∉ r.records := by
      intro t x f h
      exact Replay_writes_named hReplay t x f (List.mem_reverse.mpr h)
    obtain ⟨w, hw, hFit, hId, _, _⟩ := replay_latest_current A.side score left right r hMarker hTime hTagged
      ⟨x, hHi.trans_le hHiSide⟩ t output d hLast hd hLo hHi
    exact ⟨w, hw, hId, hFit⟩
  · rintro ⟨w, hw, rfl, ⟨⟨hStart, hStop⟩, hLo, hHi⟩⟩
    obtain ⟨t, _, hLast, _, _⟩ := replay_current_latest A.side score left right r hTime hTagged hw hStart hStop
    have hx : w.key < (List.replicate (2 ^ padHeight A.side) (none : Option Nat)).length := by
      simpa using hHi.trans_le (hHiSide.trans hCap)
    have hValue := hPre.key_value hx
    rw [hLast] at hValue
    have hAtKey : present[w.key]? = some (some w.id) := by simpa using hValue
    exact hMatch.unique w.id (mem_present_slice.mpr ⟨w.key, hLo, hHi, hAtKey⟩)

theorem replay_scored_cut_argmax {G : OrderedGraph Nat} {base : Nat} (B : SupportBatch) (A : Arrays)
    (hA : CutSchedule.Offset.Models G base A) (hX : G.Capped) (hG : ∀ y x, A.g y = some x → x < A.side)
    (score : Nat → Option ℝ) (left right : Nat → Point) (H : Nat)
    (hRecords : (runCut A).out.records.length ≤ 2 ^ H) (hKeys : A.side ≤ 2 ^ H)
    {j y lo hi input : Nat} (hQuery : (runCut A).out.records.reverse[j]? = some (.query y lo hi, some input))
    (hId : input < (runCut A).out.store.size) :
    let r := (runCut A).out
    let es := (replayEvents A.side score left right r).out
    let live := (compileLives es.length 0 es).out
    let reached := fun out => Output r.store out ∧ (∃ d, score out = some d) ∧ ∃! path, Walk (Arc r.store) out input path
    match (replayAreaCut B H A.side r.store.size score left right r).out[input] with
    | none => ∀ out, ¬ reached out
    | some w => reached w.id ∧ (w ∈ live.writes ∧ w.fits ⟨j, lo, hi, right y⟩) ∧
      (∃ d, score w.id = some d ∧ w.lift = AreaEnvelope.write (left w.key) d) ∧
      ∀ out, reached out → ∃ other ∈ live.writes, other.id = out ∧
        other.fits ⟨j, lo, hi, right y⟩ ∧ value (right y) other.lift ≤ value (right y) w.lift := by
  intro r es live reached
  have hTime : j < r.records.length := by
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hQuery
    simpa only [List.length_reverse] using hj
  have hTagged : es[j]? = some (.query input lo hi (right y)) := by
    change (r.records.reverse.map (recordEvent A.side score left right))[j]? = _
    rw [List.getElem?_map, hQuery]
    rfl
  let q : TaggedQuery := ⟨input, ⟨j, lo, hi, right y⟩⟩
  have hLen : es.length = r.records.length := replayEvents_length A.side score left right r
  have hQmem : q ∈ live.queries := by
    simpa only [q, live, Nat.zero_add] using compileLives_query_mem es.length 0 es j input lo hi (right y) hTagged
  have hIds := CutSchedule.OfflineTimeTree.runCut_record_ids A
  have hBest := replayAreaCut_correct B H A.side r.store.size score left right r hRecords hKeys hIds q hQmem hId
  have hReach (out : Nat) (ho : reached out) : ∃ w ∈ live.writes, w.id = out ∧ w.fits q.query :=
    by simpa only [live, hLen, q] using
      (scored_cut_path_iff A hA hX hG score left right hQuery ho.1 ho.2.1).mp ho.2.2
  change Best q.query.point (fun w => w ∈ live.writes ∧ w.fits q.query)
    (replayAreaCut B H A.side r.store.size score left right r).out[input] at hBest
  cases hWin : (replayAreaCut B H A.side r.store.size score left right r).out[input] with
  | none =>
    rw [hWin] at hBest
    intro out hOut
    obtain ⟨w, hw, _, hFit⟩ := hReach out hOut
    exact hBest w ⟨hw, hFit⟩
  | some w =>
    rw [hWin] at hBest
    obtain ⟨hw, hFit⟩ := hBest.1
    have hw' : w ∈ (compileLives r.records.length 0 es).out.writes := by
      simpa only [live, hLen] using hw
    obtain ⟨t, d, hLast, hd, hLift⟩ := replay_current_latest A.side score left right r hTime hTagged hw' hFit.1.1 hFit.1.2
    obtain ⟨_, cur, hReplay⟩ := replayRecords A hG
    obtain ⟨_, hPrefix, _⟩ := hReplay.query_at hQuery
    obtain ⟨flag, hRaw⟩ := hPrefix.latest_origin hLast
    have hOut := Replay_write_output hPrefix hRaw
    have hPath := (scored_cut_path_iff A hA hX hG score left right hQuery hOut ⟨d, hd⟩).mpr ⟨w, hw', rfl, hFit⟩
    refine ⟨⟨hOut, ⟨d, hd⟩, hPath⟩, ⟨hw, hFit⟩, ⟨d, hd, hLift⟩, ?_⟩
    intro out hOut
    obtain ⟨other, ho, hId, hFit⟩ := hReach out hOut
    exact ⟨other, ho, hId, hFit, hBest.2 other ⟨ho, hFit⟩⟩

theorem fittingWrite_origin (A : Arrays)
    (hG : ∀ y x, A.g y = some x → x < A.side)
    (score : Nat → Option ℝ) (left right : Nat → Point)
    {j y lo hi input : Nat} (hQuery : (runCut A).out.records.reverse[j]? = some (.query y lo hi, some input))
    {w : Write} :
    let r := (runCut A).out
    let es := (replayEvents A.side score left right r).out
    let live := (compileLives es.length 0 es).out
    w ∈ live.writes → w.fits ⟨j, lo, hi, right y⟩ →
      ∃ t flag d, (.write t w.key flag, some w.id) ∈ r.records ∧ score w.id = some d ∧
        w.lift = AreaEnvelope.write (left w.key) d := by
  intro r es live hw hFit
  have hTime : j < r.records.length := by
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hQuery
    simpa only [List.length_reverse] using hj
  have hTagged : es[j]? = some (.query input lo hi (right y)) := by
    change (r.records.reverse.map (recordEvent A.side score left right))[j]? = _
    rw [List.getElem?_map, hQuery]
    rfl
  have hLen : es.length = r.records.length := replayEvents_length A.side score left right r
  have hw' : w ∈ (compileLives r.records.length 0 es).out.writes := by
    simpa only [live, hLen] using hw
  obtain ⟨t, d, hLast, hd, hLift⟩ := replay_current_latest A.side score left right r hTime hTagged hw' hFit.1.1 hFit.1.2
  obtain ⟨_, cur, hReplay⟩ := replayRecords A hG
  obtain ⟨_, hPrefix, _⟩ := hReplay.query_at hQuery
  obtain ⟨flag, hRaw⟩ := hPrefix.latest_origin hLast
  exact ⟨t, flag, d, List.mem_reverse.mp (List.mem_of_mem_take hRaw), hd, hLift⟩

end ConvexLean.AreaBuckets
