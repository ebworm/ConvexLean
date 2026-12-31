import ConvexLean.AreaCutProgram
import ConvexLean.SparseCutRuns

/-! Replay a prepared cut runtime's chronological records for one score
layer. Discarded queries and unreachable writes retain their timestamps. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open Cost (Counted)
open AreaEnvelope (write)
open CutSchedule (Arrays Operation)
open CutSchedule.OfflineTimeTree (Runtime runCut)

def recordEvent (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point) :
    Operation × Option Nat → AreaEvent keys
  | (.write _ x _, op) =>
    if h : x < keys then
      .write ⟨x, h⟩ (op.bind fun id => (score id).map fun d => (id, write (left x) d))
    else .discard
  | (.query y lo hi, some id) => .query id lo hi (right y)
  | (.query .., none) => .discard

def replayEvents (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point) (r : Runtime) :
    Counted (List (AreaEvent keys)) :=
  ⟨r.records.reverse.map (recordEvent keys score left right), 20 * r.records.length + 4⟩

theorem replayEvents_length (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point) (r : Runtime) :
    (replayEvents keys score left right r).out.length = r.records.length := by
  simp [replayEvents]

theorem replayEvents_length_cut (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side)
    (score : Nat → Option ℝ) (left right : Nat → Point) :
    (replayEvents A.side score left right (runCut A).out).out.length ≤ 6 * A.side := by
  rw [replayEvents_length]
  have hTrace := congrArg List.length (CutSchedule.OfflineTimeTree.runCut_trace A hG)
  simp only [List.length_reverse, List.length_map] at hTrace
  rw [hTrace]
  exact CutSchedule.program_length_le A

theorem compileLives_query_origin {keys : Nat} (stop base : Nat) (es : List (AreaEvent keys))
    (q : TaggedQuery) (hq : q ∈ (compileLives stop base es).out.queries) :
    ∃ j, q.query.time = base + j ∧ es[j]? = some (.query q.id q.query.lo q.query.hi q.query.point) := by
  induction es generalizing base with
  | nil => simp [compileLives] at hq
  | cons e es ih =>
    have hNext (h : q ∈ (compileLives stop (base + 1) es).out.queries) :
        ∃ j, q.query.time = base + j ∧ (e :: es)[j]? = some (.query q.id q.query.lo q.query.hi q.query.point) := by
      obtain ⟨j, ht, hj⟩ := ih (base + 1) h
      exact ⟨j + 1, by simpa only [Nat.add_right_comm base 1, Nat.add_assoc] using ht, by simpa using hj⟩
    cases e with
    | write x s => exact hNext hq
    | discard => exact hNext hq
    | query id lo hi point =>
      simp only [compileLives, List.mem_cons] at hq
      rcases hq with hq | hq
      · subst q; exact ⟨0, rfl, rfl⟩
      · exact hNext hq

private theorem recordIndex_unique {rs : List (Operation × Option Nat)}
    (hUnique : (rs.filterMap Prod.snd).Nodup) {i j k : Nat} {r s : Operation}
    (hi : rs[i]? = some (r, some k)) (hj : rs[j]? = some (s, some k)) : i = j ∧ r = s := by
  induction rs generalizing i j with
  | nil => simp at hi
  | cons head tail ih =>
    have hTail : (tail.filterMap Prod.snd).Nodup := by
      cases h : head.2 with
      | none => simpa [h] using hUnique
      | some a =>
        have hn : (a :: tail.filterMap Prod.snd).Nodup := by simpa [h] using hUnique
        exact hn.of_cons
    cases i with
    | zero =>
      have hHead : head = (r, some k) := by simpa using hi
      subst head
      cases j with
      | zero => simpa using hj
      | succ j =>
        have hj' : tail[j]? = some (s, some k) := by simpa using hj
        have hId : k ∈ tail.filterMap Prod.snd := List.mem_filterMap.mpr
          ⟨(s, some k), List.mem_of_getElem? hj', rfl⟩
        have hn : (k :: tail.filterMap Prod.snd).Nodup := by simpa using hUnique
        exact ((List.nodup_cons.mp hn).1 hId).elim
    | succ i =>
      have hi' : tail[i]? = some (r, some k) := by simpa using hi
      cases j with
      | zero =>
        have hHead : head = (s, some k) := by simpa using hj
        subst head
        have hId : k ∈ tail.filterMap Prod.snd := List.mem_filterMap.mpr
          ⟨(r, some k), List.mem_of_getElem? hi', rfl⟩
        have hn : (k :: tail.filterMap Prod.snd).Nodup := by simpa using hUnique
        exact ((List.nodup_cons.mp hn).1 hId).elim
      | succ j =>
        obtain ⟨he, hop⟩ := ih hTail hi' (by simpa using hj)
        exact ⟨congrArg Nat.succ he, hop⟩

private theorem query_record (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point)
    {r : Operation × Option Nat} {id lo hi : Nat} {q : Point}
    (h : recordEvent keys score left right r = .query id lo hi q) :
    ∃ y, r = (.query y lo hi, some id) ∧ q = right y := by
  rcases r with ⟨o, tag⟩
  cases o with
  | write t x first => by_cases hKey : x < keys <;> simp [recordEvent, hKey] at h
  | query y l r =>
    cases tag with
    | none => simp [recordEvent] at h
    | some m =>
      have he : (.query m l r (right y) : AreaEvent keys) = .query id lo hi q := h
      cases he
      exact ⟨y, rfl, rfl⟩

theorem replayEvents_unique (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point) (r : Runtime)
    (hIds : (r.records.filterMap Prod.snd).Nodup) (stop : Nat)
    (q v : TaggedQuery)
    (hq : q ∈ (compileLives stop 0 (replayEvents keys score left right r).out).out.queries)
    (hv : v ∈ (compileLives stop 0 (replayEvents keys score left right r).out).out.queries)
    (hId : q.id = v.id) : q = v := by
  obtain ⟨i, hTimeQ, hAtQ⟩ := compileLives_query_origin _ _ _ q hq
  obtain ⟨j, hTimeV, hAtV⟩ := compileLives_query_origin _ _ _ v hv
  simp only [replayEvents, List.getElem?_map, Option.map_eq_some_iff] at hAtQ hAtV
  obtain ⟨a, ha, hQ⟩ := hAtQ
  obtain ⟨b, hb, hV⟩ := hAtV
  obtain ⟨y, rfl, hp⟩ := query_record keys score left right hQ
  obtain ⟨z, rfl, hv⟩ := query_record keys score left right hV
  rw [← hId] at hb
  have hReverse : (r.records.reverse.filterMap Prod.snd).Nodup := by
    simpa only [List.filterMap_reverse, List.nodup_reverse] using hIds
  obtain ⟨hTime, hOp⟩ := recordIndex_unique hReverse ha hb
  obtain ⟨hy, hlo, hhi⟩ := Operation.query.inj hOp
  have ht : q.query.time = v.query.time := hTimeQ.trans ((congrArg (fun a => 0 + a) hTime).trans hTimeV.symm)
  have hpt : q.query.point = v.query.point := hp.trans ((congrArg right hy).trans hv.symm)
  cases q with
  | mk a q =>
    cases v with
    | mk b v =>
      cases q
      cases v
      exact TaggedQuery.mk.injEq .. |>.mpr ⟨hId, Query.mk.injEq .. |>.mpr ⟨ht, hlo, hhi, hpt⟩⟩

def replayAreaCut (B : SupportBatch) (H keys m : Nat) (score : Nat → Option ℝ) (left right : Nat → Point)
    (r : Runtime) : Counted (Vector (Option Write) m) :=
  let events := replayEvents keys score left right r
  let out := evaluateCut B H events.out m
  ⟨out.out, events.steps + out.steps + 8⟩

theorem replayAreaCut_correct (B : SupportBatch) (H keys m : Nat) (score : Nat → Option ℝ) (left right : Nat → Point)
    (r : Runtime) (hRecords : r.records.length ≤ 2 ^ H) (hKeys : keys ≤ 2 ^ H)
    (hIds : (r.records.filterMap Prod.snd).Nodup) :
    let es := (replayEvents keys score left right r).out
    let live := (compileLives es.length 0 es).out
    ∀ q ∈ live.queries, ∀ hId : q.id < m,
      Best q.query.point (fun w => w ∈ live.writes ∧ w.fits q.query) (replayAreaCut B H keys m score left right r).out[q.id] := by
  intro es live q hq hId
  exact evaluateCut_correct B H es m ((replayEvents_length _ _ _ _ _).trans_le hRecords) hKeys
    (fun q hq v hv he => replayEvents_unique keys score left right r hIds es.length q v hq hv he) q hq hId

private theorem recordOverhead (length W : Nat) (hLen : length ≤ W) (hW : 0 < W) :
    20 * length + 12 ≤ 100 * W := by omega

theorem replayAreaCut_steps (B : SupportBatch) (H keys m : Nat) (score : Nat → Option ℝ) (left right : Nat → Point)
    (r : Runtime) (hRecords : r.records.length ≤ 2 ^ H) (hKeys : keys ≤ 2 ^ H) :
    (replayAreaCut B H keys m score left right r).steps ≤
      (8 * B.factor + 2300) * ((2 ^ H + 1) * (H + 1) ^ 3) + 4 * m := by
  let events := replayEvents keys score left right r
  let W := (2 ^ H + 1) * (H + 1) ^ 3
  have h := evaluateCut_steps B H events.out m ((replayEvents_length _ _ _ _ _).trans_le hRecords) hKeys
  have hW : 2 ^ H + 1 ≤ W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  change (evaluateCut B H events.out m).steps ≤ (8 * B.factor + 2200) * W + 4 * m at h
  change 20 * r.records.length + 4 + (evaluateCut B H events.out m).steps + 8 ≤ (8 * B.factor + 2300) * W + 4 * m
  have hExtra := recordOverhead r.records.length W (hRecords.trans ((Nat.le_succ _).trans hW))
    ((Nat.succ_pos _).trans_le hW)
  calc
    _ = (20 * r.records.length + 12) + (evaluateCut B H events.out m).steps := by ring
    _ ≤ 100 * W + ((8 * B.factor + 2200) * W + 4 * m) := Nat.add_le_add hExtra h
    _ = _ := by ring

end ConvexLean.AreaBuckets
