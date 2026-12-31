import ConvexLean.AreaRunCut
import ConvexLean.OfflineLatest

/-! An eligible area write is the latest original write at the query's
key. The comparison uses record ranks, including discarded records. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open CutSchedule (Operation)
open CutSchedule.OfflineTimeTree (Runtime latest written)

private theorem latest_none_of_get (x : Nat) (rs : List (Operation × Option Nat))
    (h : ∀ (j : Nat) r, rs[j]? = some r → written x r = none) : latest x rs = none := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hHead := h 0 r rfl
    have hTail := ih (fun j o ho => h (j + 1) o (by simpa using ho))
    simp [latest, hHead, hTail]

private theorem latest_take_at (x : Nat) (rs : List (Operation × Option Nat)) {i j : Nat}
    {r : Operation × Option Nat} {p : Nat × Nat} (hi : rs[i]? = some r) (hI : i < j)
    (hWrite : written x r = some p)
    (hLater : ∀ k other, i < k → k < j → rs[k]? = some other → written x other = none) :
    latest x (rs.take j) = some p := by
  induction rs generalizing i j with
  | nil => simp at hi
  | cons head tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have he : head = r := by simpa using hi
        subst head
        have hNone : latest x (tail.take j) = none := by
          apply latest_none_of_get
          intro k other h
          obtain ⟨hSize, _⟩ := List.getElem?_eq_some_iff.mp h
          have hk : k < j := hSize.trans_le (List.length_take_le _ _)
          have hRaw : tail[k]? = some other := by simpa only [List.getElem?_take, if_pos hk] using h
          exact hLater (k + 1) other (Nat.succ_pos _) (Nat.succ_lt_succ hk) (by simpa using hRaw)
        simp [List.take_succ_cons, latest, hNone, hWrite]
      | succ i =>
        have hTail := ih (i := i) (j := j) (by simpa using hi) (Nat.lt_of_succ_lt_succ hI)
          (fun k s hk hj ho => hLater (k + 1) s (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hj) (by simpa using ho))
        simp [List.take_succ_cons, latest, hTail]

private theorem recordEvent_write {keys : Nat} {score : Nat → Option ℝ} {left right : Nat → Point}
    {r : Operation × Option Nat} {x : Fin keys} {id : Nat} {z : AreaEnvelope.Lift}
    (h : recordEvent keys score left right r = .write x (some (id, z))) :
    ∃ t flag d, r = (.write t x.val flag, some id) ∧ score id = some d ∧ z = AreaEnvelope.write (left x) d := by
  rcases r with ⟨o, a⟩
  cases o with
  | query y lo hi => cases a <;> simp [recordEvent] at h
  | write t y flag =>
    by_cases hy : y < keys
    · have he : (.write (⟨y, hy⟩ : Fin keys) (a.bind fun id => (score id).map fun d =>
          (id, AreaEnvelope.write (left y) d)) : AreaEvent keys) = .write x (some (id, z)) := by
          simpa only [recordEvent, dite_eq_left hy] using h
      obtain ⟨hKey, hp⟩ := AreaEvent.write.inj he
      have hVal : y = x.val := congrArg Fin.val hKey
      cases a with
      | none => simp at hp
      | some a =>
        cases hs : score a with
        | none => simp [hs] at hp
        | some d =>
          have ⟨ha, hz⟩ : a = id ∧ AreaEnvelope.write (left y) d = z := by simpa [hs] using hp
          subst a
          refine ⟨t, flag, d, ?_, hs, ?_⟩
          · rw [hVal]
          · rw [← hVal]; exact hz.symm
    · simp [recordEvent, hy] at h

theorem replayWrite_record (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point) (r : Runtime)
    {w : Write} (hw : w ∈ (compileLives r.records.length 0 (replayEvents keys score left right r).out).out.writes) :
    ∃ t flag d, (.write t w.key flag, some w.id) ∈ r.records ∧
      score w.id = some d ∧ w.lift = AreaEnvelope.write (left w.key) d := by
  obtain ⟨pre, tail, x, id, lift, hEvents, rfl⟩ := (compileLives_write_origin _ _ _ _).mp hw
  have hAt : (replayEvents keys score left right r).out[pre.length]? = some (.write x (some (id, lift))) := by
    rw [hEvents]
    simp
  change (r.records.reverse.map (recordEvent keys score left right))[pre.length]? = some _ at hAt
  rw [List.getElem?_map, Option.map_eq_some_iff] at hAt
  obtain ⟨op, hOp, hEncoded⟩ := hAt
  obtain ⟨t, flag, d, rfl, hScore, hLift⟩ := recordEvent_write hEncoded
  exact ⟨t, flag, d, List.mem_reverse.mp (List.mem_of_getElem? hOp), hScore, hLift⟩

theorem replayWrite_lift (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point) (r : Runtime)
    {w : Write} (hw : w ∈ (compileLives r.records.length 0 (replayEvents keys score left right r).out).out.writes) :
    ∃ d, score w.id = some d ∧ w.lift = AreaEnvelope.write (left w.key) d := by
  obtain ⟨_, _, d, _, hScore, hLift⟩ := replayWrite_record keys score left right r hw
  exact ⟨d, hScore, hLift⟩

private theorem recorded_key_hits {keys : Nat} {score : Nat → Option ℝ} {left right : Nat → Point}
    {r : Operation × Option Nat} (x : Fin keys) (h : written x.val r ≠ none) :
    ∃ payload, writeInfo (recordEvent keys score left right r) = some (x, payload) := by
  rcases r with ⟨o, a⟩
  cases o with
  | query y lo hi => simp [written] at h
  | write t y flag =>
    cases a with
    | none => simp [written] at h
    | some id =>
      have hY : y = x.val := by simpa [written] using h
      subst y
      simp [recordEvent, x.isLt, writeInfo]

theorem replay_current_latest (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point) (r : Runtime)
    {w : Write} {time qid lo hi : Nat} {q : Point}
    (hTime : time < r.records.length)
    (hQuery : (replayEvents keys score left right r).out[time]? = some (.query qid lo hi q))
    (hWrite : w ∈ (compileLives r.records.length 0 (replayEvents keys score left right r).out).out.writes)
    (hStart : w.start ≤ time) (hStop : time < w.stop) :
    ∃ t d, latest w.key (r.records.reverse.take time) = some (t, w.id) ∧ score w.id = some d ∧
      w.lift = AreaEnvelope.write (left w.key) d := by
  let records := r.records.reverse
  let events := (replayEvents keys score left right r).out
  change events[time]? = some (.query qid lo hi q) at hQuery
  obtain ⟨pre, tail, x, id, lift, hEvents, rfl⟩ := (compileLives_write_origin _ _ _ _).mp hWrite
  change events = pre ++ .write x (some (id, lift)) :: tail at hEvents
  simp only [Nat.zero_add] at hStart hStop ⊢
  have hAt : events[pre.length]? = some (.write x (some (id, lift))) := by rw [hEvents]; simp
  have hLt : pre.length < time := by
    by_contra! h
    have he : pre.length = time := le_antisymm hStart h
    rw [he, hQuery] at hAt
    cases Option.some.inj hAt
  change (records.map (recordEvent keys score left right))[pre.length]? = some _ at hAt
  rw [List.getElem?_map, Option.map_eq_some_iff] at hAt
  obtain ⟨op, hRecord, hW⟩ := hAt
  obtain ⟨t, flag, d, rfl, hScore, hLift⟩ := recordEvent_write hW
  have hLatest : latest x.val (records.take time) = some (t, id) := by
    apply latest_take_at x.val records hRecord hLt (by simp [written])
    intro k other hk hK hOther
    by_contra hn
    obtain ⟨payload, hName⟩ := recorded_key_hits x hn
    have hEncoded : events[k]? = some (recordEvent keys score left right other) := by
      change (records.map (recordEvent keys score left right))[k]? = _
      rw [List.getElem?_map, hOther]
      rfl
    have hTail : events.drop (pre.length + 1) = tail := by simp [hEvents, List.drop_append]
    have hInTail : tail[k - (pre.length + 1)]? = some (recordEvent keys score left right other) := by
      rw [← hTail, List.getElem?_drop, Nat.add_sub_of_le (Nat.succ_le_of_lt hk)]
      exact hEncoded
    have hNo := (nextTime_gt r.records.length (pre.length + 1) time x tail hTime).mp hStop
    have hBad := hNo _ _ _ hInTail hName
    omega
  exact ⟨t, d, hLatest, hScore, hLift⟩

private theorem latest_none_get (x : Nat) (rs : List (Operation × Option Nat)) (h : latest x rs = none) :
    ∀ (i : Nat) r, rs[i]? = some r → written x r = none := by
  induction rs with
  | nil => simp
  | cons a as ih =>
    have hTail : latest x as = none := by cases ho : latest x as <;> simp_all [latest]
    have hHead : written x a = none := by simpa [latest, hTail] using h
    intro i r hi
    cases i with
    | zero =>
      have he : a = r := by simpa using hi
      exact he ▸ hHead
    | succ i => exact ih hTail i r (by simpa using hi)

private theorem latest_last_index (x : Nat) (rs : List (Operation × Option Nat)) (p : Nat × Nat)
    (h : latest x rs = some p) :
    ∃ (i : Nat) (r : Operation × Option Nat), rs[i]? = some r ∧ written x r = some p ∧
      ∀ (j : Nat) other, i < j → rs[j]? = some other → written x other = none := by
  induction rs with
  | nil => simp [latest] at h
  | cons r rs ih =>
    cases ho : latest x rs with
    | none =>
      have hHead : written x r = some p := by simpa [latest, ho] using h
      refine ⟨0, r, rfl, hHead, ?_⟩
      intro j other hj hOther
      cases j with
      | zero => omega
      | succ j => exact latest_none_get x rs ho j other (by simpa using hOther)
    | some z =>
      have he : latest x rs = some p := by simpa [latest, ho] using h
      obtain ⟨i, a, hi, hWrite, hTail⟩ := ih he
      refine ⟨i + 1, a, by simpa using hi, hWrite, ?_⟩
      intro j other hj hOther
      cases j with
      | zero => omega
      | succ j => exact hTail j other (Nat.lt_of_succ_lt_succ hj) (by simpa using hOther)

private theorem written_some_form (x : Nat) (r : Operation × Option Nat) (t id : Nat)
    (h : written x r = some (t, id)) : ∃ first, r = (.write t x first, some id) := by
  rcases r with ⟨o, a⟩
  cases o with
  | query => simp [written] at h
  | write u y first =>
    cases a with
    | none => simp [written] at h
    | some z =>
      by_cases hy : y = x
      · subst y
        obtain ⟨rfl, rfl⟩ : u = t ∧ z = id := by simpa [written] using h
        exact ⟨first, rfl⟩
      · simp [written, hy] at h

private theorem event_key_form {keys : Nat} (score : Nat → Option ℝ) (left right : Nat → Point)
    (x : Fin keys) (r : Operation × Option Nat) (payload : Option (Nat × AreaEnvelope.Lift))
    (h : writeInfo (recordEvent keys score left right r) = some (x, payload)) :
    ∃ t first marker, r = (.write t x.val first, marker) := by
  rcases r with ⟨o, a⟩
  cases o with
  | query => cases a <;> simp [recordEvent, writeInfo] at h
  | write t y first =>
    by_cases hy : y < keys
    · have hKey : (⟨y, hy⟩ : Fin keys) = x := by
        simp only [recordEvent, dite_eq_left hy, writeInfo, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1
      exact ⟨t, first, a, by rw [← congrArg Fin.val hKey]⟩
    · simp [recordEvent, hy, writeInfo] at h

theorem replay_latest_current (keys : Nat) (score : Nat → Option ℝ) (left right : Nat → Point) (r : Runtime)
    (hMarker : ∀ t x flag, (Operation.write t x flag, none) ∉ r.records)
    {time qid lo hi : Nat} {q : Point} (hTime : time < r.records.length)
    (hQuery : (replayEvents keys score left right r).out[time]? = some (.query qid lo hi q))
    (x : Fin keys) (t id : Nat) (d : ℝ)
    (hLatest : latest x.val (r.records.reverse.take time) = some (t, id)) (hScore : score id = some d)
    (hLo : lo ≤ x.val) (hHi : x.val < hi) :
    ∃ w ∈ (compileLives r.records.length 0 (replayEvents keys score left right r).out).out.writes,
      w.fits ⟨time, lo, hi, q⟩ ∧ w.id = id ∧ w.key = x.val ∧ w.lift = AreaEnvelope.write (left x) d := by
  let records := r.records.reverse
  let events := (replayEvents keys score left right r).out
  change events[time]? = some (.query qid lo hi q) at hQuery
  obtain ⟨i, record, hTake, hNamed, hLater⟩ := latest_last_index x.val (records.take time) (t, id) hLatest
  obtain ⟨first, rfl⟩ := written_some_form x.val record t id hNamed
  have hI : i < time := by
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hTake
    exact hi.trans_le (List.length_take_le _ _)
  have hRecord : records[i]? = some (.write t x.val first, some id) := by
    simpa only [List.getElem?_take, ite_eq_left hI] using hTake
  let lift := AreaEnvelope.write (left x) d
  have hEvent : events[i]? = some (.write x (some (id, lift))) := by
    change (records.map (recordEvent keys score left right))[i]? = _
    rw [List.getElem?_map, hRecord]
    simp [recordEvent, hScore, x.isLt, lift]
  let tail := events.drop (i + 1)
  let w : Write := ⟨id, i, nextTime r.records.length x (i + 1) tail, x.val, lift⟩
  obtain ⟨hBound, hAt⟩ := List.getElem?_eq_some_iff.mp hEvent
  have hPre : (events.take i).length = i := by simp [List.length_take, Nat.min_eq_left hBound.le]
  have hEs : events = events.take i ++ .write x (some (id, lift)) :: tail := by
    have hSplit := (List.take_append_drop (i + 1) events).symm
    rwa [List.take_succ_eq_append_getElem hBound, hAt, List.append_assoc, List.singleton_append] at hSplit
  have hW : w ∈ (compileLives r.records.length 0 events).out.writes :=
    (compileLives_write_origin _ _ _ _).mpr ⟨events.take i, tail, x, id, lift, hEs, by simp [w, hPre]⟩
  have hStop : time < w.stop := by
    apply (nextTime_gt r.records.length (i + 1) time x tail hTime).mpr
    intro j e payload he hInfo
    have hAfter : events[i + 1 + j]? = some e := by
      simpa only [tail, List.getElem?_drop] using he
    by_contra! hWhen
    have hNe : i + 1 + j ≠ time := by
      intro ht
      rw [ht, hQuery] at hAfter
      obtain rfl := Option.some.inj hAfter
      simp [writeInfo] at hInfo
    have hBefore : i + 1 + j < time := lt_of_le_of_ne hWhen hNe
    change (records.map (recordEvent keys score left right))[i + 1 + j]? = _ at hAfter
    rw [List.getElem?_map, Option.map_eq_some_iff] at hAfter
    obtain ⟨other, hOther, rfl⟩ := hAfter
    obtain ⟨pos, flag, marker, rfl⟩ := event_key_form score left right x other payload hInfo
    have hTaken : (records.take time)[i + 1 + j]? = some (.write pos x.val flag, marker) := by
      simpa only [List.getElem?_take, ite_eq_left hBefore] using hOther
    cases marker with
    | none => exact hMarker pos x.val flag (List.mem_reverse.mp (List.mem_of_getElem? hOther))
    | some tag =>
      have hWrong := hLater (i + 1 + j) _ (by omega) hTaken
      simp [written] at hWrong
  exact ⟨w, hW, ⟨⟨hI.le, hStop⟩, hLo, hHi⟩, rfl, rfl, rfl⟩

end ConvexLean.AreaBuckets
