import ConvexLean.AreaPreparedLeaf
import ConvexLean.AreaRunCut
import ConvexLean.AreaPortState

/-! A prepared terrain cut reads scored output ports, runs the measured
area buckets, then stores the selected prefixes at the actual input ports. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open CutSchedule (Arrays Operation)
open CutSchedule.OfflineTimeTree (runCut runCut_record_ids)
open CutSchedule.SparseCutRuns (Port Result)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (base side)
open AreaBuckets (SupportBatch Write TaggedQuery replayAreaCut replayEvents compileLives)

variable {n H : Nat}

abbrev RankMap (n : Nat) := Nat → Option (Fin n)

def rankVector (vertex : RankMap n) (vectors : Fin n → Point) (rank : Nat) : Point :=
  ((vertex rank).map vectors).getD (0, 0)

def cutRead (backend : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (scores : Scores n) : Counted (Vector (Option Write) r.runtime.store.size) :=
  let score := fun id => (getPort prep scores ⟨r.cut, id⟩).map Prefix.score
  let left := fun x => rankVector vertex vectors (base r.cut + x)
  let right := fun y => rankVector vertex vectors (base r.cut + side r.cut + y)
  replayAreaCut backend (r.cut.1.val + 3) (side r.cut) r.runtime.store.size score left right r.runtime

theorem cutRead_correct (backend : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (scores : Scores n) (A : Arrays) (hRuntime : r.runtime = (runCut A).out)
    (hLen : r.runtime.records.length ≤ 6 * side r.cut) :
    let score := fun id => (getPort prep scores ⟨r.cut, id⟩).map Prefix.score
    let left := fun x => rankVector vertex vectors (base r.cut + x)
    let right := fun y => rankVector vertex vectors (base r.cut + side r.cut + y)
    let events := (replayEvents (side r.cut) score left right r.runtime).out
    let live := (compileLives events.length 0 events).out
    ∀ q ∈ live.queries, ∀ hId : q.id < r.runtime.store.size,
      AreaBuckets.Best q.query.point (fun w => w ∈ live.writes ∧ w.fits q.query)
        (cutRead backend prep r vertex vectors scores).out[q.id] := by
  intro score left right events live q hq hId
  have hSpan : 6 * side r.cut ≤ 2 ^ (r.cut.1.val + 3) := by
    rw [side, pow_add]
    simpa only [Nat.mul_comm (2 ^ r.cut.1.val) (2 ^ 3)] using
      Nat.mul_le_mul_right (2 ^ r.cut.1.val) (by decide : 6 ≤ 2 ^ 3)
  have hKey : side r.cut ≤ 2 ^ (r.cut.1.val + 3) :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < (6 : Nat))).trans hSpan
  have hIds : (r.runtime.records.filterMap Prod.snd).Nodup := by rw [hRuntime]; exact runCut_record_ids A
  exact AreaBuckets.replayAreaCut_correct backend _ _ _ score left right r.runtime
    (hLen.trans hSpan) hKey hIds q hq hId

def cutUpdate (prep : Prepared H) (r : Result H) (vertex : RankMap n) (vectors : Fin n → Point)
    (scores : Scores n) (best : Vector (Option Write) r.runtime.store.size) :
    Operation × Option Nat → Option (Port H × Option (Prefix (Fin n)))
  | (.query y _ _, some input) =>
    let next := do
      let v ← vertex (base r.cut + side r.cut + y)
      let w ← best.toArray.getD input none
      let parent ← getPort prep scores ⟨r.cut, w.id⟩
      pure (parent.extend vectors v).out
    some (⟨r.cut, input⟩, next)
  | _ => none

private def writeUpdates (prep : Prepared H) : List (Port H × Option (Prefix (Fin n))) →
    Scores n → Counted (Scores n)
  | [], s => ⟨s, 4⟩
  | row :: rows, s =>
    let tail := writeUpdates prep rows (setPort prep s row.1 row.2)
    ⟨tail.out, tail.steps + 20⟩

private theorem writeUpdates_steps (prep : Prepared H) (rows : List (Port H × Option (Prefix (Fin n))))
    (s : Scores n) : (writeUpdates prep rows s).steps = 20 * rows.length + 4 := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [writeUpdates, ih, List.length_cons, Nat.mul_succ]

private theorem writeUpdates_out (prep : Prepared H) (rows : List (Port H × Option (Prefix (Fin n))))
    (s : Scores n) : (writeUpdates prep rows s).out = rows.foldl (fun t row => setPort prep t row.1 row.2) s := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [writeUpdates, List.foldl_cons, ih]

def commitCut (prep : Prepared H) (r : Result H) (vertex : RankMap n) (vectors : Fin n → Point)
    (read write : Scores n) (chosen : Counted (Vector (Option Write) r.runtime.store.size)) : Counted (Scores n) :=
  let updates := r.runtime.records.filterMap (cutUpdate prep r vertex vectors read chosen.out)
  let written := writeUpdates prep updates write
  ⟨written.out, chosen.steps + 60 * r.runtime.records.length + written.steps + 8⟩

def applyCut (backend : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n) : Counted (Scores n) :=
  commitCut prep r vertex vectors read write (cutRead backend prep r vertex vectors read)

private theorem writeUpdates_size (prep : Prepared H) (updates : List (Port H × Option (Prefix (Fin n))))
    (write : Scores n) : (writeUpdates prep updates write).out.size = write.size := by
  induction updates generalizing write with
  | nil => rfl
  | cons u us ih => simp only [writeUpdates, ih, setPort_size]

theorem commitCut_size (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n) (chosen : Counted (Vector (Option Write) r.runtime.store.size)) :
    (commitCut prep r vertex vectors read write chosen).out.size = write.size := writeUpdates_size prep _ write

theorem applyCut_size (backend : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n) :
    (applyCut backend prep r vertex vectors read write).out.size = write.size := commitCut_size prep r vertex vectors read write _

theorem applyCut_get (backend : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n) (p : Port H)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    {a : Nat} (hp : address prep.offsets p = some a) (hSize : a < write.size) :
    let chosen := cutRead backend prep r vertex vectors read
    let updates := r.runtime.records.filterMap (cutUpdate prep r vertex vectors read chosen.out)
    getPort prep (applyCut backend prep r vertex vectors read write).out p =
      (lastPortUpdate p updates).getD (getPort prep write p) := by
  intro chosen updates
  change getPort prep (writeUpdates prep updates write).out p = _
  rw [writeUpdates_out]
  exact foldPortUpdates_get prep p write updates hAddress hp hSize

private theorem cutUpdate_query (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read : Scores n) (best : Vector (Option Write) r.runtime.store.size)
    (record : Operation × Option Nat) (p : Port H) (score : Option (Prefix (Fin n)))
    (h : cutUpdate prep r vertex vectors read best record = some (p, score)) :
    p.cut = r.cut ∧ ∃ y lo hi, record = (.query y lo hi, some p.id) := by
  rcases record with ⟨op, id⟩
  cases op with
  | write => simp [cutUpdate] at h
  | query y lo hi =>
    cases id with
    | none => simp [cutUpdate] at h
    | some id =>
      have hp : (⟨r.cut, id⟩ : Port H) = p := congrArg Prod.fst (Option.some.inj h)
      subst p
      exact ⟨rfl, y, lo, hi, rfl⟩

private theorem cutUpdate_marker (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read : Scores n) (best : Vector (Option Write) r.runtime.store.size)
    (record : Operation × Option Nat) (p : Port H) (score : Option (Prefix (Fin n)))
    (h : cutUpdate prep r vertex vectors read best record = some (p, score)) :
    record.2 = some p.id := by
  obtain ⟨_, y, lo, hi, he⟩ := cutUpdate_query prep r vertex vectors read best record p score h
  exact congrArg Prod.snd he

private theorem cutUpdates_absent (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read : Scores n) (best : Vector (Option Write) r.runtime.store.size)
    (records : List (Operation × Option Nat)) (p : Port H) (h : p.id ∉ records.filterMap Prod.snd) :
    lastPortUpdate p (records.filterMap (cutUpdate prep r vertex vectors read best)) = none := by
  apply lastPortUpdate_none
  intro row hRow hPort
  obtain ⟨record, hRecord, hUpdate⟩ := List.mem_filterMap.mp hRow
  have he := cutUpdate_marker prep r vertex vectors read best record row.1 row.2 hUpdate
  rw [hPort] at he
  exact h (List.mem_filterMap.mpr ⟨record, hRecord, he⟩)

private theorem cutUpdates_hit (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read : Scores n) (best : Vector (Option Write) r.runtime.store.size)
    (records : List (Operation × Option Nat)) (p : Port H)
    (hNodup : (records.filterMap Prod.snd).Nodup) (record : Operation × Option Nat)
    (hRecord : record ∈ records) (score : Option (Prefix (Fin n)))
    (hUpdate : cutUpdate prep r vertex vectors read best record = some (p, score)) :
    lastPortUpdate p (records.filterMap (cutUpdate prep r vertex vectors read best)) = some score := by
  induction records with
  | nil => simp at hRecord
  | cons a as ih =>
    have hTail : (as.filterMap Prod.snd).Nodup := by
      cases ha : a.2 with
      | none => simpa [ha] using hNodup
      | some id => exact (show (id :: as.filterMap Prod.snd).Nodup by simpa [ha] using hNodup).of_cons
    rcases List.mem_cons.mp hRecord with rfl | ha
    · have he := cutUpdate_marker prep r vertex vectors read best _ p score hUpdate
      have hn := (show (p.id :: as.filterMap Prod.snd).Nodup by simpa only [List.filterMap_cons, he] using hNodup)
      have hAbsent := cutUpdates_absent prep r vertex vectors read best as p (List.nodup_cons.mp hn).1
      simp [hUpdate, lastPortUpdate, hAbsent]
    · have hHit := ih hTail ha
      cases hHead : cutUpdate prep r vertex vectors read best a with
      | none => simpa only [List.filterMap_cons, hHead] using hHit
      | some row => simp [hHead, lastPortUpdate, hHit]

theorem commitCut_get_query (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n) (chosen : Counted (Vector (Option Write) r.runtime.store.size))
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hNodup : (r.runtime.records.filterMap Prod.snd).Nodup) {y lo hi input a : Nat}
    (hQuery : (.query y lo hi, some input) ∈ r.runtime.records)
    (hp : address prep.offsets ⟨r.cut, input⟩ = some a) (hSize : a < write.size) :
    getPort prep (commitCut prep r vertex vectors read write chosen).out ⟨r.cut, input⟩ = (do
      let v ← vertex (base r.cut + side r.cut + y)
      let w ← chosen.out.toArray.getD input none
      let parent ← getPort prep read ⟨r.cut, w.id⟩
      pure (parent.extend vectors v).out) := by
  change getPort prep (writeUpdates prep (r.runtime.records.filterMap (cutUpdate prep r vertex vectors read chosen.out)) write).out _ = _
  rw [writeUpdates_out, foldPortUpdates_get prep _ write _ hAddress hp hSize]
  let result := do
    let v ← vertex (base r.cut + side r.cut + y)
    let w ← chosen.out.toArray.getD input none
    let parent ← getPort prep read ⟨r.cut, w.id⟩
    pure (parent.extend vectors v).out
  have hUpdate : cutUpdate prep r vertex vectors read chosen.out (.query y lo hi, some input) =
      some (⟨r.cut, input⟩, result) := rfl
  change (lastPortUpdate ⟨r.cut, input⟩ (r.runtime.records.filterMap (cutUpdate prep r vertex vectors read chosen.out))).getD _ = result
  simp only [cutUpdates_hit prep r vertex vectors read chosen.out _ _ hNodup _ hQuery _ hUpdate, Option.getD_some]

theorem applyCut_get_query (backend : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    (hNodup : (r.runtime.records.filterMap Prod.snd).Nodup) {y lo hi input a : Nat}
    (hQuery : (.query y lo hi, some input) ∈ r.runtime.records)
    (hp : address prep.offsets ⟨r.cut, input⟩ = some a) (hSize : a < write.size) :
    let chosen := cutRead backend prep r vertex vectors read
    getPort prep (applyCut backend prep r vertex vectors read write).out ⟨r.cut, input⟩ = (do
      let v ← vertex (base r.cut + side r.cut + y)
      let w ← chosen.out.toArray.getD input none
      let parent ← getPort prep read ⟨r.cut, w.id⟩
      pure (parent.extend vectors v).out) :=
  commitCut_get_query prep r vertex vectors read write (cutRead backend prep r vertex vectors read)
    hAddress hNodup hQuery hp hSize

theorem commitCut_steps (prep : Prepared H) (r : Result H) (vertex : RankMap n) (vectors : Fin n → Point)
    (read write : Scores n) (chosen : Counted (Vector (Option Write) r.runtime.store.size)) :
    (commitCut prep r vertex vectors read write chosen).steps ≤ chosen.steps + 80 * r.runtime.records.length + 12 := by
  let updates := r.runtime.records.filterMap (cutUpdate prep r vertex vectors read chosen.out)
  have hLen : updates.length ≤ r.runtime.records.length := List.length_filterMap_le _ _
  change chosen.steps + 60 * r.runtime.records.length + (writeUpdates prep updates write).steps + 8 ≤ _
  rw [writeUpdates_steps]
  omega

theorem commitCut_get_unchanged (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n) (chosen : Counted (Vector (Option Write) r.runtime.store.size)) (p : Port H)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    {a : Nat} (hp : address prep.offsets p = some a) (hSize : a < write.size)
    (hOther : p.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.id) ∉ r.runtime.records) :
    getPort prep (commitCut prep r vertex vectors read write chosen).out p = getPort prep write p := by
  change getPort prep (writeUpdates prep (r.runtime.records.filterMap (cutUpdate prep r vertex vectors read chosen.out)) write).out p = _
  rw [writeUpdates_out, foldPortUpdates_get prep p write _ hAddress hp hSize]
  suffices he : lastPortUpdate p (r.runtime.records.filterMap
      (cutUpdate prep r vertex vectors read chosen.out)) = none by
    simp only [he, Option.getD_none]
  apply lastPortUpdate_none
  intro row hRow hPort
  obtain ⟨record, hRecord, hUpdate⟩ := List.mem_filterMap.mp hRow
  obtain ⟨hCut, y, lo, hi, hQuery⟩ := cutUpdate_query prep r vertex vectors read _ record row.1 row.2 hUpdate
  rw [hPort] at hCut hQuery
  exact (hOther.resolve_left (not_not.mpr hCut)) y lo hi (hQuery ▸ hRecord)

theorem applyCut_get_unchanged (backend : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n) (p : Port H)
    (hAddress : ∀ (p q : Port H) a, address prep.offsets p = some a → address prep.offsets q = some a → p = q)
    {a : Nat} (hp : address prep.offsets p = some a) (hSize : a < write.size)
    (hOther : p.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.id) ∉ r.runtime.records) :
    getPort prep (applyCut backend prep r vertex vectors read write).out p = getPort prep write p :=
  commitCut_get_unchanged prep r vertex vectors read write (cutRead backend prep r vertex vectors read) p hAddress hp hSize hOther

private theorem side_le_area_time (r : Result H) : 6 * side r.cut ≤ 2 ^ (r.cut.1.val + 3) := by
  rw [side, pow_add]
  simpa only [Nat.mul_comm (2 ^ r.cut.1.val) (2 ^ 3)] using
    Nat.mul_le_mul_right (2 ^ r.cut.1.val) (by decide : 6 ≤ 2 ^ 3)

theorem applyCut_steps (backend : SupportBatch) (prep : Prepared H) (r : Result H) (vertex : RankMap n)
    (vectors : Fin n → Point) (read write : Scores n) (hLen : r.runtime.records.length ≤ 6 * side r.cut) :
    (applyCut backend prep r vertex vectors read write).steps ≤
      (8 * backend.factor + 2400) * ((2 ^ (r.cut.1.val + 3) + 1) * (r.cut.1.val + 4) ^ 3) +
      4 * r.runtime.store.size := by
  let chosen := cutRead backend prep r vertex vectors read
  let t := r.cut.1.val + 3
  let R := r.runtime.records.length
  let W := (2 ^ t + 1) * (t + 1) ^ 3
  let updates := r.runtime.records.filterMap (cutUpdate prep r vertex vectors read chosen.out)
  have hSpan := hLen.trans (side_le_area_time r)
  have hKey : side r.cut ≤ 2 ^ t := (Nat.le_mul_of_pos_left _ (by decide : 0 < (6 : Nat))).trans (side_le_area_time r)
  have hRead : chosen.steps ≤ (8 * backend.factor + 2300) * W + 4 * r.runtime.store.size :=
    AreaBuckets.replayAreaCut_steps _ _ _ _ _ _ _ _ hSpan hKey
  have hLenUpdates : updates.length ≤ R := List.length_filterMap_le _ _
  have hW : 2 ^ t + 1 ≤ W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hRW : R ≤ W := hSpan.trans ((Nat.le_succ _).trans hW)
  have hPositive : 0 < W := (Nat.succ_pos _).trans_le hW
  have hWrite : 60 * R + 20 * updates.length + 12 ≤ 100 * W := by omega
  change chosen.steps + 60 * R + (writeUpdates prep updates write).steps + 8 ≤
    (8 * backend.factor + 2400) * W + 4 * r.runtime.store.size
  rw [writeUpdates_steps]
  calc
    _ = chosen.steps + (60 * R + 20 * updates.length + 12) := by ring
    _ ≤ ((8 * backend.factor + 2300) * W + 4 * r.runtime.store.size) + 100 * W := Nat.add_le_add hRead hWrite
    _ = _ := by ring

end ConvexLean.AreaRecurrence
