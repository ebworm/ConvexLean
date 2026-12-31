import ConvexLean.OfflineReplay

/-! The most recent recorded write explains each individual array entry. -/
namespace ConvexLean.CutSchedule.OfflineTimeTree

open QueryAggregates
open QueryAggregates.SegmentQueries (present slice)

def written (key : ℕ) : Operation × Option ℕ → Option (ℕ × ℕ)
  | (.write y x _, some a) => if x = key then some (y,a) else none
  | _ => none

def latest (key : ℕ) : List (Operation × Option ℕ) → Option (ℕ × ℕ)
  | [] => none
  | record :: records => (latest key records).or (written key record)

theorem Replay.key_value {g : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) {key : ℕ} (hKey : key < xs.length) :
    ys[key]? = some (((latest key ops).map Prod.snd).or xs[key]) := by
  induction h with
  | nil => exact List.getElem?_eq_getElem hKey
  | @write xs ys rest y x first a ho hRest ih =>
    have hK : key < (xs.set x (some a)).length := by simpa using hKey
    rw [ih hK]
    cases hTail : latest key rest with
    | some last => simp only [latest, hTail, Option.some_or, Option.map_some]
    | none =>
      have he := List.getElem?_eq_getElem hK
      by_cases hx : x = key
      · subst x
        rw [List.getElem?_set_self hKey] at he
        simp [latest, written, hTail, ← Option.some.inj he]
      · rw [List.getElem?_set_ne hx, List.getElem?_eq_getElem hKey] at he
        simp [latest, written, hTail, hx, ← Option.some.inj he]
  | query ho hRest ih => simpa [latest, written] using ih hKey

theorem Replay.latest_origin {g : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) {key t a : ℕ} (hLast : latest key ops = some (t,a)) :
    ∃ flag, (Operation.write t key flag,some a) ∈ ops := by
  induction h with
  | nil => simp [latest] at hLast
  | @write xs ys rest y x first out ho hRest ih =>
    cases hTail : latest key rest with
    | none =>
      by_cases he : x = key
      · subst x
        simp [latest,hTail,written] at hLast
        obtain ⟨rfl,rfl⟩ := hLast
        exact ⟨first,by simp⟩
      · simp [latest,written,hTail,he] at hLast
    | some last =>
      obtain ⟨flag,hW⟩ := ih (by simpa [latest,hTail] using hLast)
      exact ⟨flag,List.mem_cons_of_mem _ hW⟩
  | query ho hRest ih =>
    obtain ⟨flag,hW⟩ := ih (by simpa [latest,written] using hLast)
    exact ⟨flag,List.mem_cons_of_mem _ hW⟩

theorem Replay.latest_none {g : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) {key : ℕ} (hLast : latest key ops = none) :
    ∀ t first, Operation.write t key first ∉ ops.map Prod.fst := by
  induction h with
  | nil => simp
  | @write xs ys rest y x first a ho hRest ih =>
    cases he : latest key rest with
    | some last => simp [latest,he] at hLast
    | none =>
      have hNe : x ≠ key := by
        intro hx
        simp [latest,he,written,hx] at hLast
      intro t flag hm
      rcases List.mem_cons.mp hm with e | hm
      · exact hNe (Operation.write.inj e).2.1.symm
      · exact ih he t flag hm
  | query ho hRest ih =>
    intro t flag hm
    rcases List.mem_cons.mp hm with e | hm
    · contradiction
    · exact ih (by simpa [latest,written] using hLast) t flag hm

theorem Replay.latest_upper {g : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) (hSorted : (ops.map Prod.fst).Pairwise (fun q r => q.position ≤ r.position))
    {key t a : ℕ} (hLast : latest key ops = some (t,a)) :
    ∀ pos flag, Operation.write pos key flag ∈ ops.map Prod.fst → pos ≤ t := by
  induction h with
  | nil => simp [latest] at hLast
  | @write xs ys rest y x first out ho hRest ih =>
    intro pos flag hm
    cases hTail : latest key rest with
    | none =>
      have hPos : pos = y := by
        rcases List.mem_cons.mp hm with e | hm
        · exact (Operation.write.inj e).1
        · exact (hRest.latest_none hTail pos flag hm).elim
      have hTime : y = t := by
        by_cases he : x = key
        · simpa [latest,hTail,written,he] using (congrArg (Option.map Prod.fst) hLast)
        · simp [latest,hTail,written,he] at hLast
      omega
    | some last =>
      have hEnd : latest key rest = some (t,a) := by simpa [latest,hTail] using hLast
      rcases List.mem_cons.mp hm with e | hm
      · obtain ⟨f,hW⟩ := hRest.latest_origin hEnd
        have hLe := (List.pairwise_cons.mp hSorted).1 _ (List.mem_map_of_mem (f := Prod.fst) hW)
        rw [(Operation.write.inj e).1]
        exact hLe
      · exact ih hSorted.of_cons hEnd pos flag hm
  | query ho hRest ih =>
    intro pos flag hm
    rcases List.mem_cons.mp hm with e | hm
    · contradiction
    · exact ih hSorted.of_cons (by simpa [latest,written] using hLast) pos flag hm

theorem mem_present_slice {xs : List (Option ℕ)} {a lo hi : ℕ} :
    a ∈ present (slice xs lo hi) ↔ ∃ x, lo ≤ x ∧ x < hi ∧ xs[x]? = some (some a) := by
  simp only [present, List.mem_toFinset, List.mem_filterMap, id_eq]
  constructor
  · rintro ⟨op, hm, rfl⟩
    obtain ⟨i, hi', hGet⟩ := List.mem_iff_getElem.mp hm
    have hSize : i < (hi - lo) := hi'.trans_le (List.length_take_le (hi - lo) (xs.drop lo))
    refine ⟨lo+i, by omega, by omega, ?_⟩
    have hGet' : (slice xs lo hi)[i]? = some (some a) := by
      rw [List.getElem?_eq_getElem hi', hGet]
    simpa only [slice, List.getElem?_take_of_lt hSize, List.getElem?_drop] using hGet'
  · rintro ⟨x, hlo, hhi, hGet⟩
    have hSize : x - lo < hi - lo := by omega
    have hGet' : (slice xs lo hi)[x-lo]? = some (some a) := by
      simpa only [slice, List.getElem?_take_of_lt hSize, List.getElem?_drop,
        Nat.add_sub_of_le hlo] using hGet
    exact ⟨some a, List.mem_of_getElem? hGet', rfl⟩

end ConvexLean.CutSchedule.OfflineTimeTree
