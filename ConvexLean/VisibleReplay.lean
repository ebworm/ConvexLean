import ConvexLean.VisibleOrder
import ConvexLean.OfflineReplay

/-! The replay of a suffix sweep identifies a query's live key interval.
    The numeric reader obtains its cardinality. -/

namespace ConvexLean.CutSchedule.VisibleReplay

open QueryAggregates QueryAggregates.OfflineGaps
open QueryAggregates.SegmentQueries (present slice)
open OfflineTimeTree VisibleArrays VisibleOrder

private theorem replay_query_split {g : Store} {xs ys : List (Option ℕ)}
    {pre post : List (Operation × Option ℕ)} {y lo hi : ℕ} {a : Option ℕ}
    (h : Replay g xs (pre ++ (.query y lo hi, a) :: post) ys) :
    ∃ current, Replay g xs pre current ∧ OptionalMatches g (present (slice current lo hi)) a ∧
      Replay g current post ys := by
  induction pre generalizing xs with
  | nil =>
    cases h with
    | query hQ hR => exact ⟨xs, .nil xs, hQ, hR⟩
  | cons op pre ih =>
    cases h with
    | write hW hR =>
      obtain ⟨current, hP, hQ, hTail⟩ := ih hR
      exact ⟨current, .write hW hP, hQ, hTail⟩
    | query hQ hR =>
      obtain ⟨current, hP, hQ', hTail⟩ := ih hR
      exact ⟨current, .query hQ hP, hQ', hTail⟩

private theorem replay_present_iff {g : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) (i : ℕ) (hi : i < xs.length) :
    (∃ a, ys[i]? = some (some a)) ↔
      (∃ a, xs[i]? = some (some a)) ∨ ∃ y first, Operation.write y i first ∈ ops.map Prod.fst := by
  induction h with
  | nil => simp
  | @write xs ys rest y key first a ho hRest ih =>
    have hi' : i < (xs.set key (some a)).length := by simpa using hi
    rw [ih hi']
    by_cases he : key = i
    · subst key
      simp only [List.getElem?_set, ite_true, hi]
      exact ⟨fun _ => Or.inr ⟨y, first, by simp⟩, fun _ => Or.inl ⟨a, rfl⟩⟩
    · simp only [List.getElem?_set_ne he, List.map_cons, List.mem_cons, Operation.write.injEq]
      constructor
      · rintro (ha | ⟨t, f, ht⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨t, f, Or.inr ht⟩
      · rintro (ha | ⟨t, f, ht | ht⟩)
        · exact Or.inl ha
        · exact (he ht.2.1.symm).elim
        · exact Or.inr ⟨t, f, ht⟩
  | query hQ hRest ih => simpa using ih hi

private theorem index_unique {xs : List (Option ℕ)} (h : UniqueOutputs xs)
    {i j a : ℕ} (hi : xs[i]? = some (some a)) (hj : xs[j]? = some (some a)) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons p xs ih =>
    have hTail : UniqueOutputs xs := by
      cases p <;> simp_all [UniqueOutputs]
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have hp : p = some a := by simpa using hi
        subst p
        have hj' : xs[j]? = some (some a) := by simpa using hj
        have hm : a ∈ xs.filterMap id := List.mem_filterMap.mpr ⟨some a, List.mem_of_getElem? hj', rfl⟩
        exact ((List.nodup_cons.mp (show (a :: xs.filterMap id).Nodup from h)).1 hm).elim
    | succ i =>
      cases j with
      | zero =>
        have hp : p = some a := by simpa using hj
        subst p
        have hi' : xs[i]? = some (some a) := by simpa using hi
        have hm : a ∈ xs.filterMap id := List.mem_filterMap.mpr ⟨some a, List.mem_of_getElem? hi', rfl⟩
        exact ((List.nodup_cons.mp (show (a :: xs.filterMap id).Nodup from h)).1 hm).elim
      | succ j => exact congrArg Nat.succ (ih hTail (by simpa using hi) (by simpa using hj))

private theorem mem_present_slice {xs : List (Option ℕ)} {a lo hi : ℕ} :
    a ∈ present (slice xs lo hi) ↔
      ∃ x, lo ≤ x ∧ x < hi ∧ xs[x]? = some (some a) := by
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

theorem query_count {A : Arrays} {first : ℕ → ℕ} {g : Store} {cap y lo hi : ℕ}
    {pre post : List (Operation × Option ℕ)} {finished : List (Option ℕ)} {arrival : Option ℕ}
    (hCap : A.side ≤ cap) (hF : Forward g) (hB : VisibleTotals.Binary g)
    (hReplayed : Replay g (List.replicate cap none) (pre ++ (.query y lo hi, arrival) :: post) finished)
    (hMap : (pre ++ (.query y lo hi, arrival) :: post).map Prod.fst = (VisibleArrays.program A first).out)
    (hUnique : UniqueOutputs finished) :
    VisibleTotals.read (VisibleTotals.totals g).out arrival = (liveKeys A first y).card := by
  classical
  obtain ⟨current, hPre, hQ, hPost⟩ := replay_query_split hReplayed
  let q := Operation.query y lo hi
  have hQMem : q ∈ (VisibleArrays.program A first).out := by
    rw [← hMap, List.map_append, List.map_cons]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨hy, hLo, last, hLast, hLoLast, hLastSide, hHi⟩ := program_query_iff.mp hQMem
  have hPrefix : pre.map Prod.fst = (VisibleArrays.program A first).out.take (time A first q) := by
    have hGet : (VisibleArrays.program A first).out[pre.length]? = some q := by
      rw [← hMap, List.map_append]
      simp [q]
    have hIndex : time A first q = pre.length := by
      obtain ⟨hP, hV⟩ := List.getElem?_eq_some_iff.mp hGet
      exact hV ▸ (program_nodup A first).idxOf_getElem pre.length hP
    rw [hIndex, ← hMap, List.map_append]
    simp
  have hCurrent {x : ℕ} (hx : x < A.side) :
      (∃ a, current[x]? = some (some a)) ↔ ∃ t ≤ y, A.f x = some t := by
    rw [replay_present_iff hPre x (by simpa using hx.trans_le hCap)]
    rw [List.getElem?_replicate_of_lt (hx.trans_le hCap), hPrefix]
    simp only [Option.some.injEq, reduceCtorEq, exists_false, false_or]
    constructor
    · rintro ⟨t, flag, hW⟩
      have hm := List.mem_of_mem_take hW
      obtain ⟨rfl, _, _, _⟩ := program_write_iff.mp hm
      obtain ⟨_, hf, ht⟩ := (write_mem_take_query_iff hQMem).mp hW
      exact ⟨t, ht, hf⟩
    · rintro ⟨t, ht, hf⟩
      exact ⟨t, true, (write_mem_take_query_iff hQMem).mpr ⟨hx, hf, ht⟩⟩
  have hLive {x : ℕ} : x ∈ liveKeys A first y ↔
      lo ≤ x ∧ x < hi ∧ ∃ a, current[x]? = some (some a) := by
    rw [mem_liveKeys]
    constructor
    · rintro ⟨hx, hlo, hf, g, hg, hG⟩
      have hG' : g = last := Option.some.inj (hg.symm.trans hLast)
      exact ⟨hLo ▸ hlo, by omega, (hCurrent hx).mpr hf⟩
    · rintro ⟨hlo, hhi, ha⟩
      have hx : x < A.side := by omega
      exact ⟨hx, hLo.symm ▸ hlo, (hCurrent hx).mp ha, last, hLast, by omega⟩
  have hRemains {x a : ℕ} (hx : x ∈ liveKeys A first y) (ha : current[x]? = some (some a)) :
      finished[x]? = some (some a) := by
    rw [← Replay.no_write hPost]
    · exact ha
    · intro t flag hW
      have hMap' : pre.map Prod.fst ++ q :: post.map Prod.fst = (VisibleArrays.program A first).out := by
        simpa [q] using hMap
      have hm : Operation.write t x flag ∈ (VisibleArrays.program A first).out :=
        hMap' ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hW)
      obtain ⟨rfl, _, hx', hf⟩ := program_write_iff.mp hm
      obtain ⟨_, _, ⟨u, hu, hFu⟩, _, _, _⟩ := mem_liveKeys.mp hx
      have e : t = u := Option.some.inj (hf.symm.trans hFu)
      subst u
      have hP : Operation.write t x true ∈ pre.map Prod.fst :=
        hPrefix.symm ▸ (write_mem_take_query_iff hQMem).mpr ⟨hx', hf, hu⟩
      have hN : (pre.map Prod.fst ++ q :: post.map Prod.fst).Pairwise (· ≠ ·) :=
        hMap'.symm ▸ program_nodup A first
      exact ((List.pairwise_append.mp hN).2.2 _ hP _ (List.mem_cons_of_mem _ hW)) rfl
  let value := fun x : ℕ => ((current[x]?).getD none).getD 0
  have hImage : (liveKeys A first y).image value = present (slice current lo hi) := by
    ext a
    rw [Finset.mem_image, mem_present_slice]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hlo, hhi, b, hb⟩ := hLive.mp hx
      exact ⟨x, hlo, hhi, by simp [value, hb]⟩
    · rintro ⟨x, hlo, hhi, hGet⟩
      exact ⟨x, hLive.mpr ⟨hlo, hhi, a, hGet⟩, by simp [value, hGet]⟩
  have hInj : Set.InjOn value ↑(liveKeys A first y) := by
    intro x hx z hz he
    obtain ⟨_, _, a, hA⟩ := hLive.mp hx
    obtain ⟨_, _, b, hC⟩ := hLive.mp hz
    have hab : a = b := by simpa [value, hA, hC] using he
    subst b
    exact index_unique hUnique (hRemains hx hA) (hRemains hz hC)
  rw [VisibleTotals.read_matches hF hB hQ, ← hImage, Finset.card_image_of_injOn hInj]

private theorem readQueries_mem {values : Array ℕ} {records : List (Operation × Option ℕ)} {y c : ℕ} :
    (y,c) ∈ VisibleSweep.readQueries values records ↔
      ∃ lo hi a, (Operation.query y lo hi, a) ∈ records ∧ VisibleTotals.read values a = c := by
  rw [VisibleSweep.readQueries, List.mem_filterMap]
  constructor
  · rintro ⟨⟨op,a⟩, hm, he⟩
    cases op with
    | write => simp at he
    | query pos lo hi =>
      change some (pos, VisibleTotals.read values a) = some (y,c) at he
      have e := Option.some.inj he
      have hY : pos = y := congrArg Prod.fst e
      subst pos
      exact ⟨lo, hi, a, hm, congrArg Prod.snd e⟩
  · rintro ⟨lo,hi,a,hm,rfl⟩
    exact ⟨(.query y lo hi,a), hm, rfl⟩

theorem run_mem_iff (A : Arrays) (first : ℕ → ℕ) (y c : ℕ) :
    (y,c) ∈ (VisibleSweep.run A first).out ↔
      y < A.side ∧ (∃ last, A.g y = some last ∧ first y ≤ last ∧ last < A.side) ∧
        c = (liveKeys A first y).card := by
  let plan := (VisibleSweep.cutPlan A first).out
  let H := VisibleSweep.height A
  let sweep := visit plan (firstRuntime plan H)
  have hCap : A.side ≤ 2 ^ H := (by omega : A.side ≤ 6*A.side).trans (padHeight_fits A.side)
  obtain ⟨hP, hK⟩ := VisibleSweep.plan_good A first
  have hR := firstRuntime_replay hP hK
  rw [VisibleSweep.cutPlan_operations] at hR
  obtain ⟨finished, _, hUnique, records, hRecords, hMap, hReplay⟩ := hR.content
  have hBin : VisibleTotals.Binary (firstRuntime plan H).store := by
    intro i h
    simp [firstRuntime] at h
  have hB := (visit_store_budget plan (firstRuntime plan H) hBin).1
  change sweep.out.records = records.reverse ++ [] at hRecords
  have hRecords' : sweep.out.records.reverse = records := by simpa using congrArg List.reverse hRecords
  change (y,c) ∈ VisibleSweep.readQueries (VisibleTotals.totals sweep.out.store).out sweep.out.records.reverse ↔ _
  rw [hRecords', readQueries_mem]
  have hCount {lo hi a} (hm : (Operation.query y lo hi,a) ∈ records) :
      VisibleTotals.read (VisibleTotals.totals sweep.out.store).out a = (liveKeys A first y).card := by
    obtain ⟨pre, post, he⟩ := List.append_of_mem hm
    rw [he] at hReplay hMap
    exact query_count hCap hR.forward hB hReplay hMap hUnique
  constructor
  · rintro ⟨lo,hi,a,hm,hValue⟩
    have hQ := program_query_iff.mp (hMap ▸ List.mem_map_of_mem (f := Prod.fst) hm)
    obtain ⟨hy, hLo, last, hg, hlo, hlast, _⟩ := hQ
    exact ⟨hy, ⟨last,hg,hLo.symm ▸ hlo,hlast⟩, hValue.symm.trans (hCount hm)⟩
  · rintro ⟨hy,⟨last,hg,hlo,hlast⟩,rfl⟩
    have hQ : Operation.query y (first y) (last+1) ∈ (VisibleArrays.program A first).out :=
      program_query_iff.mpr ⟨hy,rfl,last,hg,hlo,hlast,rfl⟩
    obtain ⟨⟨op,a⟩, hm, he⟩ := List.mem_map.mp (hMap.symm ▸ hQ)
    change op = .query y (first y) (last+1) at he
    subst op
    exact ⟨_,_,a,hm,hCount hm⟩

theorem absent_query_zero_at {A : Arrays} {first : ℕ → ℕ} {y : ℕ}
    (hG : ∀ x, A.g y = some x → x < A.side)
    (hNone : ¬ ∃ last, A.g y = some last ∧ first y ≤ last ∧ last < A.side) :
    liveKeys A first y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_, hLo, _, z, hg, hHi⟩ := mem_liveKeys.mp hx
  exact hNone ⟨z, hg, hLo.trans hHi, hG z hg⟩

theorem absent_query_zero {A : Arrays} {first : ℕ → ℕ} {y : ℕ}
    (hG : ∀ y x, A.g y = some x → x < A.side)
    (hNone : ¬ ∃ last, A.g y = some last ∧ first y ≤ last ∧ last < A.side) :
    liveKeys A first y = ∅ := absent_query_zero_at (hG y) hNone

theorem run_positions (A : Arrays) (first : ℕ → ℕ) :
    (VisibleSweep.run A first).out.Pairwise (fun a b => a.1 < b.1) := by
  let plan := (VisibleSweep.cutPlan A first).out
  let H := VisibleSweep.height A
  let sweep := visit plan (firstRuntime plan H)
  let recorded := sweep.out.records.reverse
  have hMap : recorded.map Prod.fst = (VisibleArrays.program A first).out := VisibleSweep.visit_records A first
  have hSorted := List.pairwise_map.mp (hMap.symm ▸ program_before A first)
  change (VisibleSweep.readQueries _ recorded).Pairwise _
  rw [VisibleSweep.readQueries, List.pairwise_filterMap]
  apply hSorted.imp
  rintro ⟨op,a⟩ ⟨op',b⟩ h p hp q hq
  cases op with
  | write => simp at hp
  | query y lo hi =>
    cases op' with
    | write => simp at hq
    | query z lo' hi' =>
      have hp' : p = (y, VisibleTotals.read (VisibleTotals.totals sweep.out.store).out a) := by
        exact Option.some.inj hp.symm
      have hq' : q = (z, VisibleTotals.read (VisibleTotals.totals sweep.out.store).out b) := by
        exact Option.some.inj hq.symm
      subst p q
      simpa [Before, Within, Operation.position] using h

theorem run_length_le (A : Arrays) (first : ℕ → ℕ) : (VisibleSweep.run A first).out.length ≤ A.side := by
  let rows := (VisibleSweep.run A first).out.map Prod.fst
  have hs : rows.Pairwise (· < ·) := List.pairwise_map.mpr (run_positions A first)
  have hBound : rows.toFinset ⊆ Finset.range A.side := by
    intro y hy
    obtain ⟨⟨y',c⟩, hy', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact Finset.mem_range.mpr ((run_mem_iff A first y' c).mp hy').1
  have hLen : rows.toFinset.card = (VisibleSweep.run A first).out.length := by
    rw [List.toFinset_card_of_nodup (hs.imp fun h => h.ne)]
    exact List.length_map Prod.fst
  rw [← hLen]
  exact (Finset.card_le_card hBound).trans_eq (Finset.card_range A.side)

end ConvexLean.CutSchedule.VisibleReplay
