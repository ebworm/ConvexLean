import ConvexLean.CutWriteSound
import ConvexLean.OfflineLatest

/-! Describe the concrete output IDs used by each query and relate their
    write positions to the semantic departure groups. -/
namespace ConvexLean.CutSchedule

open QueryAggregates PathRepresentation
open QueryAggregates.SegmentQueries (present slice)
open OfflineTimeTree

theorem last_write_is_departure {A : Arrays} {k y lo hi x t out : ℕ}
    {pre : List (Operation × Option ℕ)} {xs ys : List (Option ℕ)} {g : Store}
    (hQ : (program A).out[k]? = some (.query y lo hi))
    (hP : pre.map Prod.fst = (program A).out.take k)
    (hR : Replay g xs pre ys) (hLast : latest x pre = some (t,out)) :
    departure A x y = (t : WithBot ℕ) := by
  obtain ⟨flag,hW⟩ := hR.latest_origin hLast
  have hm : Operation.write t x flag ∈ (program A).out.take k := by
    rw [← hP]
    exact List.mem_map_of_mem (f := Prod.fst) hW
  obtain ⟨ht,hW⟩ := (write_before_query_iff hQ).mp hm
  have hSorted : (pre.map Prod.fst).Pairwise (fun q r => q.position ≤ r.position) := by
    rw [hP]
    exact (program_positions A).sublist (List.take_sublist _ _)
  have hMax : (t : WithBot ℕ) ≤ departure A x y := by
    apply Finset.le_max
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht),?_⟩
    cases flag
    · exact Or.inr hW
    · exact Or.inl hW
  refine le_antisymm (Finset.max_le ?_) hMax
  intro pos hp
  obtain ⟨hTime,hWrite⟩ := Finset.mem_filter.mp hp
  have hAt := Nat.le_of_lt_succ (Finset.mem_range.mp hTime)
  apply WithBot.coe_le_coe.mpr
  rcases hWrite with hWrite | hWrite
  · apply hR.latest_upper hSorted hLast pos true
    rw [hP]
    exact (write_before_query_iff hQ).mpr ⟨hAt,hWrite⟩
  · apply hR.latest_upper hSorted hLast pos false
    rw [hP]
    exact (write_before_query_iff hQ).mpr ⟨hAt,hWrite⟩

theorem query_latest_exists {A : Arrays} {k y lo hi x t : ℕ}
    {pre : List (Operation × Option ℕ)} {xs ys : List (Option ℕ)} {g : Store}
    (hQ : (program A).out[k]? = some (.query y lo hi))
    (hP : pre.map Prod.fst = (program A).out.take k)
    (hR : Replay g xs pre ys) (hx : x < A.side) (ht : t ≤ y) (hf : A.f x = some t) :
    ∃ pos out, latest x pre = some (pos,out) := by
  have hy : y < A.side := ((program_mem A).mp (List.mem_of_getElem? hQ)).1
  have hW := program_has_initial hx (ht.trans_lt hy) hf
  have hm := (write_before_query_iff hQ).mpr ⟨ht,hW⟩
  rw [← hP] at hm
  cases he : latest x pre with
  | none => exact (hR.latest_none he t true hm).elim
  | some v => exact ⟨v.1,v.2,rfl⟩

private theorem query_source_matches {g : Store} {xs : List (Option ℕ)} {a root lo hi : ℕ}
    (hQ : OptionalMatches g (present (slice xs lo hi)) (some root)) (hOut : Output g a) :
    (∃! path, Walk (Arc g) a root path) ↔ ∃ x, lo ≤ x ∧ x < hi ∧ xs[x]? = some (some a) := by
  rw [← mem_present_slice]
  exact ⟨fun ⟨_,hPath,_⟩ => hQ.sound hOut hPath, hQ.unique a⟩

theorem query_path_exact {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} {cap k y lo hi output input : ℕ}
    {pre : List (Operation × Option ℕ)} {current : List (Option ℕ)} {g : Store}
    (hA : Offset.Models G base A) (hX : G.Capped) (hG : ∀ y x, A.g y = some x → x < A.side)
    (hC : A.side ≤ cap) (hAt : (program A).out[k]? = some (.query y lo hi))
    (hPrefix : pre.map Prod.fst = (program A).out.take k)
    (hReplay : Replay g (List.replicate cap none) pre current)
    (hMatch : OptionalMatches g (present (slice current lo hi)) (some input)) (hO : Output g output) :
    (∃! path, Walk (Arc g) output input path) ↔
      ∃ x pos, lo ≤ x ∧ x < hi ∧ G.edge (base+x) (base+A.side+y) ∧ latest x pre = some (pos,output) := by
  have hQ := List.mem_of_getElem? hAt
  have hP := (program_mem A).mp hQ
  obtain ⟨last,hLast,hRow⟩ := row_query_iff.mp hP.2
  obtain ⟨l,r,hE,_,hHi⟩ := partition_nonempty y (last+1) _ hRow
  cases hE
  have hB := hG _ _ hLast
  have hCurrent {x : ℕ} (hx : x < cap) :
      current[x]? = some ((latest x pre).map Prod.snd) := by
    have hV := hReplay.key_value (key := x) (by simpa using hx)
    simpa using hV
  rw [query_source_matches hMatch hO]
  constructor
  · rintro ⟨x,hL,hR,hCurrentOut⟩
    have hx : x < A.side := by omega
    have hVal := hCurrent (hx.trans_le hC)
    rw [hCurrentOut] at hVal
    cases hLastW : latest x pre with
    | none => simp [hLastW] at hVal
    | some value =>
      obtain ⟨t,a⟩ := value
      have he : output = a := by simpa [hLastW] using hVal
      subst a
      obtain ⟨flag,hW⟩ := hReplay.latest_origin hLastW
      have hm : Operation.write t x flag ∈ (program A).out.take k := by
        rw [← hPrefix]
        exact List.mem_map_of_mem (f := Prod.fst) hW
      obtain ⟨ht,hWrite⟩ := (write_before_query_iff hAt).mp hm
      obtain ⟨_,f,hf,hF⟩ := write_implies_initialized hA hWrite
      have hEdge := (Offset.edge_iff hA hX hx hP.1 (hf.trans_lt (ht.trans_lt hP.1)) hB hF hLast).mpr
        ⟨hf.trans ht,by omega⟩
      exact ⟨x,t,hL,hR,hEdge,hLastW⟩
  · rintro ⟨x,pos,hL,hR,hE,hLatest⟩
    have hx : x < cap := (by omega : x < A.side).trans_le hC
    exact ⟨x,hL,hR,by simpa [hLatest] using hCurrent hx⟩

/-- Every edge covered by a scheduled query uses a real, current
    departure, and the built auxiliary graph connects it uniquely to the
    recorded arrival. The position is exactly the latest write through
    this query's graph position. -/
theorem runCut_edge_record_path {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hA : Offset.Models G base A) (hG : ∀ y x, A.g y = some x → x < A.side)
    {x y lo hi : ℕ} (hx : x < A.side) (hy : y < A.side)
    (hEdge : G.edge (base+x) (base+A.side+y))
    (hLo : lo ≤ x) (hHi : x < hi) (hQuery : Operation.query y lo hi ∈ (program A).out) :
    let result := (runCut A).out
    ∃ (t output input : ℕ) (first : Bool), departure A x y = (t : WithBot ℕ) ∧ Output result.store output ∧
      (Operation.write t x first,some output) ∈ result.records ∧
      (Operation.query y lo hi,some input) ∈ result.records ∧
      (∃! path, Walk (Arc result.store) output input path) := by
  intro result
  have hReplay := runCut_replay A hG
  obtain ⟨_,_,_,records,hRecords,hMap,hR⟩ := hReplay.content
  let q := Operation.query y lo hi
  let k := (program A).out.idxOf q
  have hAt : (program A).out[k]? = some (.query y lo hi) := List.getElem?_idxOf hQuery
  have hRecord : ∃ marker : Option ℕ, records[k]? = some (q,marker) := by
    have h := congrArg (fun rs : List Operation => rs[k]?) hMap
    rw [List.getElem?_map,hAt] at h
    cases he : records[k]? with
    | none => simp [he] at h
    | some r =>
      have hOp : r.1 = q := by simpa [he,q] using h
      have hPair : r = (q,r.2) := Prod.ext hOp rfl
      exact ⟨r.2,by simpa only [he] using congrArg some hPair⟩
  obtain ⟨marker,hAtR⟩ := hRecord
  obtain ⟨current,hPrefix,hQ⟩ := hR.query_at hAtR
  have hPre : (records.take k).map Prod.fst = (program A).out.take k := by
    rw [List.map_take,hMap]
  obtain ⟨t,_,hf,ht⟩ := Offset.first_compiles hA hx hy hEdge
  obtain ⟨pos,output,hLatest⟩ := query_latest_exists hAt hPre hPrefix hx ht hf
  obtain ⟨first,hWrite⟩ := hPrefix.latest_origin hLatest
  have hK : x < (List.replicate (2 ^ padHeight A.side) (none : Option ℕ)).length := by
    rw [List.length_replicate]
    exact hx.trans_le ((by omega : A.side ≤ 6*A.side).trans (padHeight_fits A.side))
  have hLive : current[x]? = some (some output) := by
    have hh := hPrefix.key_value hK
    simpa [hLatest] using hh
  have hMem : output ∈ present (slice current lo hi) := mem_present_slice.mpr ⟨x,hLo,hHi,hLive⟩
  cases marker with
  | none => exact (Finset.notMem_empty _ (hQ ▸ hMem)).elim
  | some input =>
    have hOut := hQ.outputs_valid output hMem
    change result.records = records.reverse ++ [] at hRecords
    rw [List.append_nil] at hRecords
    have hRecorded : (q,some input) ∈ result.records := by
      rw [hRecords,List.mem_reverse]
      exact List.mem_of_getElem? hAtR
    have hWritten : (Operation.write pos x first,some output) ∈ result.records := by
      rw [hRecords,List.mem_reverse]
      exact List.mem_of_mem_take hWrite
    exact ⟨pos,output,input,first,last_write_is_departure hAt hPre hPrefix hLatest,
      hOut,hWritten,hRecorded,(query_source_matches hQ hOut).mpr ⟨x,hLo,hHi,hLive⟩⟩

theorem runCut_edge_path {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hA : Offset.Models G base A) (hG : ∀ y x, A.g y = some x → x < A.side)
    {x y lo hi : ℕ} (hx : x < A.side) (hy : y < A.side)
    (hEdge : G.edge (base+x) (base+A.side+y))
    (hLo : lo ≤ x) (hHi : x < hi) (hQuery : Operation.query y lo hi ∈ (program A).out) :
    let result := (runCut A).out
    ∃ t output input : ℕ, departure A x y = (t : WithBot ℕ) ∧ Output result.store output ∧
      (Operation.query y lo hi,some input) ∈ result.records ∧
      (∃! path, Walk (Arc result.store) output input path) := by
  obtain ⟨t,out,input,_,hDeparture,hOutput,_,hRecorded,hWalk⟩ :=
    runCut_edge_record_path hA hG hx hy hEdge hLo hHi hQuery
  exact ⟨t,out,input,hDeparture,hOutput,hRecorded,hWalk⟩

end ConvexLean.CutSchedule
