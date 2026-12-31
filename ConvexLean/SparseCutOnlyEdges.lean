import ConvexLean.SparseCutConnection
import ConvexLean.SparseCutChoices

/-! Every path between a recorded output and a recorded query certifies
    an actual terrain edge, and both port records specify its groups. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open OrderedGraph DyadicCuts OfflineTimeTree QueryAggregates PathRepresentation
open QueryAggregates.SegmentQueries (present slice)

theorem recorded_id_injective {records : List (Operation × Option ℕ)}
    (h : (records.filterMap Prod.snd).Nodup) {x y : Operation} {id : ℕ}
    (hx : (x,some id) ∈ records) (hy : (y,some id) ∈ records) : x = y := by
  induction records with
  | nil => simp at hx
  | cons r rs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases List.mem_cons.mp hy with he | hy
      · exact (Prod.mk.inj he).1.symm
      · have hn := (List.nodup_cons.mp (show (id :: rs.filterMap Prod.snd).Nodup from h)).1
        exact (hn (List.mem_filterMap.mpr ⟨(y,some id),hy,rfl⟩)).elim
    · rcases List.mem_cons.mp hy with he | hy
      · have hr : r.2 = some id := (congrArg Prod.snd he).symm
        have hP : (id :: rs.filterMap Prod.snd).Nodup := by simpa only [List.filterMap_cons,hr] using h
        exact ((List.nodup_cons.mp hP).1 (List.mem_filterMap.mpr ⟨(x,some id),hx,rfl⟩)).elim
      · have hN : (rs.filterMap Prod.snd).Nodup := by
          cases hr : r.2 with
          | none => simpa [List.filterMap_cons,hr] using h
          | some p =>
            have hp : (p :: rs.filterMap Prod.snd).Nodup := by simpa only [List.filterMap_cons,hr] using h
            exact (List.nodup_cons.mp hp).2
        exact ih hN hx hy

theorem replay_write_output {g : Store} {xs ys : List (Option ℕ)} {records : List (Operation × Option ℕ)}
    (h : Replay g xs records ys) {t key id : ℕ} {flag : Bool}
    (hm : (Operation.write t key flag,some id) ∈ records) : Output g id := by
  induction h with
  | nil => simp at hm
  | write hO _ ih =>
    rcases List.mem_cons.mp hm with he | hm
    · obtain ⟨_,hID⟩ := Prod.mk.inj he
      rw [Option.some.inj hID]
      exact hO
    · exact ih hm
  | query hQ _ ih =>
    rcases List.mem_cons.mp hm with he | hm
    · rcases Prod.mk.inj he with ⟨hh,_⟩
      contradiction
    · exact ih hm

theorem only_cut_edges_at {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hA : Offset.Models G base A) (hX : G.Capped) (hG : ∀ y x, A.g y = some x → x < A.side)
    {t x id y lo hi root : ℕ} {flag : Bool} {path : List ℕ}
    (hW : (Operation.write t x flag,some id) ∈ (runCut A).out.records)
    (hQ : (Operation.query y lo hi,some root) ∈ (runCut A).out.records)
    (hPath : Walk (Arc (runCut A).out.store) id root path) :
    G.edge (base+x) (base+A.side+y) ∧ lo ≤ x ∧ x < hi ∧ departure A x y = (t : WithBot ℕ) ∧
      ∃ k : ℕ, (runCut A).out.records.reverse[k]? = some (.query y lo hi,some root) ∧
        latest x ((runCut A).out.records.reverse.take k) = some (t,id) := by
  have hRun := runCut_replay A hG
  obtain ⟨_,_,_,records,hRecords,hMap,hReplay⟩ := hRun.content
  change (runCut A).out.records = records.reverse ++ [] at hRecords
  rw [List.append_nil] at hRecords
  have hRecords' : (runCut A).out.records.reverse = records := by simpa using congrArg List.reverse hRecords
  have hIds := runCut_record_ids A
  have hOut : Output (runCut A).out.store id := replay_write_output hReplay (by simpa [hRecords] using hW)
  have hQ' : (Operation.query y lo hi,some root) ∈ records := by simpa [hRecords] using hQ
  obtain ⟨k,hAt⟩ := List.mem_iff_getElem?.mp hQ'
  have hOp : (program A).out[k]? = some (.query y lo hi) := by
    rw [← hMap,List.getElem?_map,hAt]
    rfl
  have hPrefix : (records.take k).map Prod.fst = (program A).out.take k := by
    rw [List.map_take,hMap]
  obtain ⟨current,hPast,hMatch⟩ := hReplay.query_at hAt
  have hSome := hMatch.unique id (hMatch.sound hOut hPath)
  have hCap : A.side ≤ 2^padHeight A.side := (by omega : A.side ≤ 6*A.side).trans (padHeight_fits A.side)
  obtain ⟨z,time,hLo,hHi,hEdge,hZ⟩ :=
    (query_path_exact hA hX hG hCap hOp hPrefix hPast hMatch hOut).mp hSome
  obtain ⟨first,hHit⟩ := hPast.latest_origin hZ
  have hOther : (Operation.write time z first,some id) ∈ (runCut A).out.records := by
    rw [hRecords,List.mem_reverse]
    exact List.mem_of_mem_take hHit
  obtain ⟨rfl,rfl,_⟩ := Operation.write.inj (recorded_id_injective hIds hW hOther)
  exact ⟨hEdge,hLo,hHi,last_write_is_departure hOp hPrefix hPast hZ,k,by rw [hRecords']; exact hAt,
    by rw [hRecords']; exact hZ⟩

theorem only_cut_edges {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hA : Offset.Models G base A) (hX : G.Capped) (hG : ∀ y x, A.g y = some x → x < A.side)
    {t x id y lo hi root : ℕ} {flag : Bool} {path : List ℕ}
    (hW : (Operation.write t x flag,some id) ∈ (runCut A).out.records)
    (hQ : (Operation.query y lo hi,some root) ∈ (runCut A).out.records)
    (hPath : Walk (Arc (runCut A).out.store) id root path) :
    G.edge (base+x) (base+A.side+y) ∧ lo ≤ x ∧ x < hi ∧ departure A x y = (t : WithBot ℕ) := by
  obtain ⟨he,hLo,hHi,hDep,_⟩ := only_cut_edges_at hA hX hG hW hQ hPath
  exact ⟨he,hLo,hHi,hDep⟩

theorem only_edges {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {u v : Fin n} {o a : AtVertex H} {path : List (Port H)}
    (hO : o ∈ (prepare n F.arrays).out.2.leftPorts.getD u.val [])
    (hA : a ∈ (prepare n F.arrays).out.2.rightPorts.getD v.val [])
    (hPath : Walk (aux F.arrays) o.port a.port path) : G.edge u v := by
  obtain ⟨hU,i,t,x,id,first,hWrite,rfl⟩ := (prepare_out_mem F.arrays u.isLt).mp hO
  obtain ⟨hV,j,y,lo,hi,root,hQuery,rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp hA
  obtain ⟨hIJ,_,hWalk,_⟩ := global_path F.arrays hPath
  change i = j at hIJ
  subst j
  obtain ⟨he,_,_,_⟩ := only_cut_edges (F.models i) (padNat_capped hX) (hG i) hWrite hQuery hWalk
  change base i+x = u.val at hU
  change base i+side i+y = v.val at hV
  rw [F.side_eq i,hU,hV] at he
  exact (padNat_edge G).mp he

private theorem uniqueCovered {x : ℕ} {qs : List Operation} {a b : Operation}
    (h : qs.Pairwise (fun p q => ¬(p.covers x ∧ q.covers x)))
    (ha : a ∈ qs) (hb : b ∈ qs) (hA : a.covers x) (hB : b.covers x) : a = b := by
  induction h with
  | nil => simp at ha
  | cons hOrd _ ih =>
    rcases List.mem_cons.mp ha with he | ha
    · rcases List.mem_cons.mp hb with he' | hb
      · exact he.trans he'.symm
      · exact (hOrd b hb ⟨he ▸ hA,hB⟩).elim
    · rcases List.mem_cons.mp hb with he | hb
      · exact (hOrd a ha ⟨he ▸ hB,hA⟩).elim
      · exact ih ha hb

theorem arrival_of_covered {A : Arrays} {x y lo hi : ℕ}
    (hQ : Operation.query y lo hi ∈ (program A).out) (hLo : lo ≤ x) (hHi : x < hi) :
    arrival A x y = some (.query y lo hi) := by
  have hS : (arrival A x y).isSome := List.find?_isSome.mpr
    ⟨.query y lo hi,hQ,by simp [queryContains,hLo,hHi]⟩
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hS
  obtain ⟨l,r,rfl,hm,hL,hR⟩ := arrival_spec hq
  obtain ⟨last,hZ,hP⟩ := row_query_iff.mp ((program_mem A).mp hQ).2
  obtain ⟨last',hZ',hP'⟩ := row_query_iff.mp ((program_mem A).mp hm).2
  have he : last' = last := Option.some.inj (hZ'.symm.trans hZ)
  subst last'
  have hQEq := uniqueCovered (partition_unique y (last+1) x _) hP' hP ⟨hL,hR⟩ ⟨hLo,hHi⟩
  exact hq.trans (congrArg some hQEq)

theorem only_edges_codes {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {u v : Fin n} {o a : AtVertex H} {path : List (Port H)}
    (hO : o ∈ (prepare n F.arrays).out.2.leftPorts.getD u.val [])
    (hA : a ∈ (prepare n F.arrays).out.2.rightPorts.getD v.val [])
    (hPath : Walk (aux F.arrays) o.port a.port path) :
    G.edge u v ∧ F.outCode hPad u v = SparseCutChoices.physicalOutput o ∧
      F.inCode hPad v u = SparseCutChoices.physicalInput a := by
  obtain ⟨hU,i,t,x,id,first,hWrite,rfl⟩ := (prepare_out_mem F.arrays u.isLt).mp hO
  obtain ⟨hV,j,y,lo,hi,root,hQuery,rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp hA
  obtain ⟨hIJ,_,hWalk,_⟩ := global_path F.arrays hPath
  change i = j at hIJ
  subst j
  obtain ⟨he,hLo,hHi,hDep⟩ := only_cut_edges (F.models i) (padNat_capped hX) (hG i) hWrite hQuery hWalk
  change base i+x = u.val at hU
  change base i+side i+y = v.val at hV
  let A := F.arrays i
  have hQueryMem : Operation.query y lo hi ∈ (program A).out := by
    rw [← runCut_trace A (hG i)]
    exact List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mpr hQuery)
  have hWriteMem : Operation.write t x first ∈ (program A).out := by
    rw [← runCut_trace A (hG i)]
    exact List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mpr hWrite)
  have hx : x < A.side := (raw_bounded (raw_mem.mpr (write_generated hWriteMem))).2
  have hy : y < A.side := ((program_mem A).mp hQueryMem).1
  have hu : u ∈ (cut i).left := (padded_left_iff i u).mp (hU ▸ Offset.left_mem.mpr (by
    simpa only [A,F.side_eq] using hx))
  have hv : v ∈ (cut i).right := (padded_right_iff i v).mp (hV ▸ Offset.right_mem.mpr (by
    simpa only [A,F.side_eq] using hy))
  have h' := he
  rw [F.side_eq i,hU,hV] at h'
  refine ⟨(padNat_edge G).mp h',?_,?_⟩
  · rw [F.outCode_at hPad hu hv,← hU,← hV,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,hDep]
    rfl
  · rw [F.inCode_at hPad hu hv,← hU,← hV,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
      arrival_of_covered hQueryMem hLo hHi]
    rfl

end ConvexLean.CutSchedule.SparseCutRuns
