import ConvexLean.SparseCutOnlyEdges

/-! A query operation occurs at one time. Its exact replay state fixes
    which single output is visible at every covered key. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open OrderedGraph DyadicCuts OfflineTimeTree QueryAggregates PathRepresentation

private theorem query_at_program {A : Arrays} (hG : ∀ y x, A.g y = some x → x < A.side)
    {k y lo hi root : ℕ} (h : (runCut A).out.records.reverse[k]? = some (.query y lo hi,some root)) :
    (program A).out[k]? = some (.query y lo hi) := by
  rw [← runCut_trace A hG,List.getElem?_map,h]
  rfl

theorem query_time_unique {A : Arrays} (hG : ∀ y x, A.g y = some x → x < A.side)
    {k m y lo hi a b : ℕ}
    (hk : (runCut A).out.records.reverse[k]? = some (.query y lo hi,some a))
    (hm : (runCut A).out.records.reverse[m]? = some (.query y lo hi,some b)) : k = m := by
  have hK := query_at_program hG hk
  have hM := query_at_program hG hm
  obtain ⟨hKb,hKev⟩ := List.getElem?_eq_some_iff.mp hK
  obtain ⟨hMb,hMev⟩ := List.getElem?_eq_some_iff.mp hM
  have hValid : lo < hi := operation_well (List.mem_of_getElem? hK)
  have hOrder := SparseCutOrder.program_query_order A
  rcases lt_trichotomy k m with he | he | he
  · exact (hValid.not_ge (hOrder.rel_getElem_of_lt hKb hMb he y lo hi lo hi hKev hMev)).elim
  · exact he
  · exact (hValid.not_ge (hOrder.rel_getElem_of_lt hMb hKb he y lo hi lo hi hMev hKev)).elim

theorem cut_endpoints_unique {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hA : Offset.Models G base A) (hX : G.Capped) (hG : ∀ y x, A.g y = some x → x < A.side)
    {x y t t' id id' lo hi lo' hi' root root' : ℕ} {flag flag' : Bool} {path path' : List ℕ}
    (hw : (Operation.write t x flag,some id) ∈ (runCut A).out.records)
    (hq : (Operation.query y lo hi,some root) ∈ (runCut A).out.records)
    (hp : Walk (Arc (runCut A).out.store) id root path)
    (hw' : (Operation.write t' x flag',some id') ∈ (runCut A).out.records)
    (hq' : (Operation.query y lo' hi',some root') ∈ (runCut A).out.records)
    (hp' : Walk (Arc (runCut A).out.store) id' root' path') :
    (Operation.write t x flag,some id) = (.write t' x flag',some id') ∧
      (Operation.query y lo hi,some root) = (.query y lo' hi',some root') := by
  obtain ⟨_,hLo,hHi,_,k,hk,hLatest⟩ := only_cut_edges_at hA hX hG hw hq hp
  obtain ⟨_,hLo',hHi',_,m,hm,hLatest'⟩ := only_cut_edges_at hA hX hG hw' hq' hp'
  have hP := arrival_of_covered (List.mem_of_getElem? (query_at_program hG hk)) hLo hHi
  have hP' := arrival_of_covered (List.mem_of_getElem? (query_at_program hG hm)) hLo' hHi'
  obtain ⟨_,rfl,rfl⟩ := Operation.query.inj (Option.some.inj (hP.symm.trans hP'))
  have he := query_time_unique hG hk hm
  subst m
  have hR : root = root' := Option.some.inj (Prod.mk.inj (Option.some.inj (hk.symm.trans hm))).2
  have hI : id = id' := (Prod.mk.inj (Option.some.inj (hLatest.symm.trans hLatest'))).2
  subst id'
  subst root'
  exact ⟨Prod.ext (recorded_id_injective (runCut_record_ids A) hw hw') rfl,rfl⟩

theorem cut_route_unique {A : Arrays} (hG : ∀ y x, A.g y = some x → x < A.side)
    {t x id y lo hi root : ℕ} {flag : Bool} {path path' : List ℕ}
    (hw : (Operation.write t x flag,some id) ∈ (runCut A).out.records)
    (hq : (Operation.query y lo hi,some root) ∈ (runCut A).out.records)
    (hp : Walk (Arc (runCut A).out.store) id root path)
    (hp' : Walk (Arc (runCut A).out.store) id root path') : path = path' := by
  have h := runCut_replay A hG
  obtain ⟨_,_,_,records,hRecords,_,hR⟩ := h.content
  change (runCut A).out.records = records.reverse ++ [] at hRecords
  rw [List.append_nil] at hRecords
  have hOut := replay_write_output hR (by simpa [hRecords] using hw)
  have hQ : (Operation.query y lo hi,some root) ∈ records := by simpa [hRecords] using hq
  obtain ⟨k,hK⟩ := List.mem_iff_getElem?.mp hQ
  obtain ⟨_,_,hMatch⟩ := hR.query_at hK
  obtain ⟨p,_,hUnique⟩ := hMatch.unique id (hMatch.sound hOut hp)
  exact (hUnique path hp).trans (hUnique path' hp').symm

theorem port_paths_unique {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H)
    (hPad : n ≤ 2^H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    {u v : Fin n} {o a o' a' : AtVertex H} {path path' : List (Port H)}
    (hO : o ∈ (prepare n F.arrays).out.2.leftPorts.getD u.val [])
    (hA : a ∈ (prepare n F.arrays).out.2.rightPorts.getD v.val [])
    (hPath : Walk (aux F.arrays) o.port a.port path)
    (hO' : o' ∈ (prepare n F.arrays).out.2.leftPorts.getD u.val [])
    (hA' : a' ∈ (prepare n F.arrays).out.2.rightPorts.getD v.val [])
    (hPath' : Walk (aux F.arrays) o'.port a'.port path') : o = o' ∧ a = a' ∧ path = path' := by
  obtain ⟨_,_,hCode⟩ := only_edges_codes F hPad hX hG hO hA hPath
  obtain ⟨_,_,hCode'⟩ := only_edges_codes F hPad hX hG hO' hA' hPath'
  have hSame := hCode.symm.trans hCode'
  obtain ⟨hU,i,t,x,id,first,hWrite,rfl⟩ := (prepare_out_mem F.arrays u.isLt).mp hO
  obtain ⟨hV,j,y,lo,hi,root,hQuery,rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp hA
  obtain ⟨hU',i',t',x',id',first',hWrite',rfl⟩ := (prepare_out_mem F.arrays u.isLt).mp hO'
  obtain ⟨hV',j',y',lo',hi',root',hQuery',rfl⟩ := (prepare_in_mem F.arrays v.isLt).mp hA'
  obtain ⟨hIJ,ids,hWalk,rfl⟩ := global_path F.arrays hPath
  obtain ⟨hIJ',ids',hWalk',rfl⟩ := global_path F.arrays hPath'
  change i = j at hIJ
  change i' = j' at hIJ'
  subst j
  subst j'
  have hI : i = i' := (Prod.mk.inj (Option.some.inj hSame)).1
  subst i'
  change base i+x = u.val at hU
  change base i+x' = u.val at hU'
  change base i+side i+y = v.val at hV
  change base i+side i+y' = v.val at hV'
  obtain rfl := Nat.add_left_cancel (hU.trans hU'.symm)
  obtain rfl := Nat.add_left_cancel (hV.trans hV'.symm)
  obtain ⟨hDeparture,hArrival⟩ := cut_endpoints_unique (F.models i) (padNat_capped hX) (hG i)
    hWrite hQuery hWalk hWrite' hQuery' hWalk'
  obtain ⟨hW,hId⟩ := Prod.mk.inj hDeparture
  obtain ⟨hQ,hRoot⟩ := Prod.mk.inj hArrival
  obtain rfl := Option.some.inj hId
  obtain rfl := Option.some.inj hRoot
  obtain ⟨rfl,_,rfl⟩ := Operation.write.inj hW
  obtain ⟨_,rfl,rfl⟩ := Operation.query.inj hQ
  have he := cut_route_unique (hG i) hWrite hQuery hWalk hWalk'
  exact ⟨rfl,rfl,congrArg (List.map (Port.mk i)) he⟩

end ConvexLean.CutSchedule.SparseCutRuns
