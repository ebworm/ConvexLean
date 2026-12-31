import ConvexLean.OfflineRun

/-! Each non-null record names the fresh vertex allocated by that operation.
    Its ID is distinct from every ID issued earlier in the traversal. -/
namespace ConvexLean.CutSchedule.OfflineTimeTree

open QueryAggregates QueryAggregates.OfflineGaps

private theorem coalesce_grows (g : Store) (a : Option ℕ) (ps : List Piece) :
    g.size ≤ (coalesce g a ps).out.1.size := by
  induction ps generalizing g a with
  | nil => exact le_rfl
  | cons p ps ih =>
    cases p with
    | gap b => exact (join_extends g a b).size_le.trans (ih _ _)
    | block i t => exact ih g none

private theorem refine_grows (g : Store) (ks : List ℕ) (ps : List Piece) :
    g.size ≤ (refineListed g ks ps).out.1.size := coalesce_grows _ _ _

private theorem restore_grows (g : Store) (ps : List Piece) (updates : Updated) :
    g.size ≤ (restore g ps updates).out.store.size := by
  induction ps generalizing g updates with
  | nil => exact le_rfl
  | cons p ps ih =>
    cases p with
    | gap a => exact ih _ _
    | block key t =>
      cases t with
      | leaf a => exact ih _ _
      | branch w a l r =>
        let left := takeBlock (2*key) l updates
        let right := takeBlock (2*key+1) r left.2
        exact (join_extends g left.1.root right.1.root).size_le.trans (ih _ _)

structure NewRecords (s out : Runtime) : Prop where
  grows : s.store.size ≤ out.store.size
  issued : ∃ added, out.records = added ++ s.records ∧ (added.filterMap Prod.snd).Pairwise (· > ·) ∧
    ∀ i ∈ added.filterMap Prod.snd, s.store.size ≤ i ∧ i < out.store.size

private theorem arrival_id (g : Store) (a : Option ℕ) :
    g.size ≤ (attachArrival g a).out.1.size ∧
    ∀ i, (attachArrival g a).out.2 = some i → g.size ≤ i ∧ i < (attachArrival g a).out.1.size := by
  cases a <;> simp [attachArrival]

private theorem endpoints_id (g : Store) (a b c : Option ℕ) :
    g.size ≤ (queryEndpoints g a b c).out.1.size ∧
    ∀ i, (queryEndpoints g a b c).out.2 = some i → g.size ≤ i ∧ i < (queryEndpoints g a b c).out.1.size := by
  let l := join g a b
  let r := join l.1 l.2 c
  have hG := (join_extends g a b).size_le.trans (join_extends l.1 l.2 c).size_le
  obtain ⟨hg,hId⟩ := arrival_id r.1 r.2
  exact ⟨hG.trans hg, fun i hi => ⟨hG.trans (hId i hi).1,(hId i hi).2⟩⟩

private theorem NewRecords.one (s : Runtime) (op : Operation) (out : Runtime) (node : Option ℕ)
    (he : out.records = (op,node) :: s.records) (hg : s.store.size ≤ out.store.size)
    (hi : ∀ i, node = some i → s.store.size ≤ i ∧ i < out.store.size) : NewRecords s out := by
  refine ⟨hg,[(op,node)],he,?_,?_⟩
  · cases node <;> simp
  · intro i hm
    have hn : node = some i := by simpa using hm
    exact hi _ hn

theorem runLeaf_record_ids (s : Runtime) (op : Option Operation) : NewRecords s (runLeaf s op).out := by
  have hIdle : NewRecords s s := ⟨le_rfl,[],rfl,.nil,by simp⟩
  unfold runLeaf
  split
  · split
    · apply NewRecords.one _ _ _ _ rfl
      · simp [installLeaf]
      · intro i hi
        obtain rfl := Option.some.inj hi
        simp [installLeaf]
    · exact hIdle
  · split
    · rename_i a _ _ _
      have h := arrival_id s.store a
      exact NewRecords.one _ _ _ _ rfl h.1 h.2
    · exact hIdle
  · split
    · rename_i a m _ b _ _ _
      have h := endpoints_id s.store a m b
      exact NewRecords.one _ _ _ _ rfl h.1 h.2
    · exact hIdle
  · exact hIdle

theorem visit_record_ids (t : Tree) (s : Runtime) : NewRecords s (visit t s).out := by
  induction t generalizing s with
  | leaf op => exact runLeaf_record_ids s op
  | fork _ l r ihL ihR =>
    let dl := refineListed s.store l.keys s.pieces
    let sl : Runtime := ⟨dl.out.1,dl.out.2,s.records⟩
    let l' := visit l sl
    let ul := restore l'.out.store s.pieces (blocks l'.out.pieces)
    let dr := refineListed ul.out.store r.keys ul.out.pieces
    let sr : Runtime := ⟨dr.out.1,dr.out.2,l'.out.records⟩
    let r' := visit r sr
    let ur := restore r'.out.store ul.out.pieces (blocks r'.out.pieces)
    obtain ⟨hLG,ls,hLs,hLO,hLB⟩ := ihL sl
    obtain ⟨hRG,rs,hRs,hRO,hRB⟩ := ihR sr
    have hDL : s.store.size ≤ sl.store.size := refine_grows _ _ _
    have hDR : l'.out.store.size ≤ sr.store.size := (restore_grows _ _ _).trans (refine_grows _ _ _)
    have hUR : r'.out.store.size ≤ ur.out.store.size := restore_grows _ _ _
    have hL : s.store.size ≤ l'.out.store.size := hDL.trans hLG
    have hR : l'.out.store.size ≤ ur.out.store.size := hDR.trans (hRG.trans hUR)
    refine ⟨hL.trans hR,rs ++ ls,?_,?_,?_⟩
    · change r'.out.records = _
      change l'.out.records = ls ++ s.records at hLs
      change r'.out.records = rs ++ l'.out.records at hRs
      rw [hRs,hLs,List.append_assoc]
    · rw [List.filterMap_append,List.pairwise_append]
      refine ⟨hRO,hLO,fun a ha b hb => (hLB b hb).2.trans_le (hDR.trans (hRB a ha).1)⟩
    · intro i hi
      rw [List.filterMap_append,List.mem_append] at hi
      rcases hi with hi | hi
      · exact ⟨hL.trans (hDR.trans (hRB i hi).1), (hRB i hi).2.trans_le hUR⟩
      · exact ⟨hDL.trans (hLB i hi).1,(hLB i hi).2.trans_le hR⟩

theorem runCut_record_ids (A : Arrays) : ((runCut A).out.records.filterMap Prod.snd).Nodup := by
  have h := visit_record_ids (cutPlan A).out (firstRuntime (cutPlan A).out (padHeight A.side))
  obtain ⟨added,hEq,hOrder,_⟩ := h.issued
  change (runCut A).out.records = added ++ [] at hEq
  rw [hEq,List.append_nil]
  exact hOrder.imp (fun h => Nat.ne_of_gt h)

end ConvexLean.CutSchedule.OfflineTimeTree
