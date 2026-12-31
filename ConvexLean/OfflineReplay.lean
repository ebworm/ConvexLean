import ConvexLean.OfflinePatch
import ConvexLean.OfflineTrace

/-! The offline DAG records a replacement at each write and the exact
    source set of every arrival. Earlier paths survive DAG extension. -/
namespace ConvexLean.CutSchedule.OfflineTimeTree

open QueryAggregates QueryAggregates.OfflineGaps
open QueryAggregates.SegmentQueries (Tree present slice)

inductive Replay (g : Store) : List (Option ℕ) → List (Operation × Option ℕ) → List (Option ℕ) → Prop
  | nil (xs) : Replay g xs [] xs
  | write {xs ys rest y i first a} : Output g a → Replay g (xs.set i (some a)) rest ys →
      Replay g xs ((.write y i first, some a) :: rest) ys
  | query {xs ys rest y lo hi a} : OptionalMatches g (present (slice xs lo hi)) a → Replay g xs rest ys →
      Replay g xs ((.query y lo hi, a) :: rest) ys

theorem Replay.extend {g g' : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) (he : Extends g g') (hf : Forward g') : Replay g' xs ops ys := by
  induction h with
  | nil => exact .nil _
  | write ho _ ih => exact .write ((he.output_old ho.1).mpr ho) ih
  | query hq _ ih => exact .query (hq.extend he hf) ih

theorem Replay.append {g : Store} {xs ys zs : List (Option ℕ)} {a b : List (Operation × Option ℕ)}
    (hA : Replay g xs a ys) (hB : Replay g ys b zs) : Replay g xs (a++b) zs := by
  induction hA with
  | nil => exact hB
  | write ho _ ih => exact .write ho (ih hB)
  | query hq _ ih => exact .query hq (ih hB)

theorem Replay.length_eq {g : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | write ho _ ih => simpa only [List.length_set] using ih
  | query hq _ ih => exact ih

theorem Replay.no_write {g : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) {i : ℕ} (hn : ∀ y first, Operation.write y i first ∉ ops.map Prod.fst) :
    xs[i]? = ys[i]? := by
  induction h with
  | nil => rfl
  | @write xs ys rest y key first a ho ht ih =>
    have he : key ≠ i := by
      intro he
      subst key
      exact hn y first (by simp)
    have h := ih (fun y first hm => hn y first (List.mem_cons_of_mem _ hm))
    simpa only [List.getElem?_set_ne he] using h
  | query hq _ ih => exact ih (fun y first hm => hn y first (List.mem_cons_of_mem _ hm))

theorem Replay.query_at {g : Store} {xs ys : List (Option ℕ)} {ops : List (Operation × Option ℕ)}
    (h : Replay g xs ops ys) {k y lo hi : ℕ} {a : Option ℕ}
    (hAt : ops[k]? = some (.query y lo hi, a)) :
    ∃ current, Replay g xs (ops.take k) current ∧ OptionalMatches g (present (slice current lo hi)) a := by
  induction h generalizing k with
  | nil => simp at hAt
  | write ho _ ih =>
    cases k with
    | zero => simp at hAt
    | succ k =>
      obtain ⟨current,hPrefix,hQuery⟩ := ih (k := k) hAt
      exact ⟨current,.write ho hPrefix,hQuery⟩
  | query hq _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, Operation.query.injEq] at hAt
      obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := hAt
      exact ⟨_,.nil _,hq⟩
    | succ k =>
      obtain ⟨current,hPrefix,hQuery⟩ := ih (k := k) hAt
      exact ⟨current,.query hq hPrefix,hQuery⟩

theorem Plan.write_key {h : ℕ} {tree : OfflineTimeTree.Tree} (hP : Plan h tree)
    {y x : ℕ} {first : Bool} (hm : Operation.write y x first ∈ tree.operations) : x / 2^h ∈ tree.keys := by
  induction hP with
  | leaf hOp =>
    have h : _ = some (Operation.write y x first) := Option.mem_toList.mp hm
    simp [Tree.keys, h, keysAt]
  | fork hL hR hSorted hSubL hSubR ihL ihR =>
    rcases List.mem_append.mp hm with hm | hm
    · simpa only [Tree.keys, Nat.div_div_eq_div_mul, ← Nat.pow_succ] using hSubL _ (ihL hm)
    · simpa only [Tree.keys, Nat.div_div_eq_div_mul, ← Nat.pow_succ] using hSubR _ (ihR hm)

structure ReplayResult (s : Runtime) (out : Runtime) (ops : List Operation)
    (h : ℕ) (old : List (Option ℕ)) : Prop where
  growth : Extends s.store out.store
  forward : Forward out.store
  content : ∃ updated, Contents out.store h 0 out.pieces updated ∧ UniqueOutputs updated ∧
    ∃ recorded, out.records = recorded.reverse ++ s.records ∧ recorded.map Prod.fst = ops ∧
      Replay out.store old recorded updated

theorem leaf_replay {s : Runtime} {op : Option Operation} {old : List (Option ℕ)}
    (hOp : WellOp op) (hF : Frame 0 s.pieces) (hK : keys s.pieces = keysAt op)
    (hg : Forward s.store) (hC : Contents s.store 0 0 s.pieces old) (hU : UniqueOutputs old) :
    ReplayResult s (runLeaf s op).out op.toList 0 old := by
  cases op with
  | none =>
    obtain ⟨a, h⟩ := frame_nil_keys hF hK
    cases s with
    | mk g ps rec =>
      change ps = [.gap a] at h
      subst ps
      exact ⟨Extends.refl _, hg, old, hC, hU, [], rfl, rfl, .nil _⟩
  | some op =>
    cases op with
    | write pos x first =>
      obtain ⟨a,t,post,he,hT,hP,hK⟩ := frame_cons_keys hF (i := x) (is := []) hK
      obtain ⟨v,rfl⟩ := frame_zero_block hT
      obtain ⟨b,rfl⟩ := frame_nil_keys hP hK
      cases s with
      | mk g ps rec =>
        change ps = [.gap a,.block x (.leaf v),.gap b] at he
        subst ps
        obtain ⟨hE,hF,hC,hU⟩ := installLeaf_contents hg hC hU
        have hOut := (matches_fresh_output g hg).outputs_valid g.size (by simp)
        change Output (installLeaf g x a b).out.1 g.size at hOut
        simp only [runLeaf]
        exact ⟨hE,hF,_,hC,hU,[(_,some g.size)],rfl,rfl,.write hOut (.nil _)⟩
    | query pos lo hi =>
      have hl : lo < hi := hOp
      have hle : lo ≤ hi-1 := by omega
      change keys s.pieces = squash [min lo (hi-1),max lo (hi-1)] at hK
      rw [min_eq_left hle, max_eq_right hle] at hK
      by_cases hSingle : lo = hi-1
      · have hK' : keys s.pieces = [lo] := by simpa [squash,hSingle] using hK
        obtain ⟨a,t,post,he,hT,hP,hK'⟩ := frame_cons_keys hF hK'
        obtain ⟨v,rfl⟩ := frame_zero_block hT
        obtain ⟨b,rfl⟩ := frame_nil_keys hP hK'
        have hHi : hi = lo+1 := by omega
        cases s with
        | mk g ps rec =>
          change ps = [.gap a,.block lo (.leaf v),.gap b] at he
          subst ps
          have hBefore := querySingle_contents hg hC
          have hPaths := hBefore.paths
          rw [← hHi] at hPaths
          simp only [runLeaf,true_and,ite_eq_left hHi]
          exact ⟨hBefore.growth,hBefore.forward,_,hC.extend hBefore.growth hBefore.forward,hU,
            [(_, (attachArrival g v).out.2)],rfl,rfl,.query hPaths (.nil _)⟩
      · have hK' : keys s.pieces = [lo,hi-1] := by simpa [squash,hSingle] using hK
        obtain ⟨a,t,post,he,hT,hP,hK'⟩ := frame_cons_keys hF hK'
        obtain ⟨v,rfl⟩ := frame_zero_block hT
        obtain ⟨mid,u,tail,hh,hU',hTail,hTailK⟩ := frame_cons_keys hP hK'
        obtain ⟨w,rfl⟩ := frame_zero_block hU'
        obtain ⟨b,rfl⟩ := frame_nil_keys hTail hTailK
        subst post
        have hHi : hi = hi-1+1 := by omega
        cases s with
        | mk g ps rec =>
          change ps = [.gap a,.block lo (.leaf v),.gap mid,.block (hi-1) (.leaf w),.gap b] at he
          subst ps
          have hBefore := queryEndpoints_contents hg hU hC
          have hPaths := hBefore.paths
          rw [← hHi] at hPaths
          simp only [runLeaf,true_and,ite_eq_left hHi]
          exact ⟨hBefore.growth,hBefore.forward,_,hC.extend hBefore.growth hBefore.forward,hU,
            [(_, (queryEndpoints g v mid w).out.2)],rfl,rfl,.query hPaths (.nil _)⟩

private theorem restore_logical {g g' : Store} {h : ℕ} {ps child : List Piece} {old current : List (Option ℕ)}
    (he : Extends g g') (hg : Forward g') (hOld : Contents g (h+1) 0 ps old)
    (hNew : Contents g' h 0 child current) (hUnique : UniqueOutputs current)
    (hLen : old.length = current.length)
    (hUn : ∀ v < old.length, v / 2^h ∉ keys child → old[v]? = current[v]?)
    (hSub : ∀ i ∈ keys child, i ∈ keys (split (fun _ => true) ps)) :
    let out := restore g' ps (blocks child)
    Extends g' out.out.store ∧ Forward out.out.store ∧ Contents out.out.store (h+1) 0 out.out.pieces current := by
  have hPatch := BlockPatch.of_contents hNew hLen (by simpa only [Nat.zero_add] using hUn)
  have hFrame := ReturnFrame.of_patch (hOld.extend he hg) hPatch (keys_eq_blocks child ▸ hSub)
  obtain ⟨he',hf,hContents,_⟩ := restore_contents hg hFrame hUnique
  exact ⟨he',hf,hContents⟩

theorem visit_replay {h : ℕ} {t : Tree} (hP : Plan h t) (s : Runtime) (old : List (Option ℕ))
    (hF : Frame h s.pieces) (hKeys : keys s.pieces = t.keys) (hg : Forward s.store)
    (hOld : Contents s.store h 0 s.pieces old) (hUnique : UniqueOutputs old) :
    ReplayResult s (visit t s).out t.operations h old := by
  induction hP generalizing s old with
  | leaf hs => exact leaf_replay hs hF hKeys hg hOld hUnique
  | @fork h k l r hl hr hSort hLKeys hRKeys ihL ihR =>
    let dl := refineListed s.store l.keys s.pieces
    let sl : Runtime := ⟨dl.out.1, dl.out.2, s.records⟩
    let l' := visit l sl
    let ul := restore l'.out.store s.pieces (blocks l'.out.pieces)
    let dr := refineListed ul.out.store r.keys ul.out.pieces
    let sr : Runtime := ⟨dr.out.1, dr.out.2, l'.out.records⟩
    let r' := visit r sr
    let ur := restore r'.out.store ul.out.pieces (blocks r'.out.pieces)
    have hK : keys s.pieces = k := hKeys
    have hLF : Frame h sl.pieces := refineListed_frame hF l.keys
    have hLK : keys sl.pieces = l.keys := working_keys hF (hK.symm ▸ hSort) hl.ordered
      (fun a ha => hK.symm ▸ hLKeys a ha)
    obtain ⟨hel,hgl,hcl⟩ := refineListed_contents hg hOld hUnique l.keys
    have hL := ihL sl old hLF hLK hgl hcl hUnique
    obtain ⟨afterL,hLC,hLU,obsL,hLRec,hLOps,hLReplay⟩ := hL.content
    obtain ⟨hLF', hLK', _⟩ := visit_trace hl sl hLF hLK
    have hLUn (j : ℕ) (_ : j < old.length) (hj : j / 2^h ∉ keys l'.out.pieces) : old[j]? = afterL[j]? := by
      apply hLReplay.no_write
      intro y first hm
      rw [hLOps] at hm
      exact hj (hLK'.symm ▸ hl.write_key hm)
    have hSubL : ∀ i ∈ keys l'.out.pieces, i ∈ keys (split (fun _ => true) s.pieces) := by
      rw [hLK']
      exact child_sublist hF l.keys (fun i hi => hK.symm ▸ hLKeys i hi)
    obtain ⟨heul,hgul,hcul⟩ := restore_logical (hel.trans hL.growth) hL.forward hOld hLC hLU
      hLReplay.length_eq hLUn hSubL
    have hULF := restore_frame hF hLF' l'.out.store
    have hULK : keys ul.out.pieces = k := (restore_keys _ _ _).trans hK
    have hRF : Frame h sr.pieces := refineListed_frame hULF r.keys
    have hRK : keys sr.pieces = r.keys := working_keys hULF (hULK.symm ▸ hSort) hr.ordered
      (fun a ha => hULK.symm ▸ hRKeys a ha)
    obtain ⟨her,hgr,hcr⟩ := refineListed_contents hgul hcul hLU r.keys
    have hR := ihR sr afterL hRF hRK hgr hcr hLU
    obtain ⟨afterR,hRC,hRU,obsR,hRRec,hROps,hRReplay⟩ := hR.content
    obtain ⟨_, hRK', _⟩ := visit_trace hr sr hRF hRK
    have hRUn (j : ℕ) (_ : j < afterL.length) (hj : j / 2^h ∉ keys r'.out.pieces) : afterL[j]? = afterR[j]? := by
      apply hRReplay.no_write
      intro y first hm
      rw [hROps] at hm
      exact hj (hRK'.symm ▸ hr.write_key hm)
    have hSubR : ∀ i ∈ keys r'.out.pieces, i ∈ keys (split (fun _ => true) ul.out.pieces) := by
      rw [hRK']
      exact child_sublist hULF r.keys (fun i hi => hULK.symm ▸ hRKeys i hi)
    obtain ⟨heur,hgur,hcur⟩ := restore_logical (her.trans hR.growth) hR.forward hcul hRC hRU
      hRReplay.length_eq hRUn hSubR
    have hEL : Extends s.store l'.out.store := hel.trans hL.growth
    have hER : Extends ul.out.store r'.out.store := her.trans hR.growth
    have hLeftToFinal : Extends l'.out.store ur.out.store := heul.trans (hER.trans heur)
    have hReplay := (hLReplay.extend hLeftToFinal hgur).append (hRReplay.extend heur hgur)
    refine ⟨hEL.trans hLeftToFinal, hgur, afterR, hcur, hRU, obsL ++ obsR, ?_, ?_, hReplay⟩
    · change r'.out.records = _
      change l'.out.records = _ at hLRec
      change r'.out.records = _ at hRRec
      rw [hRRec, hLRec, List.reverse_append, List.append_assoc]
    · simp only [List.map_append, Tree.operations, hLOps, hROps]

theorem firstRuntime_contents (tree : Tree) (H : ℕ) :
    Contents (firstRuntime tree H).store H 0 (firstRuntime tree H).pieces (List.replicate (2^H) none) := by
  by_cases he : tree.keys.isEmpty = true
  · have h := Contents.gap (g := #[]) (h := H) (base := 0) (a := none)
      (xs := List.replicate (2^H) none) (by simp [OptionalMatches, present]) (Contents.nil _)
    simpa only [firstRuntime, ite_eq_left he, List.append_nil] using h
  · have hCenter := Contents.block (g := #[]) (h := H) (base := 0) (i := 0) (t := CutSweep.emptyKeys H)
      (by simp) (emptyKeys_depth H) (CutSweep.emptyKeys_valid #[] H) (by simp [CutSweep.emptyKeys_contents])
      (Contents.gap (h := H) (base := 0+2^H) (a := none) (xs := []) rfl (Contents.nil _))
    have h := Contents.gap (h := H) (base := 0) (a := none) (xs := []) rfl hCenter
    simpa [firstRuntime, he, CutSweep.emptyKeys_contents] using h

theorem firstRuntime_replay {t : Tree} {H : ℕ} (hP : Plan H t)
    (hK : keys (firstRuntime t H).pieces = t.keys) :
    ReplayResult (firstRuntime t H) (visit t (firstRuntime t H)).out t.operations H (List.replicate (2^H) none) := by
  have hFor : Forward (firstRuntime t H).store := by
    rintro a b ⟨hm,_⟩
    simp [firstRuntime] at hm
  have hU : UniqueOutputs (List.replicate (2^H) none) := by simp [UniqueOutputs]
  exact visit_replay hP (firstRuntime t H) (List.replicate (2^H) none)
    (firstRuntime_frame t H) hK hFor (firstRuntime_contents t H) hU

theorem runCut_replay (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side) :
    let t := (cutPlan A).out
    let H := padHeight A.side
    ReplayResult (firstRuntime t H) (runCut A).out (program A).out H (List.replicate (2^H) none) := by
  intro t H
  obtain ⟨hP,hK⟩ := cutPlan_frame A hG
  have h := firstRuntime_replay hP hK
  rw [cutPlan_operations A] at h
  exact h

end ConvexLean.CutSchedule.OfflineTimeTree
