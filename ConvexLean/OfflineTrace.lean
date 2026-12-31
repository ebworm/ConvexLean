import ConvexLean.OfflineFrame
import ConvexLean.OfflineGrid

/-! The time tree and its key frames agree throughout the actual traversal.
    In particular, every nonidle leaf executes its scheduled operation. -/
namespace ConvexLean.CutSchedule.OfflineTimeTree

open QueryAggregates QueryAggregates.OfflineGaps

def WellOp : Option Operation → Prop
  | some (.query _ lo hi) => lo < hi
  | _ => True

inductive Plan : ℕ → Tree → Prop
  | leaf {op} : WellOp op → Plan 0 (.leaf op)
  | fork {h keys left right} : Plan h left → Plan h right → keys.Pairwise (· < ·) →
      (∀ x ∈ left.keys, x / 2 ∈ keys) → (∀ x ∈ right.keys, x / 2 ∈ keys) →
      Plan (h+1) (.fork keys left right)

theorem Plan.ordered {h : ℕ} {t : Tree} (hP : Plan h t) : t.keys.Pairwise (· < ·) := by
  cases hP with
  | leaf => exact keysAt_order _
  | fork _ _ hO _ _ => exact hO

theorem build_plan (atTime : ℕ → Option Operation) (base h : ℕ) (hOp : ∀ i, WellOp (atTime i)) :
    Plan h (build atTime base h).out := by
  induction h generalizing base with
  | zero => exact .leaf (hOp base)
  | succ h ih =>
    let t := (build atTime base (h+1)).out
    let l := (build atTime base h).out
    let r := (build atTime (base + 2 ^ h) h).out
    have hL : ∀ x ∈ l.keys, x / 2 ∈ t.keys := by
      intro x hx
      obtain ⟨i, hLo, hHi, k, hk, hDiv⟩ := (build_keys atTime base h x).mp hx
      apply (build_keys atTime base (h+1) _).mpr
      exact ⟨i, hLo, by rw [Nat.pow_succ]; omega, k, hk, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hDiv]⟩
    have hR : ∀ x ∈ r.keys, x / 2 ∈ t.keys := by
      intro x hx
      obtain ⟨i, hLo, hHi, k, hk, hDiv⟩ := (build_keys atTime (base + 2 ^ h) h x).mp hx
      apply (build_keys atTime base (h+1) _).mpr
      exact ⟨i, by omega, by rw [Nat.pow_succ]; omega, k, hk, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hDiv]⟩
    exact .fork (ih base) (ih (base+2^h)) (build_order atTime base (h+1)) hL hR

def Tree.operations : Tree → List Operation
  | .leaf op => op.toList
  | .fork _ l r => l.operations ++ r.operations

theorem frame_zero_block {p : SegmentQueries.Tree} (h : Depth 0 p) :
    ∃ a, p = .leaf a := by cases p with | leaf a => exact ⟨a,rfl⟩ | branch => exact False.elim h

theorem frame_nil_keys {ps : List Piece} (f : Frame 0 ps) (hk : keys ps = []) :
    ∃ a, ps = [.gap a] := by
  cases f with
  | empty a => exact ⟨a,rfl⟩
  | cons a i hT f => simp [keys] at hk

theorem frame_cons_keys {h : ℕ} {ps : List Piece} (f : Frame h ps) {i : ℕ} {is : List ℕ}
    (hk : keys ps = i :: is) : ∃ a t post, ps = .gap a :: .block i t :: post ∧
      Depth h t ∧ Frame h post ∧ keys post = is := by
  cases f with
  | empty a => simp [keys] at hk
  | @cons a j t post ht f =>
    simp only [keys, List.cons.injEq] at hk
    obtain ⟨rfl, he⟩ := hk
    exact ⟨a,t,post,rfl,ht,f,he⟩

theorem leaf_trace {s : Runtime} {op : Option Operation} (hOp : WellOp op)
    (hF : Frame 0 s.pieces) (hKeys : keys s.pieces = keysAt op) :
    let out := (runLeaf s op).out
    Frame 0 out.pieces ∧ keys out.pieces = keys s.pieces ∧
      out.records.map Prod.fst = op.toList ++ s.records.map Prod.fst := by
  cases op with
  | none =>
    obtain ⟨a, he⟩ := frame_nil_keys hF hKeys
    cases s with
    | mk g ps rec =>
      change ps = [.gap a] at he
      subst ps
      exact ⟨.empty a, rfl, rfl⟩
  | some op =>
    cases op with
    | write pos x first =>
      obtain ⟨a, t, post, he, hT, hP, hK⟩ := frame_cons_keys hF (i := x) (is := []) hKeys
      obtain ⟨old,rfl⟩ := frame_zero_block hT
      obtain ⟨b,rfl⟩ := frame_nil_keys hP hK
      cases s with
      | mk g ps rec =>
        change ps = [.gap a, .block x (.leaf old), .gap b] at he
        subst ps
        simpa [runLeaf, installLeaf, keys] using
          (Frame.cons (h := 0) a x (t := .leaf (some g.size)) trivial (Frame.empty b))
    | query pos lo hi =>
      have hl : lo < hi := hOp
      have hle : lo ≤ hi - 1 := by omega
      change keys s.pieces = squash [min lo (hi-1),max lo (hi-1)] at hKeys
      rw [min_eq_left hle, max_eq_right hle] at hKeys
      by_cases hs : lo = hi - 1
      · have hK' : keys s.pieces = [lo] := by simpa [squash, hs] using hKeys
        obtain ⟨a, t, post, he, hT, hP, hK⟩ := frame_cons_keys hF hK'
        obtain ⟨v,rfl⟩ := frame_zero_block hT
        obtain ⟨b,rfl⟩ := frame_nil_keys hP hK
        have hh : hi = lo + 1 := by omega
        cases s with
        | mk g ps rec =>
          change ps = [.gap a, .block lo (.leaf v), .gap b] at he
          subst ps
          simp only [runLeaf, true_and, ite_eq_left hh]
          exact ⟨.cons (h := 0) a lo (t := .leaf v) trivial (.empty b), rfl, rfl⟩
      · have hK' : keys s.pieces = [lo, hi-1] := by simpa [squash, hs] using hKeys
        obtain ⟨a, t, post, he, hT, hP, hK⟩ := frame_cons_keys hF hK'
        obtain ⟨v,rfl⟩ := frame_zero_block hT
        obtain ⟨m, u, rest, hE, hU, hR, hRK⟩ := frame_cons_keys hP hK
        obtain ⟨w,rfl⟩ := frame_zero_block hU
        obtain ⟨b,rfl⟩ := frame_nil_keys hR hRK
        subst post
        have hh : hi = hi - 1 + 1 := by omega
        cases s with
        | mk g ps rec =>
          change ps = [.gap a, .block lo (.leaf v), .gap m, .block (hi-1) (.leaf w), .gap b] at he
          subst ps
          simp only [runLeaf, true_and, ite_eq_left hh]
          exact ⟨.cons (h := 0) a lo (t := .leaf v) trivial
            (.cons m (hi-1) (t := .leaf w) trivial (.empty b)), rfl, rfl⟩

theorem child_sublist {h : ℕ} {ps : List Piece} (f : Frame (h+1) ps) (wanted : List ℕ)
    (hP : ∀ k ∈ wanted, k / 2 ∈ keys ps) : ∀ k ∈ wanted, k ∈ keys (split (fun _ => true) ps) := by
  intro k hk
  rw [split_keys_frame f, List.mem_flatMap]
  refine ⟨k / 2, hP k hk, ?_⟩
  have hEq := Nat.mod_add_div k 2
  have hBound := Nat.mod_lt k (by decide : 0 < (2 : ℕ))
  simp only [List.mem_cons, List.mem_singleton]
  omega

theorem working_keys {h : ℕ} {ps : List Piece} {g : Store} (f : Frame (h+1) ps) {wanted : List ℕ}
    (hk : (keys ps).Pairwise (· < ·)) (hw : wanted.Pairwise (· < ·))
    (hP : ∀ k ∈ wanted, k / 2 ∈ keys ps) : keys (refineListed g wanted ps).out.2 = wanted := by
  unfold refineListed
  rw [coalesce_keys]
  exact (restrict_keys (split_keys_frame_order f hk) hw (child_sublist f wanted hP)).1

theorem visit_trace {h : ℕ} {t : Tree} (hP : Plan h t) (s : Runtime)
    (hF : Frame h s.pieces) (hKeys : keys s.pieces = t.keys) :
    let out := (visit t s).out
    Frame h out.pieces ∧ keys out.pieces = t.keys ∧
      out.records.map Prod.fst = t.operations.reverse ++ s.records.map Prod.fst := by
  induction hP generalizing s with
  | leaf hOp =>
    obtain ⟨hf, hk, hTrace⟩ := leaf_trace hOp hF hKeys
    refine ⟨hf, hk.trans hKeys, ?_⟩
    cases ‹Option Operation› <;> simpa [Tree.operations, visit] using hTrace
  | @fork h k l r hl hr hSort hLKeys hRKeys ihL ihR =>
    let dl := refineListed s.store l.keys s.pieces
    let l' := visit l ⟨dl.out.1, dl.out.2, s.records⟩
    let ul := restore l'.out.store s.pieces (blocks l'.out.pieces)
    let dr := refineListed ul.out.store r.keys ul.out.pieces
    let r' := visit r ⟨dr.out.1, dr.out.2, l'.out.records⟩
    let ur := restore r'.out.store ul.out.pieces (blocks r'.out.pieces)
    have hK : keys s.pieces = k := hKeys
    have hDL := refineListed_frame (g := s.store) hF l.keys
    have hDK : keys dl.out.2 = l.keys := working_keys hF (hK.symm ▸ hSort) hl.ordered
      (fun a ha => hK.symm ▸ hLKeys a ha)
    obtain ⟨hLF, _, hLT⟩ := ihL ⟨dl.out.1, dl.out.2, s.records⟩ hDL hDK
    have hUL : Frame (h+1) ul.out.pieces := restore_frame hF hLF l'.out.store
    have hUK : keys ul.out.pieces = k := (restore_keys _ _ _).trans hK
    have hDR := refineListed_frame (g := ul.out.store) hUL r.keys
    have hDK' : keys dr.out.2 = r.keys := working_keys hUL (hUK.symm ▸ hSort) hr.ordered
      (fun a ha => hUK.symm ▸ hRKeys a ha)
    obtain ⟨hRF, _, hRT⟩ := ihR ⟨dr.out.1, dr.out.2, l'.out.records⟩ hDR hDK'
    refine ⟨restore_frame hUL hRF r'.out.store, (restore_keys _ _ _).trans hUK, ?_⟩
    change r'.out.records.map Prod.fst = (l.operations ++ r.operations).reverse ++ s.records.map Prod.fst
    change l'.out.records.map Prod.fst = _ at hLT
    change r'.out.records.map Prod.fst = _ at hRT
    rw [hRT, hLT, List.reverse_append, List.append_assoc]

theorem emptyKeys_depth (h : ℕ) : Depth h (CutSweep.emptyKeys h) := by
  induction h with
  | zero => trivial
  | succ h ih => exact ⟨rfl, ih, ih⟩

theorem firstRuntime_frame (t : Tree) (H : ℕ) : Frame H (firstRuntime t H).pieces := by
  by_cases he : t.keys.isEmpty = true
  · simpa [firstRuntime, he] using Frame.empty (h := H) none
  · simpa [firstRuntime, he] using Frame.cons none 0 (emptyKeys_depth H) (Frame.empty none)

theorem build_operations (atTime : ℕ → Option Operation) (base h : ℕ) :
    (build atTime base h).out.operations = (List.range' base (2 ^ h)).filterMap atTime := by
  induction h generalizing base with
  | zero => cases hA : atTime base <;> simp [build, Tree.operations, hA]
  | succ h ih => simp only [build, Tree.operations, ih, ← List.filterMap_append, List.range'_append_1,
      Nat.pow_succ, Nat.mul_two]

private theorem filterMap_getElem_take (xs : List α) (n : ℕ) :
    ((List.range n).filterMap (fun i => xs[i]?)) = xs.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.filterMap_cons, List.filterMap_nil]
    by_cases h : n < xs.length
    · rw [List.getElem?_eq_getElem h, List.take_succ_eq_append_getElem h]
    · rw [List.getElem?_eq_none (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      simp

theorem cutPlan_operations (A : Arrays) : (cutPlan A).out.operations = (program A).out := by
  have hLimit := (program_length_le A).trans (padHeight_fits A.side)
  unfold cutPlan
  rw [build_operations, ← List.range_eq_range']
  simpa [List.take_of_length_le hLimit] using filterMap_getElem_take (program A).out (2 ^ padHeight A.side)

theorem operation_well {A : Arrays} {op : Operation} (ho : op ∈ (program A).out) : WellOp (some op) := by
  cases op with
  | write => trivial
  | query y lo hi =>
    obtain ⟨last, _, hRow⟩ := row_query_iff.mp ((program_mem A).mp ho).2
    obtain ⟨_, _, he, hlt, _⟩ := partition_nonempty y (last+1) _ hRow
    cases he
    exact hlt

theorem program_mark_bound {A : Arrays} (hG : ∀ y x, A.g y = some x → x < A.side)
    {op : Operation} (ho : op ∈ (program A).out) {key : ℕ} (hk : key ∈ keysAt (some op)) : key < A.side := by
  cases op with
  | write y x first =>
    have hmem := (program_mem A).mp ho
    have hor : x ∈ keysOf (if first then .initial else .change) (eventsAt A y) := by
      cases first
      · exact row_change_iff.mp hmem.2
      · exact row_initial_iff.mp hmem.2
    obtain ⟨e, he, _, hKey⟩ := keysOf_mem.mp hor
    have hK := (raw_bounded (raw_mem.mpr ((eventsAt_mem hmem.1).mp he).1)).2
    have hX : key = x := by simpa [keysAt] using hk
    omega
  | query y lo hi =>
    obtain ⟨last, hg, hRow⟩ := row_query_iff.mp ((program_mem A).mp ho).2
    obtain ⟨l,r,he,hlt,hH⟩ := partition_nonempty y (last+1) _ hRow
    cases he
    have hG' := hG y last hg
    have hLe : lo ≤ hi - 1 := by omega
    simp [keysAt, squash_mem, min_eq_left hLe, max_eq_right hLe] at hk
    rcases hk with rfl | rfl <;> omega

theorem cutPlan_frame (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side) :
    Plan (padHeight A.side) (cutPlan A).out ∧
      keys (firstRuntime (cutPlan A).out (padHeight A.side)).pieces = (cutPlan A).out.keys := by
  let H := padHeight A.side
  let ops := (program A).out.toArray
  let t := (cutPlan A).out
  have hOp (i : ℕ) : WellOp ops[i]? := by
    cases he : ops[i]? with
    | none => trivial
    | some op =>
      have hi : i < ops.size := by
        by_contra hn
        have he' : ops[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt hn)
        rw [he'] at he
        contradiction
      apply operation_well (A := A)
      rw [Array.getElem?_eq_getElem hi] at he
      have ha : i < (program A).out.length := by simpa [ops] using hi
      have hEq : (program A).out[i]'ha = op := by simpa [ops] using Option.some.inj he
      exact hEq ▸ List.getElem_mem ha
  have hPlan : Plan H t := build_plan (fun i => ops[i]?) 0 H hOp
  have hKey₀ : ∀ j ∈ t.keys, j = 0 := by
    intro j hj
    obtain ⟨i, _, hi, key, hk, hDiv⟩ := (build_keys (fun i => ops[i]?) 0 H j).mp hj
    simp only [Nat.zero_add] at hk
    cases he : ops[i]? with
    | none => simp [he, keysAt] at hk
    | some op =>
      have hk' : key ∈ keysAt (some op) := by simpa only [he] using hk
      have hi' : i < ops.size := by
        by_contra hn
        have he' : ops[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt hn)
        rw [he'] at he
        contradiction
      rw [Array.getElem?_eq_getElem hi'] at he
      have ha : i < (program A).out.length := by simpa [ops] using hi'
      have hEq : (program A).out[i]'ha = op := by simpa [ops] using Option.some.inj he
      have hKey := program_mark_bound hG (hEq ▸ List.getElem_mem ha) hk'
      have hSize : A.side ≤ 2 ^ H := (show A.side ≤ 6 * A.side by omega).trans (padHeight_fits A.side)
      exact hDiv.symm.trans (Nat.div_eq_of_lt (hKey.trans_le hSize))
  have hStart : keys (firstRuntime t H).pieces = t.keys := by
    cases hList : t.keys with
    | nil => simp [firstRuntime, hList, keys]
    | cons a as =>
      have ha : a = 0 := hKey₀ a (hList.symm ▸ List.mem_cons_self)
      have hEmpty : as = [] := by
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb : b = 0 := hKey₀ b (hList.symm ▸ (by simp))
          have ho := hPlan.ordered
          rw [hList] at ho
          exact (((List.pairwise_cons.mp ho).1 b (by simp)).ne (ha.trans hb.symm)).elim
      simp [firstRuntime, hList, ha, hEmpty, keys]
  exact ⟨hPlan, hStart⟩

theorem runCut_trace (A : Arrays) (hG : ∀ y x, A.g y = some x → x < A.side) :
    (runCut A).out.records.reverse.map Prod.fst = (program A).out := by
  let H := padHeight A.side
  let t := (cutPlan A).out
  obtain ⟨hPlan, hStart⟩ := cutPlan_frame A hG
  obtain ⟨_, _, hVisit⟩ := visit_trace hPlan (firstRuntime t H) (firstRuntime_frame t H) hStart
  change (visit t (firstRuntime t H)).out.records.map Prod.fst = t.operations.reverse ++ [] at hVisit
  simp only [List.append_nil] at hVisit
  change (visit t (firstRuntime t H)).out.records.reverse.map Prod.fst = (program A).out
  rw [List.map_reverse, hVisit, List.reverse_reverse, ← cutPlan_operations A]

end ConvexLean.CutSchedule.OfflineTimeTree
