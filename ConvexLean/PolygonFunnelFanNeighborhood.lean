import ConvexLean.PolygonFunnelFanNeighborsEdit
import ConvexLean.PolygonFunnelSideStep

/-! A fan edit exposes the list split around the changed ray. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n}

private theorem insertIdx_split {α : Type*} (v : α) (xs : List α) (i : ℕ) (hi : i ≤ xs.length) :
    ∃ before after, xs = before++after ∧ i = before.length ∧ xs.insertIdx i v = before++v::after := by
  induction i generalizing xs with
  | zero => exact ⟨[],xs,rfl,rfl,rfl⟩
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons a xs =>
      obtain ⟨before,after,hList,hLength,hInsert⟩ := ih xs (Nat.le_of_succ_le_succ hi)
      exact ⟨a::before,after,congrArg (a::·) hList,congrArg Nat.succ hLength,congrArg (a::·) hInsert⟩

private theorem eraseIdx_split {α : Type*} {v : α} (xs : List α) (i : ℕ) (hi : xs[i]? = some v) :
    ∃ before after, xs = before++v::after ∧ i = before.length ∧ xs.eraseIdx i = before++after := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => cases hi
    | cons a xs =>
      have he : a = v := Option.some.inj hi
      subst a
      exact ⟨[],xs,rfl,rfl,rfl⟩
  | succ i ih =>
    cases xs with
    | nil => cases hi
    | cons a xs =>
      obtain ⟨before,after,hList,hLength,hErase⟩ := ih xs hi
      exact ⟨a::before,after,congrArg (a::·) hList,congrArg Nat.succ hLength,congrArg (a::·) hErase⟩

private theorem get_before_split {α : Type*} (before after : List α) :
    (if before.length = 0 then none else (before++after)[before.length-1]?) = before.getLast? := by
  cases before using List.reverseRecOn with
  | nil => rfl
  | append_singleton before last =>
    simp only [List.length_append,List.length_singleton,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,
      Nat.add_sub_cancel,List.getLast?_concat,List.append_assoc,List.singleton_append]
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl

structure FanEdit.Neighborhood (v : Fin n) (insert : Bool) (old : List (Fin n)) (result : FanEdit n) : Prop where
  split : ∃ before after, v ∉ before ∧ v ∉ after ∧ before.Nodup ∧
    old = (if insert then before++after else before++v::after) ∧
    result.tree.lines = (if insert then before++v::after else before++after) ∧
    result.previous = before.getLast? ∧ result.next = after.head?

theorem editVisibleFan_neighborhood {tree : MeetingTree.Tree n} {v : Fin n} (insert : Bool) (test : Fin n → Bool)
    (key : Fin n → ℕ ×ₗ ℝ) (h : BalancedStatus.Balanced P tree) (hOrder : tree.lines.Pairwise fun u w => key u < key w)
    (hTest : ∀ u ∈ tree.lines, test u = true ↔ key u < key v)
    (hMember : if insert then v ∉ tree.lines else v ∈ tree.lines) :
    (editVisibleFan P tree v insert test).out.Neighborhood v insert tree.lines := by
  let index := tree.lines.countP test
  let result := (editVisibleFan P tree v insert test).out
  obtain ⟨_,hLines,hPrev,hNext,_⟩ := editVisibleFan_verified insert test key h hOrder hTest hMember
  have hDistinct : tree.lines.Nodup := List.nodup_iff_pairwise_ne.mpr
    (hOrder.imp (fun hLess => fun he => lt_irrefl _ (he ▸ hLess)))
  cases insert
  · have hV : tree.lines[index]? = some v := by
      have hPassing : tree.lines.Pairwise fun u w => test w = true → test u = true := by
        apply List.Pairwise.imp_of_mem _ hOrder
        intro u w hu hw hLess hPass
        exact (hTest u hu).mpr (hLess.trans ((hTest w hw).mp hPass))
      change tree.lines[tree.lines.countP test]? = some v
      rw [← BalancedStatus.rank_spec h test 64 hPassing]
      exact (visibleFan_rank_of_member h hOrder hMember hTest).2
    obtain ⟨before,after,hSplit,hLength,hErase⟩ := eraseIdx_split tree.lines index hV
    have hNodup := List.nodup_append.mp (hSplit ▸ hDistinct)
    have hBefore : v ∉ before := fun he => hNodup.2.2 v he v List.mem_cons_self rfl
    have hAfter : v ∉ after := (List.nodup_cons.mp hNodup.2.1).1
    refine ⟨before,after,hBefore,hAfter,hNodup.1,hSplit,?_,?_,?_⟩
    · exact hLines.trans hErase
    · rw [show result.previous = (if index = 0 then none else tree.lines[index-1]?) from hPrev,hLength,hSplit]
      exact get_before_split before (v::after)
    · rw [show result.next = tree.lines[index+1]? from hNext,hLength,hSplit,List.getElem?_append_right (by omega)]
      simp only [show before.length+1-before.length = 1 by omega,List.getElem?_cons_succ]
      cases after <;> rfl
  · obtain ⟨before,after,hSplit,hLength,hInsert⟩ := insertIdx_split v tree.lines index List.countP_le_length
    have hNodup := List.nodup_append.mp (hSplit ▸ hDistinct)
    have hFresh : v ∉ before ++ after := by rwa [← hSplit]
    refine ⟨before,after,fun he => hFresh (List.mem_append_left _ he),fun he => hFresh (List.mem_append_right _ he),
      hNodup.1,hSplit,?_,?_,?_⟩
    · exact hLines.trans hInsert
    · rw [show result.previous = (if index = 0 then none else tree.lines[index-1]?) from hPrev,hLength,hSplit]
      exact get_before_split before after
    · rw [show result.next = tree.lines[index]? from hNext,hLength,hSplit,List.getElem?_append_right le_rfl,Nat.sub_self]
      cases after <;> rfl

theorem FanEdit.Neighborhood.membership {before : List (Fin n)} {eventTarget : Fin n} {insert : Bool}
    {fan : FanEdit n} (h : fan.Neighborhood eventTarget insert before) (u : Fin n) :
    u ∈ fan.tree.lines ↔ if u = eventTarget then insert = true else u ∈ before := by
  obtain ⟨left,right,hFirst,hLast,_,hBefore,hAfter,_,_⟩ := h.split
  by_cases he : u = eventTarget
  · subst u
    cases insert <;> simp [hAfter,hFirst,hLast]
  · cases insert <;> simp [hBefore,hAfter,he]

theorem visibleSuccessor_none_of_not_mem {u : Fin n} {rays : List (Fin n)} (h : u ∉ rays) :
    visibleSuccessor u rays = none := by
  induction rays with
  | nil => rfl
  | cons a tail ih =>
    have hNe : u ≠ a := fun he => h (he.symm ▸ List.mem_cons_self)
    simpa [visibleSuccessor,hNe] using ih (fun he => h (List.mem_cons_of_mem _ he))

private theorem visibleSuccessor_mem {u v : Fin n} {rays : List (Fin n)}
    (h : visibleSuccessor u rays = some v) : v ∈ rays := by
  induction rays with
  | nil => cases h
  | cons a tail ih =>
    by_cases he : u = a
    · rw [visibleSuccessor,ite_eq_left he] at h
      exact List.mem_cons_of_mem _ (List.mem_of_head? h)
    · rw [visibleSuccessor,ite_eq_right he] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem FanEdit.Neighborhood.nodup {before : List (Fin n)} {target : Fin n} {insert : Bool} {fan : FanEdit n}
    (h : fan.Neighborhood target insert before) (hOld : before.Nodup) : fan.tree.lines.Nodup := by
  obtain ⟨left,right,hLeft,hRight,_,hBefore,hAfter,_,_⟩ := h.split
  cases insert
  · have hSplitNodup : (left++target::right).Nodup := by simpa [hBefore] using hOld
    obtain ⟨hFirst,hSecond,hDisjoint⟩ := List.nodup_append.mp hSplitNodup
    rw [show fan.tree.lines = left++right from hAfter]
    exact List.nodup_append.mpr ⟨hFirst,(List.nodup_cons.mp hSecond).2,fun u hu v hv =>
      hDisjoint u hu v (List.mem_cons_of_mem _ hv)⟩
  · have hSplitNodup : (left++right).Nodup := by simpa [hBefore] using hOld
    obtain ⟨hFirst,hSecond,hDisjoint⟩ := List.nodup_append.mp hSplitNodup
    rw [show fan.tree.lines = left++target::right from hAfter]
    refine List.nodup_append.mpr ⟨hFirst,List.nodup_cons.mpr ⟨hRight,hSecond⟩,?_⟩
    intro u hu v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact fun he => hLeft (he ▸ hu)
    · exact hDisjoint u hu v hv

theorem FanEdit.Neighborhood.successor {before : List (Fin n)} {eventTarget : Fin n} {insert : Bool}
    {fan : FanEdit n} (h : fan.Neighborhood eventTarget insert before) (u : Fin n) :
    visibleSuccessor u fan.tree.lines =
      if u = eventTarget then (if insert then fan.next else none)
      else if fan.previous = some u then (if insert then some eventTarget else fan.next)
      else visibleSuccessor u before := by
  obtain ⟨left,right,hFirst,hLast,hDistinct,hBefore,hAfter,hPrev,hNext⟩ := h.split
  cases insert
  · by_cases he : u = eventTarget
    · subst u
      simp [hAfter,hFirst,visibleSuccessor_append,visibleSuccessor_none_of_not_mem hLast]
    · simpa [he,hAfter,hBefore,hPrev,hNext] using
        (visibleSuccessor_after_erase (after := right) hDistinct hFirst he)
  · simpa [hAfter,hBefore,hPrev,hNext] using
      (visibleSuccessor_after_insert (after := right) hDistinct hFirst u)

theorem FanEdit.Neighborhood.erased_previous_successor {before : List (Fin n)} {target u : Fin n} {fan : FanEdit n}
    (h : fan.Neighborhood target false before) (hNe : u ≠ target) :
    fan.previous = some u ↔ visibleSuccessor u before = some target := by
  obtain ⟨left,right,hLeft,hRight,hNodup,hBefore,_,hPrevious,_⟩ := h.split
  change before = left++target::right at hBefore
  rw [hBefore,hPrevious,visibleSuccessor_after_insert hNodup hLeft,ite_eq_right hNe]
  constructor
  · intro hp
    rw [ite_eq_left hp]
  · intro hs
    by_contra hp
    rw [ite_eq_right hp] at hs
    have hAbsent : target ∉ left++right := fun h => (List.mem_append.mp h).elim hLeft hRight
    exact hAbsent (visibleSuccessor_mem hs)

theorem FanEdit.Neighborhood.erase_preserves_distinct_neighbor {before : List (Fin n)} {target u v : Fin n}
    {fan : FanEdit n} (h : fan.Neighborhood target false before) (hU : u ≠ target) (hV : v ≠ target)
    (hNext : visibleSuccessor u before = some v) : visibleSuccessor u fan.tree.lines = some v := by
  have hPrev : fan.previous ≠ some u := by
    intro he
    exact hV (Option.some.inj (hNext.symm.trans ((h.erased_previous_successor hU).mp he)))
  simpa only [h.successor u,ite_eq_right hU,ite_eq_right hPrev] using hNext

theorem FanEdit.Neighborhood.erased_sublist {before : List (Fin n)} {target : Fin n} {fan : FanEdit n}
    (h : fan.Neighborhood target false before) : fan.tree.lines.Sublist before := by
  obtain ⟨left,right,_,_,_,hBefore,hAfter,_,_⟩ := h.split
  change before = left++target::right at hBefore
  change fan.tree.lines = left++right at hAfter
  rw [hBefore,hAfter]
  exact (List.Sublist.refl left).append ((List.Sublist.refl right).cons target)

theorem editVisibleFan_ordered {tree : MeetingTree.Tree n} {v : Fin n} (insert : Bool) (test : Fin n → Bool)
    (key : Fin n → ℕ ×ₗ ℝ) (h : BalancedStatus.Balanced P tree) (hOrder : tree.lines.Pairwise fun u w => key u < key w)
    (hTest : ∀ u ∈ tree.lines, test u = true ↔ key u < key v)
    (hMember : if insert then v ∉ tree.lines else v ∈ tree.lines)
    (hStrict : insert = true → ∀ u ∈ tree.lines, u ≠ v → key u ≠ key v) :
    (editVisibleFan P tree v insert test).out.tree.lines.Pairwise fun u w => key u < key w := by
  cases insert
  · exact hOrder.sublist (editVisibleFan_neighborhood false test key h hOrder hTest hMember).erased_sublist
  · obtain ⟨_,hShape,_,_,_⟩ := editVisibleFan_verified true test key h hOrder hTest hMember
    rw [show (editVisibleFan P tree v true test).out.tree.lines = tree.lines.insertIdx (tree.lines.countP test) v from hShape]
    have hPrefix : tree.lines.Pairwise fun u w => test w = true → test u = true := by
      apply List.Pairwise.imp_of_mem _ hOrder
      intro u w hu hw hLess hPass
      exact (hTest u hu).mpr (hLess.trans ((hTest w hw).mp hPass))
    apply StatusEvents.ordered_insert_at_count test hOrder hPrefix (fun u hu ht => (hTest u hu).mp ht)
    intro u hu hLimit
    exact lt_of_le_of_ne (le_of_not_gt fun he => hLimit ((hTest u hu).mpr he))
      (hStrict rfl u hu (fun he => hMember (he ▸ hu))).symm

end

end ConvexLean.PolygonVisibility.ParentJournal
