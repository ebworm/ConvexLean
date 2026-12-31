import ConvexLean.PolygonFunnelRayChildren

/-! One changed parent updates the blocker's angular child index in
logarithmic time. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open BalancedStatus (Balanced size rank insertAt eraseAt)
open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n}

private def rayChildBefore (P : Input n) (a v u : Fin n) : Bool :=
  decide (childRayKey P a u < childRayKey P a v)

private theorem rayChildBefore_prefix {a : Fin n} {tree : Tree n} (h : RayChildrenOrdered P a tree)
    (target : Fin n) : tree.lines.Pairwise fun u v =>
      rayChildBefore P a target v = true → rayChildBefore P a target u = true :=
  h.imp fun hOrder hPass => decide_eq_true (hOrder.trans (of_decide_eq_true hPass))

def insertRayChild (P : Input n) (a v : Fin n) (tree : Tree n) : Counted (Tree n) :=
  let index := rank (rayChildBefore P a v) 32 tree
  let result := insertAt P v tree index.out
  ⟨result.out,index.steps+result.steps+12⟩

def eraseRayChild (P : Input n) (a v : Fin n) (tree : Tree n) : Counted (Tree n) :=
  let index := rank (rayChildBefore P a v) 32 tree
  let result := eraseAt P tree index.out
  ⟨result.out,index.steps+result.steps+12⟩

theorem insertRayChild_verified {a v : Fin n} {tree : Tree n} (h : Balanced P tree)
    (hOrder : RayChildrenOrdered P a tree) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hNew : v ∉ tree.lines) (hV : v ≠ a)
    (hA : a ∉ tree.lines) :
    let result := insertRayChild P a v tree
    Balanced P result.out ∧ RayChildrenOrdered P a result.out ∧
      (∀ u, u ∈ result.out.lines ↔ u = v ∨ u ∈ tree.lines) ∧
      result.steps ≤ 640*(size tree).log2+404 := by
  let test := rayChildBefore P a v
  have hPrefix := rayChildBefore_prefix hOrder v
  have hRank := BalancedStatus.rank_spec h test 32 hPrefix
  have hLen : tree.lines.countP test ≤ tree.lines.length := List.countP_le_length
  have hIndex : (rank test 32 tree).out ≤ size tree := by rw [hRank,h.size_eq]; exact hLen
  obtain ⟨hOut,hLines,_,_⟩ := BalancedStatus.insertAt_spec (u := v) h _ hIndex
  have hNewLines : (insertRayChild P a v tree).out.lines = tree.lines.insertIdx (tree.lines.countP test) v := by
    change (insertAt P v tree (rank test 32 tree).out).out.lines = _
    rw [hLines,hRank]
  refine ⟨hOut,?_,?_,?_⟩
  · change (insertRayChild P a v tree).out.lines.Pairwise _
    rw [hNewLines]
    apply StatusEvents.ordered_insert_at_count test hOrder hPrefix (fun _ _ hLess => of_decide_eq_true hLess)
    intro u hu hAfter
    have hU : u ≠ a := fun he => hA (he ▸ hu)
    have hDistinct : childRayKey P a v ≠ childRayKey P a u := fun he =>
      hNew ((childRayKey_injective hGP hX a hV hU he).symm ▸ hu)
    exact lt_of_le_of_ne (le_of_not_gt fun he => hAfter (decide_eq_true he)) hDistinct
  · intro u
    rw [hNewLines,List.mem_insertIdx hLen]
  · have hScan := BalancedStatus.rank_steps_log h test 32
    have hEdit := BalancedStatus.insertAt_steps_log (u := v) h (rank test 32 tree).out
    change (rank test 32 tree).steps+(insertAt P v tree (rank test 32 tree).out).steps+12 ≤ _
    simp only [Nat.add_mul,Nat.mul_add] at hScan
    omega

theorem eraseRayChild_verified {a v : Fin n} {tree : Tree n} (h : Balanced P tree)
    (hOrder : RayChildrenOrdered P a tree) (hMember : v ∈ tree.lines) :
    let result := eraseRayChild P a v tree
    Balanced P result.out ∧ RayChildrenOrdered P a result.out ∧
      (∀ u, u ∈ result.out.lines ↔ u ≠ v ∧ u ∈ tree.lines) ∧
      result.steps ≤ 640*(size tree).log2+404 := by
  let test := rayChildBefore P a v
  obtain ⟨before,after,hSplit⟩ := List.append_of_mem hMember
  have hPartition := hOrder
  change tree.lines.Pairwise _ at hPartition
  rw [hSplit] at hPartition
  obtain ⟨hBefore,hRest,hAcross⟩ := List.pairwise_append.mp hPartition
  obtain ⟨hAfterV,hAfter⟩ := List.pairwise_cons.mp hRest
  have hFirst (u : Fin n) (hu : u ∈ before) : test u = true :=
    decide_eq_true (hAcross u hu v List.mem_cons_self)
  have hLast (u : Fin n) (hu : u ∈ after) : ¬ test u = true := fun ht =>
    (hAfterV u hu).not_ge (of_decide_eq_true ht).le
  have hSelf : test v = false := decide_eq_false (lt_irrefl _)
  have hRank : (rank test 32 tree).out = before.length := by
    rw [BalancedStatus.rank_spec h test 32 (rayChildBefore_prefix hOrder v),hSplit,List.countP_append,
      List.countP_cons,hSelf,List.countP_eq_length.mpr hFirst,List.countP_eq_zero.mpr hLast]
    simp
  have hIndex : (rank test 32 tree).out < size tree := by rw [hRank,h.size_eq,hSplit]; simp
  obtain ⟨hOut,hLines,_,_⟩ := BalancedStatus.eraseAt_spec h _ hIndex
  have hNewLines : (eraseRayChild P a v tree).out.lines = before ++ after := by
    change (eraseAt P tree (rank test 32 tree).out).out.lines = _
    rw [hLines,hRank,hSplit,List.eraseIdx_append_of_length_le le_rfl,Nat.sub_self]
    rfl
  refine ⟨hOut,?_,?_,?_⟩
  · change (eraseRayChild P a v tree).out.lines.Pairwise _
    rw [hNewLines,List.pairwise_append]
    exact ⟨hBefore,hAfter,fun u hu w hw => hAcross u hu w (List.mem_cons_of_mem _ hw)⟩
  · intro u
    rw [hNewLines,hSplit,List.mem_append,List.mem_append,List.mem_cons]
    constructor
    · rintro (hu | hu)
      · exact ⟨fun he => lt_irrefl _ (he ▸ hAcross u hu v List.mem_cons_self),Or.inl hu⟩
      · exact ⟨fun he => lt_irrefl _ (he ▸ hAfterV u hu),Or.inr (Or.inr hu)⟩
    · rintro ⟨hne,hu | hu | hu⟩
      · exact Or.inl hu
      · exact (hne hu).elim
      · exact Or.inr hu
  · have hScan := BalancedStatus.rank_steps_log h test 32
    have hEdit := BalancedStatus.eraseAt_steps_log h (rank test 32 tree).out
    change (rank test 32 tree).steps+(eraseAt P tree (rank test 32 tree).out).steps+12 ≤ _
    simp only [Nat.add_mul,Nat.mul_add] at hScan
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal
