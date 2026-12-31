import ConvexLean.PolygonFunnelSequence

/-! Logarithmic pivot search and persistent child chains for the funnel. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open BalancedStatus (Balanced size)
open Cost (Counted)
open MeetingTree (Tree join)

noncomputable section

variable {n : ℕ}

/-- Locate the pivot between the passing and failing adjacent tests by inspecting one
cached boundary pair per level. The result is the rank of the pivot vertex. -/
def pivotRank (test : Fin n × Fin n → Bool) (charge : ℕ) : Tree n → Counted ℕ
  | .nil => ⟨0,8⟩
  | .leaf _ => ⟨0,8⟩
  | .branch a b _ =>
    match a.root.last,b.root.first with
    | some u,some v =>
      if test (u,v) then
        let rest := pivotRank test charge b
        ⟨size a + rest.out,rest.steps + (charge + 48)⟩
      else
        let rest := pivotRank test charge a
        ⟨rest.out,rest.steps + (charge + 48)⟩
    | _,_ => ⟨0,8⟩

private theorem lines_ne_nil_of_pos {P : Input n} {t : Tree n} (h : Balanced P t)
    (hPos : 0 < BalancedStatus.height t) : t.lines ≠ [] := by
  induction h with
  | nil => simp at hPos
  | leaf u => simp [MeetingTree.Tree.lines]
  | @join a b ha hb hPosA hPosB _ _ ihA ihB =>
    simp [ihA hPosA,ihB hPosB]

theorem pivotRank_correct {P : Input n} {t : Tree n} (h : Balanced P t)
    (test : Fin n × Fin n → Bool) (charge : ℕ)
    (hPrefix : (MeetingTree.neighbors t.lines).Pairwise fun x y => test y = true → test x = true) :
    (pivotRank test charge t).out = (MeetingTree.neighbors t.lines).countP test := by
  induction h with
  | nil => rfl
  | leaf u => rfl
  | @join a b ha hb hPosA hPosB _ _ ihA ihB =>
    have hA := lines_ne_nil_of_pos ha hPosA
    have hB := lines_ne_nil_of_pos hb hPosB
    let u := a.lines.getLast hA
    let v := b.lines.head hB
    have hLast : a.lines.getLast? = some u := List.getLast?_eq_some_getLast _
    have hFirst : b.lines.head? = some v := List.head?_eq_some_head _
    have hLastCache := (MeetingTree.root_spec ha.valid).2.1.trans hLast
    have hFirstCache := (MeetingTree.root_spec hb.valid).1.trans hFirst
    have hEdges : MeetingTree.neighbors (join P a b).lines =
        MeetingTree.neighbors a.lines ++ (u,v) :: MeetingTree.neighbors b.lines :=
      MeetingTree.neighbors_append_boundary hLast hFirst
    rw [hEdges] at hPrefix ⊢
    obtain ⟨hLeft,hCons,hCross⟩ := List.pairwise_append.mp hPrefix
    obtain ⟨hBoundary,hRight⟩ := List.pairwise_cons.mp hCons
    change (pivotRank test charge (.branch a b (MeetingTree.combine P a.root b.root))).out = _
    by_cases hTest : test (u,v) = true
    · have hCount := List.countP_eq_length.mpr (fun e he => hCross e he (u,v) (by simp) hTest)
      have hLen : 0 < a.lines.length := List.length_pos_iff.mpr hA
      simp only [pivotRank,hLastCache,hFirstCache,hTest,ite_true,List.countP_append,hCount,
        List.countP_cons,ihB hRight,MeetingTree.neighbors_length,ha.size_eq]
      omega
    · have hCount := List.countP_eq_zero.mpr (fun e he hTrue => hTest (hBoundary e he hTrue))
      simp [pivotRank,hLastCache,hFirstCache,hTest,List.countP_append,hCount,ihA hLeft]

theorem pivotRank_steps {P : Input n} {t : Tree n} (h : Balanced P t)
    (test : Fin n × Fin n → Bool) (charge : ℕ) :
    (pivotRank test charge t).steps ≤ (charge+48) * BalancedStatus.height t + 8 := by
  induction h with
  | nil => simp [pivotRank]
  | leaf u => simp [pivotRank]
  | @join a b ha hb _ _ _ _ ihA ihB =>
    have hA := Nat.mul_le_mul_left (charge+48)
      (le_max_left (BalancedStatus.height a) (BalancedStatus.height b))
    have hB := Nat.mul_le_mul_left (charge+48)
      (le_max_right (BalancedStatus.height a) (BalancedStatus.height b))
    change (pivotRank test charge (.branch a b (MeetingTree.combine P a.root b.root))).steps ≤
      (charge+48) * (max (BalancedStatus.height a) (BalancedStatus.height b)+1) + 8
    cases hLast : a.root.last with
    | none => simp only [pivotRank,hLast,Nat.mul_succ]; omega
    | some u =>
      cases hFirst : b.root.first with
      | none => simp only [pivotRank,hLast,hFirst,Nat.mul_succ]; omega
      | some v => cases ht : test (u,v) <;>
          simp only [pivotRank,hLast,hFirst,ht,Bool.false_eq_true,ite_false,ite_true,Nat.mul_succ] <;> omega

theorem pivotRank_steps_log {P : Input n} {t : Tree n} (h : Balanced P t)
    (test : Fin n × Fin n → Bool) (charge : ℕ) :
    (pivotRank test charge t).steps ≤ (charge+48) * (2 * (size t).log2 + 1) + 8 :=
  (pivotRank_steps h test charge).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.height_log) _)

structure Branches (n : ℕ) where
  via : Fin n
  left : Tree n
  right : Tree n

/-- Create the two child chains after extending a funnel towards the next vertex. -/
def fork (P : Input n) (test : Fin n × Fin n → Bool) (charge : ℕ)
    (chain : Tree n) (next : Fin n) : Counted (Option (Branches n)) :=
  let search := pivotRank test charge chain
  let parts := splitAt P chain search.out
  match parts.out.2.root.first with
  | none => ⟨none,search.steps + parts.steps + 64⟩
  | some via =>
    let left := append P parts.out.1 (join P (.leaf via) (.leaf next))
    let right := append P (.leaf next) parts.out.2
    ⟨some ⟨via,left.out,right.out⟩,search.steps + parts.steps + left.steps + right.steps + 64⟩

theorem fork_verified (P : Input n) {chain : Tree n} (hChain : Balanced P chain)
    (hNonempty : 0 < size chain) (test : Fin n × Fin n → Bool) (charge : ℕ) (next : Fin n)
    (hPrefix : (MeetingTree.neighbors chain.lines).Pairwise fun x y => test y = true → test x = true) :
    let result := fork P test charge chain next
    let rank := (MeetingTree.neighbors chain.lines).countP test
    (∃ row, result.out = some row ∧ Balanced P row.left ∧ Balanced P row.right ∧
      (chain.lines.drop rank).head? = some row.via ∧
      row.left.lines = chain.lines.take rank ++ [row.via,next] ∧
      row.right.lines = next :: chain.lines.drop rank) ∧
    result.steps ≤ (charge+1840) * (2 * (size chain).log2 + 1) + 1608 := by
  let search := pivotRank test charge chain
  let rank := search.out
  have hRankEq : rank = (MeetingTree.neighbors chain.lines).countP test :=
    pivotRank_correct hChain test charge hPrefix
  have hNeighborCount := List.countP_le_length (p := test) (l := MeetingTree.neighbors chain.lines)
  have hRank : rank < size chain := by
    rw [MeetingTree.neighbors_length,← hChain.size_eq] at hNeighborCount
    rw [hRankEq]
    omega
  let parts := splitAt P chain rank
  obtain ⟨hl,hr,hTake,hDrop,hLHeight,hRHeight,hSplit⟩ := splitAt_spec P hChain rank hRank.le
  have hSuffix : parts.out.2.lines ≠ [] := by
    intro hEmpty
    change (splitAt P chain rank).out.2.lines = [] at hEmpty
    rw [hDrop] at hEmpty
    have hLen := congrArg List.length hEmpty
    simp only [List.length_drop,List.length_nil,← hChain.size_eq] at hLen
    omega
  let via := parts.out.2.lines.head hSuffix
  have hFirst : parts.out.2.root.first = some via := (MeetingTree.root_spec hr.valid).1.trans
    (List.head?_eq_some_head hSuffix)
  let extension := join P (.leaf via) (.leaf next)
  have hExtension : Balanced P extension := .join (.leaf via) (.leaf next)
    (by simp) (by simp) (by simp) (by simp)
  let left := append P parts.out.1 extension
  let right := append P (.leaf next) parts.out.2
  obtain ⟨hLeft,hLeftSteps⟩ := append_verified P hl hExtension
  obtain ⟨hRight,hRightSteps⟩ := append_verified P (.leaf next) hr
  let row : Branches n := ⟨via,left.out,right.out⟩
  have hFork : fork P test charge chain next =
      ⟨some row,search.steps+parts.steps+left.steps+right.steps+64⟩ := by
    unfold fork
    change (match parts.out.2.root.first with
      | none => (⟨none,search.steps+parts.steps+64⟩ : Counted (Option (Branches n)))
      | some parent =>
        let al := append P parts.out.1 (join P (.leaf parent) (.leaf next))
        (⟨some ⟨parent,al.out,right.out⟩,search.steps+parts.steps+al.steps+right.steps+64⟩ :
          Counted (Option (Branches n)))) = _
    rw [hFirst]
  rw [hFork]
  constructor
  · refine ⟨row,rfl,hLeft.balanced,hRight.balanced,?_,?_,?_⟩
    · rw [← hRankEq,← hDrop]
      exact List.head?_eq_some_head hSuffix
    · rw [← hRankEq]
      exact hLeft.lines.trans (congrArg (· ++ [via,next]) hTake)
    · rw [← hRankEq]
      exact hRight.lines.trans (congrArg (next :: ·) hDrop)
  · have hSearch := pivotRank_steps hChain test charge
    change search.steps ≤ (charge+48) * BalancedStatus.height chain + 8 at hSearch
    change parts.steps ≤ 256 * (BalancedStatus.height parts.out.1 + BalancedStatus.height parts.out.2 +
      3 * BalancedStatus.height chain + 1) at hSplit
    change BalancedStatus.height parts.out.1 ≤ BalancedStatus.height chain at hLHeight
    change BalancedStatus.height parts.out.2 ≤ BalancedStatus.height chain at hRHeight
    change left.steps ≤ 256 * (max (BalancedStatus.height parts.out.1) 2 -
      min (BalancedStatus.height parts.out.1) 2 + 1) at hLeftSteps
    change right.steps ≤ 256 * (max 1 (BalancedStatus.height parts.out.2) -
      min 1 (BalancedStatus.height parts.out.2) + 1) at hRightSteps
    have hLeftBudget : left.steps ≤ 256 * (BalancedStatus.height chain+3) := by omega
    have hRightBudget : right.steps ≤ 256 * (BalancedStatus.height chain+2) := by omega
    have hWork : search.steps+parts.steps+left.steps+right.steps+64 ≤
        (charge+1840) * BalancedStatus.height chain + 1608 := by
      rw [Nat.add_mul] at hSearch ⊢
      omega
    exact hWork.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hChain.height_log) _)

/-- Adding a previously absent vertex preserves the distinct vertices of each child chain. -/
theorem fork_child_nodup {chain : List (Fin n)} {rank : ℕ} {row : Branches n} {next : Fin n}
    (hChain : chain.Nodup) (hNew : next ∉ chain) (hVia : (chain.drop rank).head? = some row.via)
    (hLeft : row.left.lines = chain.take rank ++ [row.via,next])
    (hRight : row.right.lines = next :: chain.drop rank) :
    row.left.lines.Nodup ∧ row.right.lines.Nodup := by
  obtain ⟨rest,hSuffix⟩ := List.head?_eq_some_iff.mp hVia
  have hWhole : chain = (chain.take rank ++ [row.via]) ++ rest := by
    calc
      chain = chain.take rank ++ chain.drop rank := (List.take_append_drop _ _).symm
      _ = (chain.take rank ++ [row.via]) ++ rest := by rw [hSuffix,List.append_assoc]; rfl
  have hPrefix : chain.take rank ++ [row.via] <+: chain := ⟨rest,hWhole.symm⟩
  have hPrefixNodup := hChain.sublist hPrefix.sublist
  constructor
  · rw [hLeft,show chain.take rank ++ [row.via,next] = (chain.take rank ++ [row.via]) ++ [next] by simp]
    refine List.nodup_append.mpr ⟨hPrefixNodup,by simp,?_⟩
    intro a ha b hb hEq
    rw [List.mem_singleton.mp hb] at hEq
    apply hNew
    rw [← hEq]
    exact hPrefix.sublist.subset ha
  · rw [hRight]
    exact List.nodup_cons.mpr ⟨fun h => hNew ((List.drop_sublist _ _).subset h),
      hChain.sublist (List.drop_sublist _ _)⟩

theorem size_le_of_nodup {P : Input n} {chain : Tree n} (hChain : Balanced P chain)
    (hDistinct : chain.lines.Nodup) : size chain ≤ n := by
  rw [hChain.size_eq,← List.toFinset_card_of_nodup hDistinct]
  simpa using Finset.card_le_univ chain.lines.toFinset

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
