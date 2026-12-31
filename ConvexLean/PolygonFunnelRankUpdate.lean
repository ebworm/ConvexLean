import ConvexLean.PolygonFunnelTraversal

/-! Persistent geometric funnel updates once a tangent query returns the
rank on the combined chain. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open BalancedStatus (Balanced size)
open Cost (Counted)
open MeetingTree (Tree join)

noncomputable section

variable {n : ℕ}

/-- Split at the selected vertex and share the two surviving portions in
the next funnels. A query can supply the rank without scanning the chain. -/
def forkAt (P : Input n) (chain : Tree n) (rank : ℕ) (next : Fin n) :
    Counted (Option (Branches n)) :=
  let parts := splitAt P chain rank
  match parts.out.2.root.first with
  | none => ⟨none,parts.steps+64⟩
  | some via =>
    let left := append P parts.out.1 (join P (.leaf via) (.leaf next))
    let right := append P (.leaf next) parts.out.2
    ⟨some ⟨via,left.out,right.out⟩,parts.steps+left.steps+right.steps+64⟩

/-- Updating the two child chains at a selected rank takes logarithmic
work and preserves the exact surviving prefixes and suffixes. -/
theorem forkAt_verified (P : Input n) {chain : Tree n} (hChain : Balanced P chain)
    (rank : ℕ) (hRank : rank < size chain) (next : Fin n) :
    let result := forkAt P chain rank next
    (∃ row, result.out = some row ∧ Balanced P row.left ∧ Balanced P row.right ∧
      (chain.lines.drop rank).head? = some row.via ∧
      row.left.lines = chain.lines.take rank ++ [row.via,next] ∧
      row.right.lines = next :: chain.lines.drop rank) ∧
    result.steps ≤ 1792 * (2 * (size chain).log2 + 1) + 1600 := by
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
  have hFork : forkAt P chain rank next =
      ⟨some row,parts.steps+left.steps+right.steps+64⟩ := by
    unfold forkAt
    change (match parts.out.2.root.first with
      | none => (⟨none,parts.steps+64⟩ : Counted (Option (Branches n)))
      | some parent =>
        let al := append P parts.out.1 (join P (.leaf parent) (.leaf next))
        ⟨some ⟨parent,al.out,right.out⟩,parts.steps+al.steps+right.steps+64⟩) = _
    rw [hFirst]
  rw [hFork]
  constructor
  · refine ⟨row,rfl,hLeft.balanced,hRight.balanced,?_,?_,?_⟩
    · rw [← hDrop]
      exact List.head?_eq_some_head hSuffix
    · exact hLeft.lines.trans (congrArg (· ++ [via,next]) hTake)
    · exact hRight.lines.trans (congrArg (next :: ·) hDrop)
  · change parts.steps ≤ 256 * (BalancedStatus.height parts.out.1 + BalancedStatus.height parts.out.2 +
      3 * BalancedStatus.height chain + 1) at hSplit
    change BalancedStatus.height parts.out.1 ≤ BalancedStatus.height chain at hLHeight
    change BalancedStatus.height parts.out.2 ≤ BalancedStatus.height chain at hRHeight
    change left.steps ≤ 256 * (max (BalancedStatus.height parts.out.1) 2 -
      min (BalancedStatus.height parts.out.1) 2 + 1) at hLeftSteps
    change right.steps ≤ 256 * (max 1 (BalancedStatus.height parts.out.2) -
      min 1 (BalancedStatus.height parts.out.2) + 1) at hRightSteps
    have hLeftBudget : left.steps ≤ 256 * (BalancedStatus.height chain+3) := by omega
    have hRightBudget : right.steps ≤ 256 * (BalancedStatus.height chain+2) := by omega
    have hWork : parts.steps+left.steps+right.steps+64 ≤ 1792 * BalancedStatus.height chain + 1600 := by omega
    exact hWork.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hChain.height_log) _)

/-- Turn an independently measured tangent rank into the step consumed by
the full traversal. -/
def stepFromRank (P : Input n) (query : FunnelTraversal.State n → Tree n → Fin n → Counted ℕ) :
    FunnelTraversal.Step n := fun state chain next =>
  let rank := query state chain next
  let updated := forkAt P chain rank.out next
  ⟨updated.out,rank.steps+updated.steps+12⟩

theorem stepFromRank_verified (P : Input n)
    (query : FunnelTraversal.State n → Tree n → Fin n → Counted ℕ)
    (state : FunnelTraversal.State n) {chain : Tree n} (hChain : Balanced P chain)
    (hNodup : chain.lines.Nodup) (next via : Fin n) {budget : ℕ}
    (hRank : (query state chain next).out < size chain)
    (hVia : (chain.lines.drop (query state chain next).out).head? = some via)
    (hQuery : (query state chain next).steps ≤ budget) :
    (∃ row, (stepFromRank P query state chain next).out = some row ∧ row.via = via ∧
      Balanced P row.left ∧ Balanced P row.right) ∧
    (stepFromRank P query state chain next).steps ≤ budget + 1792 * (2*n.log2+1) + 1612 := by
  obtain ⟨⟨row,hRow,hLeft,hRight,hParent,_,_⟩,hCost⟩ :=
    forkAt_verified P hChain (query state chain next).out hRank next
  have hEq := Option.some.inj (hParent.symm.trans hVia)
  have hSize := size_le_of_nodup hChain hNodup
  have hPositive : 0 < size chain := Nat.zero_lt_of_lt hRank
  have hLog : (size chain).log2 ≤ n.log2 :=
    (Nat.le_log2 (hPositive.trans_le hSize).ne').mpr ((Nat.log2_self_le hPositive.ne').trans hSize)
  have hGain : 1792 * (2 * (size chain).log2 + 1) ≤ 1792 * (2*n.log2+1) :=
    Nat.mul_le_mul_left _ (by omega)
  constructor
  · exact ⟨row,hRow,hEq,hLeft,hRight⟩
  · change (query state chain next).steps + (forkAt P chain (query state chain next).out next).steps+12 ≤ _
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
