import ConvexLean.BalancedStatus

/-! Concatenating persistent AVL vertex chains for the funnel traversal. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open BalancedStatus (Balanced Repair balance balance_spec balance_height_insert size)
open Cost (Counted)
open MeetingTree (Tree join)

noncomputable section

variable {n : ℕ}

private def appendWithFuel (P : Input n) : ℕ → Tree n → Tree n → Counted (Tree n)
  | 0, a, b => ⟨balance P a b,256⟩
  | fuel+1, a, b =>
    if BalancedStatus.height b + 1 < BalancedStatus.height a then
      match a with
      | .branch al ar _ =>
        let rest := appendWithFuel P fuel ar b
        ⟨balance P al rest.out,rest.steps + 256⟩
      | _ => ⟨balance P a b,256⟩
    else if BalancedStatus.height a + 1 < BalancedStatus.height b then
      match b with
      | .branch bl br _ =>
        let rest := appendWithFuel P fuel a bl
        ⟨balance P rest.out br,rest.steps + 256⟩
      | _ => ⟨balance P a b,256⟩
    else ⟨balance P a b,256⟩

private theorem appendWithFuel_spec (P : Input n) (fuel : ℕ) {a b : Tree n}
    (ha : Balanced P a) (hb : Balanced P b)
    (hAB : BalancedStatus.height a ≤ BalancedStatus.height b + fuel + 1) (hBA : BalancedStatus.height b ≤ BalancedStatus.height a + fuel + 1) :
    let result := appendWithFuel P fuel a b
    Repair P a b result.out ∧ result.steps ≤ 256 * (fuel+1) := by
  induction fuel generalizing a b with
  | zero => exact ⟨balance_spec ha hb (by omega) (by omega),by simp [appendWithFuel]⟩
  | succ fuel ih =>
    by_cases hHeavyA : BalancedStatus.height b + 1 < BalancedStatus.height a
    · cases ha with
      | nil => simp at hHeavyA
      | leaf u => simp at hHeavyA
      | @join al ar hAL hAR hPosL hPosR hLR hRL =>
        have hTall : BalancedStatus.height b ≤ BalancedStatus.height ar := by
          simp only [BalancedStatus.height_join] at hHeavyA
          omega
        have hFuel : BalancedStatus.height ar ≤ BalancedStatus.height b + fuel + 1 := by
          simp only [BalancedStatus.height_join] at hAB
          omega
        obtain ⟨before,hSteps⟩ := ih hAR hb hFuel (by omega)
        let rest := appendWithFuel P fuel ar b
        have hLower : BalancedStatus.height ar ≤ BalancedStatus.height rest.out := (le_max_left _ _).trans before.height_lower
        have hUpper : BalancedStatus.height rest.out ≤ BalancedStatus.height ar + 1 := by
          simpa [max_eq_left hTall] using before.height_upper
        have hRest : Balanced P rest.out := before.balanced
        have after := balance_spec hAL hRest (by omega) (by omega)
        obtain ⟨hHeightLo,hHeightHi⟩ := balance_height_insert hPosL hPosR hLR hRL
          ⟨le_rfl,Nat.le_succ _⟩ ⟨hLower,hUpper⟩ after
        have hRun : appendWithFuel P (fuel+1) (join P al ar) b =
            ⟨balance P al rest.out,rest.steps+256⟩ := by
          have hBranch : BalancedStatus.height b + 1 <
              BalancedStatus.height (.branch al ar (MeetingTree.combine P al.root ar.root)) := hHeavyA
          simp only [MeetingTree.join,appendWithFuel,rest]
          erw [ite_eq_left hBranch]
        rw [hRun]
        refine ⟨⟨after.balanced,?_,?_,?_⟩,?_⟩
        · change (balance P al rest.out).lines = (al.lines ++ ar.lines) ++ b.lines
          rw [after.lines,show rest.out.lines = ar.lines ++ b.lines from before.lines,List.append_assoc]
        · have hWithin : BalancedStatus.height b ≤ BalancedStatus.height (join P al ar) := by omega
          simpa only [max_eq_left hWithin] using hHeightLo
        · have hWithin : BalancedStatus.height b ≤ BalancedStatus.height (join P al ar) := by omega
          simpa only [max_eq_left hWithin] using hHeightHi
        · change rest.steps + 256 ≤ 256 * (fuel+1+1)
          change rest.steps ≤ 256 * (fuel+1) at hSteps
          omega
    by_cases hHeavyB : BalancedStatus.height a + 1 < BalancedStatus.height b
    · cases hb with
      | nil => simp at hHeavyB
      | leaf u => simp at hHeavyB
      | @join bl br hBL hBR hPosL hPosR hLR hRL =>
        have hTall : BalancedStatus.height a ≤ BalancedStatus.height bl := by
          simp only [BalancedStatus.height_join] at hHeavyB
          omega
        have hFuel : BalancedStatus.height bl ≤ BalancedStatus.height a + fuel + 1 := by
          simp only [BalancedStatus.height_join] at hBA
          omega
        obtain ⟨before,hSteps⟩ := ih ha hBL (by omega) hFuel
        let rest := appendWithFuel P fuel a bl
        have hLower : BalancedStatus.height bl ≤ BalancedStatus.height rest.out := (le_max_right _ _).trans before.height_lower
        have hUpper : BalancedStatus.height rest.out ≤ BalancedStatus.height bl + 1 := by
          simpa [max_eq_right hTall] using before.height_upper
        have hRest : Balanced P rest.out := before.balanced
        have after := balance_spec hRest hBR (by omega) (by omega)
        obtain ⟨hHeightLo,hHeightHi⟩ := balance_height_insert hPosL hPosR hLR hRL
          ⟨hLower,hUpper⟩ ⟨le_rfl,Nat.le_succ _⟩ after
        have hRun : appendWithFuel P (fuel+1) a (join P bl br) =
            ⟨balance P rest.out br,rest.steps+256⟩ := by
          have hNotLeft : ¬ BalancedStatus.height (.branch bl br (MeetingTree.combine P bl.root br.root)) + 1 <
              BalancedStatus.height a := hHeavyA
          have hBranch : BalancedStatus.height a + 1 <
              BalancedStatus.height (.branch bl br (MeetingTree.combine P bl.root br.root)) := hHeavyB
          simp only [MeetingTree.join,appendWithFuel,rest]
          erw [ite_eq_right hNotLeft,ite_eq_left hBranch]
        rw [hRun]
        refine ⟨⟨after.balanced,?_,?_,?_⟩,?_⟩
        · change (balance P rest.out br).lines = a.lines ++ (bl.lines ++ br.lines)
          rw [after.lines,show rest.out.lines = a.lines ++ bl.lines from before.lines,List.append_assoc]
        · have hWithin : BalancedStatus.height a ≤ BalancedStatus.height (join P bl br) := by omega
          simpa only [max_eq_right hWithin] using hHeightLo
        · have hWithin : BalancedStatus.height a ≤ BalancedStatus.height (join P bl br) := by omega
          simpa only [max_eq_right hWithin] using hHeightHi
        · change rest.steps + 256 ≤ 256 * (fuel+1+1)
          change rest.steps ≤ 256 * (fuel+1) at hSteps
          omega
    simp only [appendWithFuel,ite_eq_right hHeavyA,ite_eq_right hHeavyB]
    exact ⟨balance_spec ha hb (by omega) (by omega),by omega⟩

/-- Join two ordered vertex chains by descending the outside branch of the taller tree. -/
def append (P : Input n) (a b : Tree n) : Counted (Tree n) :=
  appendWithFuel P (max (BalancedStatus.height a) (BalancedStatus.height b) - min (BalancedStatus.height a) (BalancedStatus.height b)) a b

theorem append_verified (P : Input n) {a b : Tree n} (ha : Balanced P a) (hb : Balanced P b) :
    let result := append P a b
    Repair P a b result.out ∧
      result.steps ≤ 256 * (max (BalancedStatus.height a) (BalancedStatus.height b) - min (BalancedStatus.height a) (BalancedStatus.height b) + 1) := by
  have hMinA := min_le_left (BalancedStatus.height a) (BalancedStatus.height b)
  have hMinB := min_le_right (BalancedStatus.height a) (BalancedStatus.height b)
  have hMaxA := le_max_left (BalancedStatus.height a) (BalancedStatus.height b)
  have hMaxB := le_max_right (BalancedStatus.height a) (BalancedStatus.height b)
  exact appendWithFuel_spec P _ ha hb (by omega) (by omega)

/-- Split an ordered chain at the leaf rank, reusing the unaffected subtrees. -/
def splitAt (P : Input n) : Tree n → Nat → Counted (Tree n × Tree n)
  | .nil, _ => ⟨(.nil,.nil),16⟩
  | .leaf u, rank => ⟨if rank = 0 then (.nil,.leaf u) else (.leaf u,.nil),16⟩
  | .branch a b _, rank =>
    if rank ≤ size a then
      let parts := splitAt P a rank
      let suffix := append P parts.out.2 b
      ⟨(parts.out.1,suffix.out),parts.steps + suffix.steps + 256⟩
    else
      let parts := splitAt P b (rank - size a)
      let leftPart := append P a parts.out.1
      ⟨(leftPart.out,parts.out.2),parts.steps + leftPart.steps + 256⟩

private theorem append_steps_left (P : Input n) {a b : Tree n} (ha : Balanced P a) (hb : Balanced P b)
    (hClose : BalancedStatus.height a ≤ BalancedStatus.height b + 1) :
    (append P a b).steps ≤ 256 * (BalancedStatus.height (append P a b).out - BalancedStatus.height a + 2) := by
  obtain ⟨hRepair,hSteps⟩ := append_verified P ha hb
  have hLo := hRepair.height_lower
  rcases le_total (BalancedStatus.height a) (BalancedStatus.height b) with hAB | hBA
  · rw [max_eq_right hAB,min_eq_left hAB] at hSteps
    rw [max_eq_right hAB] at hLo
    omega
  · rw [max_eq_left hBA,min_eq_right hBA] at hSteps
    omega

private theorem append_steps_right (P : Input n) {a b : Tree n} (ha : Balanced P a) (hb : Balanced P b)
    (hClose : BalancedStatus.height b ≤ BalancedStatus.height a + 1) :
    (append P a b).steps ≤ 256 * (BalancedStatus.height (append P a b).out - BalancedStatus.height b + 2) := by
  obtain ⟨hRepair,hSteps⟩ := append_verified P ha hb
  have hLo := hRepair.height_lower
  rcases le_total (BalancedStatus.height b) (BalancedStatus.height a) with hBA | hAB
  · rw [max_eq_left hBA,min_eq_right hBA] at hSteps
    rw [max_eq_left hBA] at hLo
    omega
  · rw [max_eq_right hAB,min_eq_left hAB] at hSteps
    omega

/-- The split preserves balance and cannot increase either output's height. Its
cost is bounded by the input and both output heights. -/
theorem splitAt_spec (P : Input n) {t : Tree n} (hBalanced : Balanced P t)
    (rank : ℕ) (hRank : rank ≤ size t) :
    let result := splitAt P t rank
    Balanced P result.out.1 ∧ Balanced P result.out.2 ∧
      result.out.1.lines = t.lines.take rank ∧ result.out.2.lines = t.lines.drop rank ∧
      BalancedStatus.height result.out.1 ≤ BalancedStatus.height t ∧ BalancedStatus.height result.out.2 ≤ BalancedStatus.height t ∧
      result.steps ≤ 256 * (BalancedStatus.height result.out.1 + BalancedStatus.height result.out.2 + 3 * BalancedStatus.height t + 1) := by
  induction hBalanced generalizing rank with
  | nil =>
    have hZero : rank = 0 := by simpa using hRank
    subst rank
    exact ⟨.nil,.nil,rfl,rfl,le_rfl,le_rfl,by simp [splitAt]⟩
  | leaf u =>
    have hOne : rank ≤ 1 := hRank
    cases rank with
    | zero => exact ⟨.nil,.leaf u,rfl,rfl,by simp [splitAt],le_rfl,by simp [splitAt]⟩
    | succ rank =>
      have he : rank = 0 := by omega
      subst rank
      exact ⟨.leaf u,.nil,rfl,rfl,le_rfl,by simp [splitAt],by simp [splitAt]⟩
  | @join a b ha hb _ _ hAB hBA ihA ihB =>
    by_cases hLeft : rank ≤ size a
    · let parts := splitAt P a rank
      let suffix := append P parts.out.2 b
      obtain ⟨hL,hR,hLT,hRT,hLH,hRH,hSteps⟩ := ihA rank hLeft
      obtain ⟨hSuffix,_⟩ := append_verified P hR hb
      have hCost := append_steps_left P hR hb (by omega)
      have hMax := hSuffix.height_upper
      change BalancedStatus.height parts.out.1 ≤ BalancedStatus.height a at hLH
      change BalancedStatus.height parts.out.2 ≤ BalancedStatus.height a at hRH
      change BalancedStatus.height suffix.out ≤ max (BalancedStatus.height parts.out.2) (BalancedStatus.height b) + 1 at hMax
      have hGrowth : BalancedStatus.height parts.out.2 ≤ BalancedStatus.height suffix.out :=
        (le_max_left _ _).trans hSuffix.height_lower
      have hLen : rank ≤ a.lines.length := ha.size_eq ▸ hLeft
      simp only [splitAt,ite_eq_left hLeft,MeetingTree.join]
      refine ⟨hL,hSuffix.balanced,?_,?_,?_,?_,?_⟩
      · rw [hLT,MeetingTree.Tree.lines,List.take_append_of_le_length hLen]
      · rw [hSuffix.lines,hRT,MeetingTree.Tree.lines,List.drop_append_of_le_length hLen]
      · have hLe : BalancedStatus.height parts.out.1 ≤ max (BalancedStatus.height a) (BalancedStatus.height b) + 1 := by omega
        exact hLe
      · have hLe : BalancedStatus.height suffix.out ≤ max (BalancedStatus.height a) (BalancedStatus.height b) + 1 := by omega
        exact hLe
      · change parts.steps + suffix.steps + 256 ≤
          256 * (BalancedStatus.height parts.out.1 + BalancedStatus.height suffix.out + 3 * (max (BalancedStatus.height a) (BalancedStatus.height b) + 1) + 1)
        change parts.steps ≤ 256 * (BalancedStatus.height parts.out.1 + BalancedStatus.height parts.out.2 + 3 * BalancedStatus.height a + 1) at hSteps
        change suffix.steps ≤ 256 * (BalancedStatus.height suffix.out - BalancedStatus.height parts.out.2 + 2) at hCost
        omega
    · have hRight : rank - size a ≤ size b := by
        rw [BalancedStatus.size_join] at hRank
        omega
      let parts := splitAt P b (rank - size a)
      let leftPart := append P a parts.out.1
      obtain ⟨hL,hR,hLT,hRT,hLH,hRH,hSteps⟩ := ihB _ hRight
      obtain ⟨hPrefix,_⟩ := append_verified P ha hL
      have hCost := append_steps_right P ha hL (by omega)
      have hMax := hPrefix.height_upper
      change BalancedStatus.height parts.out.1 ≤ BalancedStatus.height b at hLH
      change BalancedStatus.height parts.out.2 ≤ BalancedStatus.height b at hRH
      change BalancedStatus.height leftPart.out ≤ max (BalancedStatus.height a) (BalancedStatus.height parts.out.1) + 1 at hMax
      have hGrowth : BalancedStatus.height parts.out.1 ≤ BalancedStatus.height leftPart.out :=
        (le_max_right _ _).trans hPrefix.height_lower
      have hLen : a.lines.length ≤ rank := ha.size_eq ▸ (show size a ≤ rank by omega)
      simp only [splitAt,ite_eq_right hLeft,MeetingTree.join]
      refine ⟨hPrefix.balanced,hR,?_,?_,?_,?_,?_⟩
      · rw [hPrefix.lines,hLT,MeetingTree.Tree.lines,List.take_append,
          List.take_of_length_le hLen,ha.size_eq]
      · rw [hRT,MeetingTree.Tree.lines,List.drop_append,
          List.drop_of_length_le hLen,List.nil_append,ha.size_eq]
      · have hLe : BalancedStatus.height leftPart.out ≤ max (BalancedStatus.height a) (BalancedStatus.height b) + 1 := by omega
        exact hLe
      · have hLe : BalancedStatus.height parts.out.2 ≤ max (BalancedStatus.height a) (BalancedStatus.height b) + 1 := by omega
        exact hLe
      · change parts.steps + leftPart.steps + 256 ≤
          256 * (BalancedStatus.height leftPart.out + BalancedStatus.height parts.out.2 + 3 * (max (BalancedStatus.height a) (BalancedStatus.height b) + 1) + 1)
        change parts.steps ≤ 256 * (BalancedStatus.height parts.out.1 + BalancedStatus.height parts.out.2 + 3 * BalancedStatus.height b + 1) at hSteps
        change leftPart.steps ≤ 256 * (BalancedStatus.height leftPart.out - BalancedStatus.height parts.out.1 + 2) at hCost
        omega

/-- Splitting has logarithmic cost. Each join is charged to the change in height
of the piece it rebuilds, and the height changes sum along the split path. -/
theorem splitAt_verified (P : Input n) {t : Tree n} (hBalanced : Balanced P t)
    (rank : ℕ) (hRank : rank ≤ size t) :
    let result := splitAt P t rank
    Balanced P result.out.1 ∧ Balanced P result.out.2 ∧
      result.out.1.lines = t.lines.take rank ∧ result.out.2.lines = t.lines.drop rank ∧
      result.steps ≤ 2560 * (size t).log2 + 1536 := by
  obtain ⟨hL,hR,hLT,hRT,hLH,hRH,hSteps⟩ := splitAt_spec P hBalanced rank hRank
  have hLog := hBalanced.height_log
  refine ⟨hL,hR,hLT,hRT,?_⟩
  omega

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
