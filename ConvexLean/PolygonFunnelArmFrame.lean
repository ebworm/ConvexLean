import ConvexLean.PolygonFunnelFastChoice

/-! Maintain both arms forward from their common cusp. An update shares
the surviving persistent portions and never reverses or scans an arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open BalancedStatus (Balanced size)
open MeetingTree (Tree join)
open Cost (Counted)

noncomputable section

variable {n : ℕ}

structure FunnelFrame (n : ℕ) where
  cusp : Fin n
  leftTip : Fin n
  rightTip : Fin n
  leftArm : Tree n
  rightArm : Tree n

structure ChildFrames (n : ℕ) where
  parent : Fin n
  left : FunnelFrame n
  right : FunnelFrame n

structure ArmExtension (n : ℕ) where
  parent : Fin n
  extended : Tree n
  remaining : Tree n

def twoVertexArm (P : Input n) (c t : Fin n) : Tree n :=
  join P (.leaf c) (.leaf t)

theorem twoVertexArm_balanced (P : Input n) (c t : Fin n) : Balanced P (twoVertexArm P c t) :=
  .join (.leaf c) (.leaf t) (by simp) (by simp) (by simp) (by simp)

def extendArmAt (P : Input n) (arm : Tree n) (rank : ℕ) (target : Fin n) :
    Counted (Option (ArmExtension n)) :=
  let cut := splitAt P arm rank
  match cut.out.2.root.first with
  | none => ⟨none,cut.steps+48⟩
  | some parent =>
    let extended := append P cut.out.1 (twoVertexArm P parent target)
    ⟨some ⟨parent,extended.out,cut.out.2⟩,cut.steps+extended.steps+48⟩

/-- The first child arm stores the retained prefix and new edge, the other
shares the suffix beginning at the selected predecessor. -/
theorem extendArmAt_verified (P : Input n) {arm : Tree n} (hArm : Balanced P arm)
    {rank : ℕ} {parent : Fin n} (hAt : arm.lines[rank]? = some parent) (target : Fin n) :
    let result := extendArmAt P arm rank target
    (∃ row, result.out = some row ∧ row.parent = parent ∧ Balanced P row.extended ∧ Balanced P row.remaining ∧
      row.extended.lines = arm.lines.take rank ++ [parent,target] ∧ row.remaining.lines = arm.lines.drop rank) ∧
    result.steps ≤ 1536 * (2*(size arm).log2+1)+1072 := by
  have hRank := (List.getElem?_eq_some_iff.mp hAt).1
  let parts := splitAt P arm rank
  obtain ⟨hPrefix,hSuffix,hTake,hDrop,hPrefixHeight,hSuffixHeight,hSplit⟩ :=
    splitAt_spec P hArm rank (hArm.size_eq ▸ hRank.le)
  have hParent : parts.out.2.root.first = some parent := by
    rw [(MeetingTree.root_spec hSuffix.valid).1]
    rw [hDrop,List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero]
    exact hAt
  let extended := append P parts.out.1 (twoVertexArm P parent target)
  obtain ⟨hExtended,hAppend⟩ := append_verified P hPrefix (twoVertexArm_balanced P parent target)
  let row : ArmExtension n := ⟨parent,extended.out,parts.out.2⟩
  have hCalc : extendArmAt P arm rank target = ⟨some row,parts.steps+extended.steps+48⟩ := by
    unfold extendArmAt
    change (match parts.out.2.root.first with
      | none => (⟨none,parts.steps+48⟩ : Counted (Option (ArmExtension n)))
      | some p =>
        let out := append P parts.out.1 (twoVertexArm P p target)
        ⟨some ⟨p,out.out,parts.out.2⟩,parts.steps+out.steps+48⟩) = _
    rw [hParent]
  rw [hCalc]
  refine ⟨⟨row,rfl,rfl,hExtended.balanced,hSuffix,?_,hDrop⟩,?_⟩
  · exact hExtended.lines.trans (congrArg (· ++ [parent,target]) hTake)
  · change parts.steps ≤ 256*(BalancedStatus.height parts.out.1+BalancedStatus.height parts.out.2+
      3*BalancedStatus.height arm+1) at hSplit
    change BalancedStatus.height parts.out.1 ≤ BalancedStatus.height arm at hPrefixHeight
    change BalancedStatus.height parts.out.2 ≤ BalancedStatus.height arm at hSuffixHeight
    change extended.steps ≤ 256*(max (BalancedStatus.height parts.out.1) 2-
      min (BalancedStatus.height parts.out.1) 2+1) at hAppend
    have hExtend : extended.steps ≤ 256*(BalancedStatus.height arm+3) := by omega
    have hHeight := hArm.height_log
    change parts.steps+extended.steps+48 ≤ _
    omega

def advanceFunnelFrame (P : Input n) (frame : FunnelFrame n) (target : Fin n)
    (choice : FunnelChoice n) : Counted (Option (ChildFrames n)) :=
  match choice with
  | .cusp parent =>
    let edge := twoVertexArm P parent target
    ⟨some ⟨parent,⟨parent,frame.leftTip,target,frame.leftArm,edge⟩,
      ⟨parent,target,frame.rightTip,edge,frame.rightArm⟩⟩,32⟩
  | .left rank _ =>
    let cut := extendArmAt P frame.leftArm rank target
    match cut.out with
    | none => ⟨none,cut.steps+32⟩
    | some row =>
      let edge := twoVertexArm P row.parent target
      ⟨some ⟨row.parent,⟨row.parent,frame.leftTip,target,row.remaining,edge⟩,
        ⟨frame.cusp,target,frame.rightTip,row.extended,frame.rightArm⟩⟩,cut.steps+32⟩
  | .right rank _ =>
    let cut := extendArmAt P frame.rightArm rank target
    match cut.out with
    | none => ⟨none,cut.steps+32⟩
    | some row =>
      let edge := twoVertexArm P row.parent target
      ⟨some ⟨row.parent,⟨frame.cusp,frame.leftTip,target,frame.leftArm,row.extended⟩,
        ⟨row.parent,target,frame.rightTip,edge,row.remaining⟩⟩,cut.steps+32⟩

theorem advanceFunnelFrame_verified (P : Input n) (frame : FunnelFrame n) (target : Fin n)
    (hLeft : Balanced P frame.leftArm) (hRight : Balanced P frame.rightArm)
    {choice : FunnelChoice n} (hLocation : choice.Located frame.leftArm frame.rightArm frame.cusp) :
    let result := advanceFunnelFrame P frame target choice
    (∃ rows, result.out = some rows ∧ rows.parent = choice.vertex ∧
      Balanced P rows.left.leftArm ∧ Balanced P rows.left.rightArm ∧
      Balanced P rows.right.leftArm ∧ Balanced P rows.right.rightArm) ∧
    result.steps ≤ 1536*(2*max (size frame.leftArm).log2 (size frame.rightArm).log2+1)+1104 := by
  cases choice with
  | cusp parent =>
    refine ⟨⟨_,rfl,rfl,hLeft,twoVertexArm_balanced P parent target,twoVertexArm_balanced P parent target,hRight⟩,?_⟩
    change 32 ≤ _
    omega
  | left rank parent =>
    have hAt : frame.leftArm.lines[rank]? = some parent := hLocation
    obtain ⟨⟨row,hOut,rfl,hExtended,hRemaining,_,_⟩,hCost⟩ := extendArmAt_verified P hLeft hAt target
    simp only [advanceFunnelFrame,hOut,FunnelChoice.vertex]
    exact ⟨⟨_,rfl,rfl,hRemaining,twoVertexArm_balanced P row.parent target,hExtended,hRight⟩,
      by have hMax := le_max_left (size frame.leftArm).log2 (size frame.rightArm).log2; omega⟩
  | right rank parent =>
    have hAt : frame.rightArm.lines[rank]? = some parent := hLocation
    obtain ⟨⟨row,hOut,rfl,hExtended,hRemaining,_,_⟩,hCost⟩ := extendArmAt_verified P hRight hAt target
    simp only [advanceFunnelFrame,hOut,FunnelChoice.vertex]
    exact ⟨⟨_,rfl,rfl,hLeft,hExtended,twoVertexArm_balanced P row.parent target,hRemaining⟩,
      by have hMax := le_max_right (size frame.leftArm).log2 (size frame.rightArm).log2; omega⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
