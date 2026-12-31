import ConvexLean.EmptyTriangleClockwiseReady

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat} {P : Input n}

inductive Frame (n : Nat) where
  | hole
  | upper (j : Fin n) (inner : Frame n) (lower : Shape n)
  | lower (j : Fin n) (upper : Shape n) (inner : Frame n)

def Frame.plug : Frame n → Shape n → Shape n
  | .hole,target => target
  | .upper j inner lo,target => .fork j (inner.plug target) lo
  | .lower j up inner,target => .fork j up (inner.plug target)

theorem EditContext.leaves_splice {slot edge : Edge n} {stop line : Option (Fin n)} {before after old new : Shape n}
    (h : EditContext slot stop old new edge line before after) :
    ∃ pre post, before.leaves = pre++old.leaves++post ∧ after.leaves = pre++new.leaves++post := by
  induction h with
  | here => exact ⟨[],[],by simp,by simp⟩
  | upper hChild hEdge hSibling hJoints ih =>
    rename_i edge line i up up' low
    obtain ⟨pre,post,hOld,hNew⟩ := ih
    exact ⟨pre,post++low.leaves,by simp [Shape.leaves,hOld,List.append_assoc],by simp [Shape.leaves,hNew,List.append_assoc]⟩
  | lower hChild hEdge hSibling hJoints ih =>
    rename_i edge line i up low low'
    obtain ⟨pre,post,hOld,hNew⟩ := ih
    exact ⟨up.leaves++pre,post,by simp [Shape.leaves,hOld,List.append_assoc],by simp [Shape.leaves,hNew,List.append_assoc]⟩

theorem EditContext.nodes_splice {slot edge : Edge n} {stop line : Option (Fin n)} {before after old new : Shape n}
    (h : EditContext slot stop old new edge line before after) :
    ∃ pre post, before.nodes = pre++old.nodes++post ∧ after.nodes = pre++new.nodes++post := by
  induction h with
  | here => exact ⟨[],[],by simp,by simp⟩
  | upper hChild hEdge hSibling hJoints ih =>
    rename_i edge line i up up' low
    obtain ⟨pre,post,hOld,hNew⟩ := ih
    exact ⟨.joint i::pre,post++low.nodes,by simp [Shape.nodes,hOld,List.append_assoc],
      by simp [Shape.nodes,hNew,List.append_assoc]⟩
  | lower hChild hEdge hSibling hJoints ih =>
    rename_i edge line i up low low'
    obtain ⟨pre,post,hOld,hNew⟩ := ih
    exact ⟨.joint i::up.nodes++pre,post,by simp [Shape.nodes,hOld,List.append_assoc],
      by simp [Shape.nodes,hNew,List.append_assoc]⟩

theorem joint_edge_outside {slot edge : Edge n} {stop : Option (Fin n)} {target child shape : Shape n}
    {i : Fin n} {sub : Edge n} {subLine : Option (Fin n)}
    (hSub : Locate slot stop target sub subLine child)
    (hSubJoint : sub.joint = some i) (hI : i ∈ shape.joints) (hChild : child.joints ⊆ shape.joints)
    (hOutside : ∀ j ∈ shape.joints, edge.joint ≠ some j) : edge ≠ slot := by
  intro he
  rcases hSub.address with hRoot | ⟨j,hj,hLoc⟩
  · exact hOutside i hI (by rw [he,hRoot,hSubJoint])
  · exact hOutside j (hChild hj) (by rwa [he])

theorem Locate.lift_edit {slot middle edge : Edge n} {stop carrier line : Option (Fin n)}
    {old new subtree patched shape : Shape n}
    (hOuter : Locate middle carrier subtree edge line shape)
    (hInner : Locate slot stop old middle carrier subtree)
    (hPatch : EditContext slot stop old new middle carrier subtree patched)
    (hDistinct : shape.joints.Nodup) (hOutside : ∀ j ∈ shape.joints, edge.joint ≠ some j)
    (hPatchTimed : ∀ right, subtree.Timed P carrier right → patched.Timed P carrier right) :
    ∃ changed pre post, EditContext slot stop old new edge line shape changed ∧
      Locate middle carrier patched edge line changed ∧
      shape.leaves = pre++subtree.leaves++post ∧ changed.leaves = pre++patched.leaves++post ∧
      (∀ right, shape.Timed P line right → changed.Timed P line right) ∧
      ∃ frame : Frame n, shape = frame.plug subtree ∧ changed = frame.plug patched := by
  induction hOuter with
  | here => exact ⟨patched,[],[],hPatch,.here,by simp,by simp,hPatchTimed,.hole,rfl,rfl⟩
  | upper hOut ih =>
    rename_i edge line i upper lower
    obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨hUnique,_,hSep⟩ := List.nodup_append.mp hRest
    have hAway : ∀ j ∈ upper.joints, (Edge.upper i).joint ≠ some j := by
      intro j hj he
      exact hNot (List.mem_append_left _ ((Option.some.inj he).symm ▸ hj))
    obtain ⟨changed,pre,post,hEdit,hNew,hBefore,hAfter,hTimed,frame,hBeforeFrame,hAfterFrame⟩ := ih hUnique hAway
    have hLoc := hOut.join hInner
    have hEdge := joint_edge_outside hLoc (i := i) rfl (by simp [Shape.joints])
      (fun _ hj => by simp [Shape.joints,hj]) hOutside
    have hSibling : Edge.lower i ≠ slot := by
      intro he
      rcases hLoc.address with hRoot | ⟨j,hj,hLoc'⟩
      · have hBad := he.trans hRoot
        cases hBad
      · have hEq : i = j := Option.some.inj (by simpa [← he,Edge.joint] using hLoc')
        exact hNot (List.mem_append_left _ (hEq.symm ▸ hj))
    have hJoints : ∀ j ∈ lower.joints, slot.joint ≠ some j := by
      intro j hj he
      rcases hLoc.address with hRoot | ⟨k,hk,hLoc'⟩
      · have hEq : i = j := Option.some.inj (by simpa [hRoot,Edge.joint] using he)
        exact hNot (List.mem_append_right _ (hEq.symm ▸ hj))
      · exact hSep k hk j hj (Option.some.inj (hLoc'.symm.trans he))
    exact ⟨.fork i changed lower,pre,post++lower.leaves,.upper hEdit hEdge hSibling hJoints,.upper hNew,
      by simp [Shape.leaves,hBefore,List.append_assoc],by simp [Shape.leaves,hAfter,List.append_assoc],
      (fun right ht => ⟨ht.1,hTimed _ ht.2.1,ht.2.2⟩),.upper i frame lower,
      by simp [Frame.plug,← hBeforeFrame],by simp [Frame.plug,← hAfterFrame]⟩
  | lower hOut ih =>
    rename_i edge line i upper lower
    obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨_,hUnique,hSep⟩ := List.nodup_append.mp hRest
    have hAway : ∀ j ∈ lower.joints, (Edge.lower i).joint ≠ some j := by
      intro j hj he
      exact hNot (List.mem_append_right _ ((Option.some.inj he).symm ▸ hj))
    obtain ⟨changed,pre,post,hEdit,hNew,hBefore,hAfter,hTimed,frame,hBeforeFrame,hAfterFrame⟩ := ih hUnique hAway
    have hLoc := hOut.join hInner
    have hEdge := joint_edge_outside hLoc (i := i) rfl (by simp [Shape.joints])
      (fun _ hj => by simp [Shape.joints,hj]) hOutside
    have hSibling : Edge.upper i ≠ slot := by
      intro he
      rcases hLoc.address with hRoot | ⟨j,hj,hLoc'⟩
      · have hBad := he.trans hRoot
        cases hBad
      · have hEq : i = j := Option.some.inj (by simpa [← he,Edge.joint] using hLoc')
        exact hNot (List.mem_append_right _ (hEq.symm ▸ hj))
    have hJoints : ∀ j ∈ upper.joints, slot.joint ≠ some j := by
      intro j hj he
      rcases hLoc.address with hRoot | ⟨k,hk,hLoc'⟩
      · have hEq : i = j := Option.some.inj (by simpa [hRoot,Edge.joint] using he)
        exact hNot (List.mem_append_left _ (hEq.symm ▸ hj))
      · exact hSep j hj k hk (Option.some.inj (he.symm.trans hLoc'))
    exact ⟨.fork i upper changed,upper.leaves++pre,post,.lower hEdit hEdge hSibling hJoints,.lower hNew,
      by simp [Shape.leaves,hBefore,List.append_assoc],by simp [Shape.leaves,hAfter,List.append_assoc],
      (fun right ht => ⟨ht.1,ht.2.1,hTimed _ ht.2.2⟩),.lower i upper frame,
      by simp [Frame.plug,← hBeforeFrame],by simp [Frame.plug,← hAfterFrame]⟩

theorem LowerRoute.edit {slot edge : Edge n} {line : Option (Fin n)} {target shape : Shape n}
    (h : LowerRoute slot target edge shape) (hUnique : shape.joints.Nodup)
    (hOutside : ∀ j ∈ shape.joints, edge.joint ≠ some j) (replacement : Shape n) :
    ∃ changed prior, EditContext slot line target replacement edge line shape changed ∧
      shape.leaves = prior++target.leaves ∧ changed.leaves = prior++replacement.leaves := by
  induction h with
  | here => exact ⟨replacement,[],.here,rfl,rfl⟩
  | step h ih =>
    rename_i edge i upper lower
    obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hUnique
    obtain ⟨_,hUniqueL,hSep⟩ := List.nodup_append.mp hRest
    have hAway : ∀ j ∈ lower.joints, (Edge.lower i).joint ≠ some j := by
      intro j hj he
      exact hNot (List.mem_append_right _ ((Option.some.inj he).symm ▸ hj))
    obtain ⟨changed,prior,hEdit,hBefore,hAfter⟩ := ih hUniqueL hAway
    have hLoc := h.locate line
    have hEdge := joint_edge_outside hLoc (i := i) rfl (by simp [Shape.joints])
      (fun _ hj => by simp [Shape.joints,hj]) hOutside
    have hSibling : Edge.upper i ≠ slot := by
      intro he
      rcases hLoc.address with hRoot | ⟨j,hj,hLoc'⟩
      · have hBad := he.trans hRoot
        cases hBad
      · have hEq : i = j := Option.some.inj (by simpa [← he,Edge.joint] using hLoc')
        exact hNot (List.mem_append_right _ (hEq.symm ▸ hj))
    have hJoints : ∀ j ∈ upper.joints, slot.joint ≠ some j := by
      intro j hj he
      rcases hLoc.address with hRoot | ⟨k,hk,hLoc'⟩
      · have hEq : i = j := Option.some.inj (by simpa [hRoot,Edge.joint] using he)
        exact hNot (List.mem_append_left _ (hEq.symm ▸ hj))
      · exact hSep j hj k hk (Option.some.inj (he.symm.trans hLoc'))
    exact ⟨.fork i upper changed,upper.leaves++prior,.lower hEdit hEdge hSibling hJoints,
      by simp [Shape.leaves,hBefore,List.append_assoc],by simp [Shape.leaves,hAfter,List.append_assoc]⟩

end ConvexLean.EmptyTriangleClockwiseIndex
