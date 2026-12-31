import ConvexLean.EmptyTriangleClockwiseContext

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat} {P : Input n}

theorem Locate.joints_nodup {slot edge : Edge n} {stop line : Option (Fin n)} {target shape : Shape n}
    (h : Locate slot stop target edge line shape) (hUnique : shape.joints.Nodup) : target.joints.Nodup := by
  induction h with
  | here => exact hUnique
  | upper h ih => exact ih (List.nodup_append.mp (List.nodup_cons.mp hUnique).2).1
  | lower h ih => exact ih (List.nodup_append.mp (List.nodup_cons.mp hUnique).2).2.1

structure Pruned (P : Input n) (t : Index n) (shape : Shape n) {a b : Fin n} (ready : ReadyBranches shape a b) where
  next : Shape n
  upper : Shape n
  indexed : At (t.removeReady a b) .root none next
  backlinks : Backlinked (t.removeReady a b) .root next
  timed : next.Timed P none none
  edit : EditContext ready.slot (some b) (.fork a (.leaf a) (.leaf b)) (.leaf b) .root none shape next
  turn : Locate ready.turn ready.carrier (.fork b upper ready.lower) .root none next
  active : ∃ prior, ready.upper.leaves = prior++[some a,some b] ∧ upper.leaves = prior++[some b]
  leaves : ∃ pre post, shape.leaves = pre++[some a,some b]++ready.lower.leaves++post ∧
    next.leaves = pre++[some b]++ready.lower.leaves++post

theorem Model.prune_ready {t : Index n} {ordered : List (Fin n)} {parents : EmptyTriangleDualSweep.Parents n}
    (m : Model P t ordered parents) {a b : Fin n} (r : ReadyBranches m.shape a b) (hUnique : ordered.Nodup) :
    Nonempty (Pruned P t m.shape r) := by
  have hNodes := m.node_nodup hUnique
  have hJoints := m.shape.joints_nodup_of_nodes hNodes
  have hJointsB := r.outer.joints_nodup hJoints
  obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hJointsB
  obtain ⟨hUniqueUpper,hUniqueLower,hSep⟩ := List.nodup_append.mp hRest
  have hOutsideB := r.outer.slot_outside hJoints (by simp [Edge.joint])
  have hOutsideU : ∀ j ∈ r.upper.joints, (Edge.upper b).joint ≠ some j := by
    intro j hj he
    exact hNot (List.mem_append_left _ ((Option.some.inj he).symm ▸ hj))
  obtain ⟨upper,prior,hEditU,hBefore,hAfter⟩ := r.inner.edit (line := some b) hUniqueUpper hOutsideU (.leaf b)
  have hInner := r.inner.locate (some b)
  have hEdgeB := joint_edge_outside hInner (i := b) rfl (by simp [Shape.joints])
    (fun _ hj => by simp [Shape.joints,hj]) hOutsideB
  have hSibling : Edge.lower b ≠ r.slot := by
    intro he
    rcases hInner.address with hRoot | ⟨j,hj,hLoc⟩
    · have hBad := he.trans hRoot
      cases hBad
    · have hEq : b = j := Option.some.inj (by simpa [← he,Edge.joint] using hLoc)
      exact hNot (List.mem_append_left _ (hEq.symm ▸ hj))
  have hLower : ∀ j ∈ r.lower.joints, r.slot.joint ≠ some j := by
    intro j hj he
    rcases hInner.address with hRoot | ⟨k,hk,hLoc⟩
    · have hEq : b = j := Option.some.inj (by simpa [hRoot,Edge.joint] using he)
      exact hNot (List.mem_append_right _ (hEq.symm ▸ hj))
    · exact hSep k hk j hj (Option.some.inj (hLoc.symm.trans he))
  have hEditB : EditContext r.slot (some b) (.fork a (.leaf a) (.leaf b)) (.leaf b)
      r.turn r.carrier (.fork b r.upper r.lower) (.fork b upper r.lower) :=
    .upper hEditU hEdgeB hSibling hLower
  obtain ⟨next,pre,post,hEdit,hTurn,hBeforeB,hAfterB,hTime,_⟩ :=
    r.outer.lift_edit (.upper hInner) hEditB hJoints (by simp [Edge.joint])
      (fun _ ht => by
        obtain ⟨_,_,hUseTime⟩ := hEditU.timed_context ht.2.1
        exact ⟨ht.1,hUseTime True.intro,ht.2.2⟩)
  have hLocate := r.outer.join (.upper hInner)
  have hSlot : t.parent (.joint a) = r.slot := (hLocate.backlinked m.backlinks).parent_eq
  have hAt := m.indexed.removeReady hSlot hEdit
  have hBack := m.backlinks.removeReady hSlot hNodes hEdit
  refine ⟨⟨next,upper,hAt,hBack,hTime none m.timed,hEdit,hTurn,⟨prior,hBefore,hAfter⟩,pre++prior,post,?_,?_⟩⟩
  · simp [hBeforeB,Shape.leaves,hBefore,List.append_assoc]
  · simp [hAfterB,Shape.leaves,hAfter,List.append_assoc]

theorem Pruned.nodes_perm {t : Index n} {shape : Shape n} {a b : Fin n} {ready : ReadyBranches shape a b}
    (r : Pruned P t shape ready) : shape.nodes.Perm (.joint a::.leaf a::r.next.nodes) := by
  obtain ⟨pre,post,hBefore,hAfter⟩ := r.edit.nodes_splice
  rw [hBefore,hAfter]
  change List.Perm (pre++([.joint a,.leaf a]++[.leaf b])++post) ([.joint a,.leaf a]++(pre++[.leaf b]++post))
  simpa [List.append_assoc] using
    (List.perm_append_comm (l₁ := pre) (l₂ := [Node.joint a,Node.leaf a])).append_right ([Node.leaf b]++post)

end ConvexLean.EmptyTriangleClockwiseIndex
