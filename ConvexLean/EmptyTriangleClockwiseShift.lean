import ConvexLean.EmptyTriangleClockwisePrune

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat} {P : Input n}

theorem Model.leaves_nodup {t : Index n} {ordered : List (Fin n)} {parents : EmptyTriangleDualSweep.Parents n}
    (m : Model P t ordered parents) (h : ordered.Nodup) : m.shape.leaves.Nodup := by
  rw [m.leaves]
  refine List.nodup_append.mpr ⟨h.map (Option.some_injective _),by simp,?_⟩
  simp

theorem Pruned.leaves_perm {t : Index n} {shape : Shape n} {a b : Fin n} {ready : ReadyBranches shape a b}
    (r : Pruned P t shape ready) : shape.leaves.Perm (some a::r.next.leaves) := by
  obtain ⟨pre,post,hBefore,hAfter⟩ := r.leaves
  rw [hBefore,hAfter]
  change List.Perm (pre++([some a]++[some b])++ready.lower.leaves++post)
    ([some a]++(pre++[some b]++ready.lower.leaves++post))
  have hp := (List.perm_append_comm (l₁ := pre) (l₂ := [some a])).append_right ([some b]++ready.lower.leaves++post)
  simp [List.append_assoc] at hp ⊢

private theorem split_unique {V : Type} [DecidableEq V] {xs pre post pre' post' piece : List V}
    (h : xs.Nodup) (hPiece : piece ≠ [])
    (ha : xs = pre++piece++post) (hb : xs = pre'++piece++post') : pre = pre' ∧ post = post' := by
  cases piece with
  | nil => exact (hPiece rfl).elim
  | cons first tail =>
    have hPrefix (p q : List V) (he : xs = p++(first::tail)++q) : xs.idxOf first = p.length := by
      have nd : (p++((first::tail)++q)).Nodup := by simpa [he,List.append_assoc] using h
      have hNot : first ∉ p := fun hm => (List.nodup_append.mp nd).2.2 first hm first (by simp) rfl
      rw [he,List.append_assoc,List.idxOf_append_of_notMem hNot]
      simp
    have hLen := (hPrefix pre post ha).symm.trans (hPrefix pre' post' hb)
    have hPre : pre = pre' := by
      have hLeft : xs.take pre.length = pre := by simp [ha,List.append_assoc]
      have hRight : xs.take pre'.length = pre' := by simp [hb,List.append_assoc]
      exact hLeft.symm.trans (by simpa [hLen] using hRight)
    subst pre'
    exact ⟨rfl,List.append_cancel_left (ha.symm.trans hb)⟩

structure Shifted (P : Input n) (t : Index n) (shape : Shape n) {a b : Fin n}
    (ready : ReadyBranches shape a b) (hit : Hit n) where
  next : Shape n
  indexed : At ((t.removeReady a b).insert hit.edge a hit.stop) .root none next
  backlinks : Backlinked ((t.removeReady a b).insert hit.edge a hit.stop) .root next
  timed : next.Timed P none none
  nodes : next.nodes.Perm shape.nodes
  leaves : ∃ pre post, shape.leaves = pre++[some a,some b]++ready.lower.leaves++post ∧
    next.leaves = pre++[some b,some a]++ready.lower.leaves++post
  insertion : ∃ (pruned : Pruned P t shape ready) (frame : Frame n) (target : Shape n) (depth : Nat),
    pruned.next = frame.plug (.fork b pruned.upper ready.lower) ∧
    next = frame.plug (.fork b pruned.upper (ready.lower.graftUpper a depth)) ∧
    UpperCut ready.lower target depth ∧ At (t.removeReady a b) hit.edge hit.stop target

theorem Pruned.shift {t : Index n} {shape : Shape n} {a b : Fin n} {r : ReadyBranches shape a b}
    (p : Pruned P t shape r) (hit : Hit n) (hUnique : shape.nodes.Nodup) (hLeaves : shape.leaves.Nodup)
    (hWindow : HitWindow P a hit r.lower (.lower b) (((t.removeReady a b).joints.get b).stop)
      (((t.removeReady a b).joints.get b).stop.map (EmptyTriangleDualBayGeometry.crossing P b))) :
    Nonempty (Shifted P t shape r hit) := by
  have hPruned := p.nodes_perm.nodup_iff.mp hUnique
  have hPrunedNodes := (List.nodup_cons.mp (List.nodup_cons.mp hPruned).2).2
  have hPrunedJoints := p.next.joints_nodup_of_nodes hPrunedNodes
  have hFreshJ : Node.joint a ∉ p.next.nodes := fun hm => (List.nodup_cons.mp hPruned).1 (by simp [hm])
  have hFreshL : Node.leaf a ∉ p.next.nodes := (List.nodup_cons.mp (List.nodup_cons.mp hPruned).2).1
  have hFresh : a ∉ p.next.joints := by simpa only [Shape.joint_in_nodes] using hFreshJ
  let cut := t.removeReady a b
  have hTurnAt := p.turn.subshape p.indexed
  have hCarrier : (cut.joints.get b).stop = r.carrier := by
    generalize hc : r.carrier = carrier at hTurnAt ⊢
    cases hTurnAt with
    | fork hChild hStop hUp hLow => exact hStop
  have hLowerLoc : Locate (.lower b) (cut.joints.get b).stop r.lower .root none p.next := by
    rw [hCarrier]
    exact p.turn.join (.lower .here)
  have hLower := hLowerLoc.subshape p.indexed
  have hLowerJoints := hLowerLoc.joints_nodup hPrunedJoints
  have hbNot : b ∉ r.lower.joints := by
    have hB := p.turn.joints_nodup hPrunedJoints
    exact fun hb => (List.nodup_cons.mp hB).1 (List.mem_append_right _ hb)
  have hbNe : b ≠ a := by
    intro he
    have hj : Node.joint b ∈ p.next.nodes := by
      have hN : Node.joint b ∈ (Shape.fork b p.upper r.lower).nodes := by simp [Shape.nodes]
      obtain ⟨next,hSame⟩ := p.turn.context hPrunedJoints (by simp [Edge.joint]) (.fork b p.upper r.lower)
      exact hSame.nodes_subset hN
    exact hFreshJ (he ▸ hj)
  obtain ⟨right,hTimedB⟩ := p.turn.timed p.timed
  have hTimedLower : r.lower.Timed P (cut.joints.get b).stop ((cut.joints.get b).stop.map (EmptyTriangleDualBayGeometry.crossing P b)) := by
    rw [hCarrier]
    exact hTimedB.2.2
  have hFreshLower : a ∉ r.lower.joints := by
    intro ha
    apply hFreshJ
    obtain ⟨same,hSame⟩ := hLowerLoc.context hPrunedJoints (by simp [Edge.joint]) r.lower
    exact hSame.nodes_subset ((r.lower.joint_in_nodes a).mpr ha)
  have hOutsideLower : ∀ j ∈ r.lower.joints, (Edge.lower b).joint ≠ some j :=
    fun j hj he => hbNot ((Option.some.inj he).symm ▸ hj)
  obtain ⟨depth,graftTarget,hLowerAt,hLowerTimed,hLowerLeaves,hDepth,hCutPath,hGraftTarget⟩ := hWindow.install_path hLower hTimedLower
    hLowerJoints hFreshLower (fun he => hbNe (Option.some.inj he)) hOutsideLower
  obtain ⟨target,hLoc⟩ := hWindow.locate
  have hFullLoc := hLowerLoc.join hLoc
  have hTargetAt := hFullLoc.subshape p.indexed
  have hTargetBack := hFullLoc.backlinked p.backlinks
  have hTargetNd := hFullLoc.nodes_nodup hPrunedNodes
  have hOutside := hFullLoc.slot_outside hPrunedJoints (by simp [Edge.joint])
  have hFreshEdge : hit.edge.joint ≠ some a := by
    intro he
    rcases hFullLoc.address with hRoot | ⟨j,hj,hAddr⟩
    · simp [hRoot,Edge.joint] at he
    · exact hFresh ((Option.some.inj (hAddr.symm.trans he)) ▸ hj)
  obtain ⟨changed,hEditLower⟩ := hLoc.context hLowerJoints hOutsideLower (.fork a (.leaf a) target)
  have hChangedLower := hLower.edit_insert hEditLower hTargetAt hFreshEdge hOutside
    (fun he => hbNe (Option.some.inj he)) hFreshLower
  have hEqLower := hChangedLower.shape_unique hLowerAt
  have hFixed : changed.Timed P r.carrier (r.carrier.map (EmptyTriangleDualBayGeometry.crossing P b)) := by
    rw [← hCarrier,hEqLower]
    exact hLowerTimed
  have hNotB := (List.nodup_cons.mp (p.turn.joints_nodup hPrunedJoints)).1
  have hSep := (List.nodup_append.mp (List.nodup_cons.mp (p.turn.joints_nodup hPrunedJoints)).2).2.2
  have hOutsideB := p.turn.slot_outside hPrunedJoints (by simp [Edge.joint])
  have hChildLoc : Locate hit.edge hit.stop target (.lower b) r.carrier r.lower := by
    rwa [← hCarrier]
  have hLowerEdit : EditContext hit.edge hit.stop target (.fork a (.leaf a) target)
      (.lower b) r.carrier r.lower changed := by rwa [← hCarrier]
  have hEdgeB := joint_edge_outside hChildLoc (i := b) rfl (by simp [Shape.joints])
    (fun _ hj => by simp [Shape.joints,hj]) hOutsideB
  have hSibling : Edge.upper b ≠ hit.edge := by
    intro he
    rcases hChildLoc.address with hRoot | ⟨j,hj,hLoc⟩
    · have hBad := he.trans hRoot
      cases hBad
    · have hEq : b = j := Option.some.inj (by simpa [← he,Edge.joint] using hLoc)
      exact hNotB (List.mem_append_right _ (hEq.symm ▸ hj))
  have hUpper : ∀ j ∈ p.upper.joints, hit.edge.joint ≠ some j := by
    intro j hj he
    rcases hChildLoc.address with hRoot | ⟨k,hk,hLoc⟩
    · have hEq : b = j := Option.some.inj (by simpa [hRoot,Edge.joint] using he)
      exact hNotB (List.mem_append_left _ (hEq.symm ▸ hj))
    · exact hSep j hj k hk (Option.some.inj (he.symm.trans hLoc))
  have hEditB : EditContext hit.edge hit.stop target (.fork a (.leaf a) target)
      r.turn r.carrier (.fork b p.upper r.lower) (.fork b p.upper changed) :=
    .lower hLowerEdit hEdgeB hSibling hUpper
  obtain ⟨next,pre,post,hEdit,hKept,hBefore,hAfter,hTimed,frame,hBeforeFrame,hAfterFrame⟩ :=
    p.turn.lift_edit (.lower hChildLoc) hEditB hPrunedJoints (by simp [Edge.joint])
      (fun _ ht => ⟨ht.1,ht.2.1,hFixed⟩)
  have hAt := p.indexed.edit_insert hEdit hTargetAt hFreshEdge hOutside (by simp [Edge.joint]) hFresh
  have hBack := p.backlinks.edit_insert hEdit hTargetAt hTargetBack hPrunedNodes hTargetNd hFreshJ hFreshL
  have hNodePerm : next.nodes.Perm shape.nodes := by
    obtain ⟨l,s,hOld,hNew⟩ := hEdit.nodes_splice
    refine List.Perm.trans ?_ p.nodes_perm.symm
    rw [hOld,hNew]
    change List.Perm (l++([.joint a,.leaf a]++target.nodes)++s) ([.joint a,.leaf a]++(l++target.nodes++s))
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := l) (l₂ := [Node.joint a,Node.leaf a])).append_right (target.nodes++s)
  have hLowLeaf : changed.leaves = some a::r.lower.leaves := hEqLower.symm ▸ hLowerLeaves
  obtain ⟨l,s,hOldLeaves,hPrunedLeaves⟩ := p.leaves
  obtain ⟨prior,_,hPrior⟩ := p.active
  have hBeforeLower : p.next.leaves = (pre++prior++[some b])++r.lower.leaves++post := by
    simp [hBefore,hPrior,Shape.leaves,List.append_assoc]
  have hAfterLower : next.leaves = (pre++prior++[some b])++[some a]++r.lower.leaves++post := by
    simp [hAfter,hPrior,hLowLeaf,Shape.leaves,List.append_assoc]
  have hPre := split_unique (pre' := l++[some b]) (post' := s) (List.nodup_cons.mp (p.leaves_perm.nodup_iff.mp hLeaves)).2
    r.lower.leaves_nonempty hBeforeLower (by simpa [List.append_assoc] using hPrunedLeaves)
  refine ⟨⟨next,hAt,hBack,hTimed none p.timed,hNodePerm,⟨l,s,hOldLeaves,?_⟩,p,frame,graftTarget,depth,
    hBeforeFrame,?_,hCutPath,hGraftTarget⟩⟩
  · rw [hPre.1,hPre.2] at hAfterLower
    simpa [List.append_assoc] using hAfterLower
  · simpa only [hEqLower] using hAfterFrame

theorem Shifted.model {t : Index n} {ordered ordered' : List (Fin n)} {parents : EmptyTriangleDualSweep.Parents n}
    (m : Model P t ordered parents) {a b : Fin n} {r : ReadyBranches m.shape a b} {hit : Hit n}
    (sh : Shifted P t m.shape r hit) (hPerm : ordered'.Perm ordered) (ha : a ∈ ordered)
    (hLeaves : sh.next.leaves = ordered'.map some++[none]) :
    Nonempty (Model P ((t.removeReady a b).insert hit.edge a hit.stop) ordered'
      (EmptyTriangleDualSweep.setAt parents a hit.stop)) := by
  have hp : (orderedNodes ordered).Perm (orderedNodes ordered') := by
    unfold orderedNodes
    exact (hPerm.symm.flatMap (fun _ _ => List.Perm.refl _)).append_right _
  refine ⟨⟨sh.next,sh.indexed,sh.backlinks,sh.timed,hLeaves,sh.nodes.trans (m.nodes.trans hp),?_,?_⟩⟩
  · intro i hi
    have hOld := hPerm.mem_iff.mp hi
    by_cases he : i = a
    · simp [he]
    · simp [he,Index.removeReady,m.stops i hOld]
  · intro i hi
    have hOld : i ∉ ordered := fun he => hi (hPerm.mem_iff.mpr he)
    have hNe : i ≠ a := fun he => hOld (he ▸ ha)
    simp [hNe,Index.removeReady,m.unused_stops i hOld]

end ConvexLean.EmptyTriangleClockwiseIndex
