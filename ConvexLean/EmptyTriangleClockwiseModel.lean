import ConvexLean.EmptyTriangleClockwiseInitial

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat} {P : Input n}

theorem At.shape_unique {t : Index n} {edge : Edge n} {line : Option (Fin n)} {shape other : Shape n}
    (hShape : At t edge line shape) (hOther : At t edge line other) : shape = other := by
  have he := hShape.child_eq_node.symm.trans hOther.child_eq_node
  induction hShape generalizing other with
  | dummy h => cases hOther <;> simp_all [Shape.node]
  | leaf h =>
    cases hOther with
    | leaf => rfl
    | fork => simp [Shape.node] at he
  | fork hChild hStop hUpper hLower ihU ihL =>
    cases hOther with
    | dummy | leaf => simp [Shape.node] at he
    | fork hOtherChild hOtherStop hOtherU hOtherL =>
      simp only [Shape.node,Node.joint.injEq] at he
      subst_vars
      apply congrArg₂ (Shape.fork _)
      · exact ihU hOtherU (hUpper.child_eq_node.symm.trans hOtherU.child_eq_node)
      · exact ihL hOtherL (hLower.child_eq_node.symm.trans hOtherL.child_eq_node)

@[simp] theorem Shape.joint_in_nodes (shape : Shape n) (i : Fin n) : Node.joint i ∈ shape.nodes ↔ i ∈ shape.joints := by
  induction shape with
  | dummy | leaf => simp [Shape.nodes,Shape.joints]
  | fork j u l hu hl => simp [Shape.nodes,Shape.joints,hu,hl]

@[simp] theorem Shape.leaf_in_nodes (shape : Shape n) (i : Fin n) : Node.leaf i ∈ shape.nodes ↔ some i ∈ shape.leaves := by
  induction shape with
  | dummy | leaf => simp [Shape.nodes,Shape.leaves]
  | fork j u l hu hl => simp [Shape.nodes,Shape.leaves,hu,hl]

theorem Shape.joints_nodup_of_nodes (shape : Shape n) (h : shape.nodes.Nodup) : shape.joints.Nodup := by
  induction shape with
  | dummy | leaf => simp [Shape.joints]
  | fork j u l hu hl =>
    obtain ⟨hJ,hRest⟩ := List.nodup_cons.mp h
    obtain ⟨hU,hL,hSep⟩ := List.nodup_append.mp hRest
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨hu hU,hl hL,?_⟩⟩
    · intro hm
      apply hJ
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ ((u.joint_in_nodes j).mpr hm)
      · exact List.mem_append_right _ ((l.joint_in_nodes j).mpr hm)
    · intro a ha b hb he
      subst b
      exact hSep (.joint a) ((u.joint_in_nodes a).mpr ha) (.joint a) ((l.joint_in_nodes a).mpr hb) rfl

theorem Shape.graftUpper_nodes (shape : Shape n) (a : Fin n) (depth : Nat)
    (hDepth : depth ≤ shape.upperDepth) :
    (shape.graftUpper a depth).nodes.Perm (.joint a::.leaf a::shape.nodes) := by
  induction depth generalizing shape with
  | zero => exact List.Perm.refl _
  | succ depth ih =>
    cases shape with
    | dummy | leaf => simp [Shape.upperDepth] at hDepth
    | fork i u l =>
      have hDepth' : depth ≤ u.upperDepth := by
        simp only [Shape.upperDepth] at hDepth
        omega
      have hp := ((ih u hDepth').append_right l.nodes).cons (Node.joint i)
      refine hp.trans ?_
      exact (List.Perm.swap (Node.joint a) (Node.joint i) _).trans
        ((List.Perm.swap (Node.leaf a) (Node.joint i) _).cons (Node.joint a))

def orderedNodes (ordered : List (Fin n)) : List (Node n) :=
  ordered.flatMap (fun i => [.joint i,.leaf i])++[.dummy]

theorem orderedNodes_nodup {ordered : List (Fin n)} (h : ordered.Nodup) : (orderedNodes ordered).Nodup := by
  induction ordered with
  | nil => simp [orderedNodes]
  | cons i ordered ih =>
    obtain ⟨hi,hRest⟩ := List.nodup_cons.mp h
    have hNext := ih hRest
    simp only [orderedNodes,List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons] at hNext ⊢
    refine ⟨?_,?_,hNext⟩
    · simp [List.mem_flatMap,hi]
    · simp [List.mem_flatMap,hi]

structure Model (P : Input n) (t : Index n) (ordered : List (Fin n)) (parents : EmptyTriangleDualSweep.Parents n) where
  shape : Shape n
  indexed : At t .root none shape
  backlinks : Backlinked t .root shape
  timed : shape.Timed P none none
  leaves : shape.leaves = ordered.map some++[none]
  nodes : shape.nodes.Perm (orderedNodes ordered)
  stops : ∀ i ∈ ordered, (t.joints.get i).stop = parents.get i
  unused_stops : ∀ i ∉ ordered, (t.joints.get i).stop = none

theorem Model.node_nodup {t : Index n} {ordered : List (Fin n)} {parents : EmptyTriangleDualSweep.Parents n}
    (m : Model P t ordered parents) (h : ordered.Nodup) : m.shape.nodes.Nodup :=
  m.nodes.nodup_iff.mpr (orderedNodes_nodup h)

def Model.empty (P : Input n) (parents : EmptyTriangleDualSweep.Parents n) : Model P (Index.empty n) [] parents :=
  ⟨.dummy,.dummy rfl,rfl,True.intro,rfl,List.Perm.refl _,fun _ h => (List.not_mem_nil h).elim,
    fun i _ => by
      change (Vector.replicate n (⟨.dummy,.dummy,.root,none⟩ : Joint n))[i.val].stop = none
      rw [Vector.getElem_replicate]⟩

theorem Locate.slot_outside {slot edge : Edge n} {stop line : Option (Fin n)} {target shape : Shape n}
    (h : Locate slot stop target edge line shape) (hUnique : shape.joints.Nodup)
    (hOutside : ∀ j ∈ shape.joints, edge.joint ≠ some j) :
    ∀ j ∈ target.joints, slot.joint ≠ some j := by
  induction h with
  | here => exact hOutside
  | upper h ih =>
    obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hUnique
    exact ih (List.nodup_append.mp hRest).1 (fun j hj he =>
      hNot (List.mem_append_left _ ((Option.some.inj he).symm ▸ hj)))
  | lower h ih =>
    obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hUnique
    exact ih (List.nodup_append.mp hRest).2.1 (fun j hj he =>
      hNot (List.mem_append_right _ ((Option.some.inj he).symm ▸ hj)))

theorem Model.insert_upper_first {t : Index n} {ordered : List (Fin n)} {parents : EmptyTriangleDualSweep.Parents n}
    (m : Model P t ordered parents) {a : Fin n} {hit : Hit n}
    (hWindow : HitWindow P a hit m.shape .root none none) (hAgrees : hit.stop = parents.get a)
    (hUnique : ordered.Nodup) (hFresh : a ∉ ordered) :
    Nonempty (Model P (t.insert hit.edge a hit.stop) (a::ordered) parents) := by
  have hNodes := m.node_nodup hUnique
  have hUniqueJoints := m.shape.joints_nodup_of_nodes hNodes
  have hFreshJoint : Node.joint a ∉ m.shape.nodes := by
    rw [m.nodes.mem_iff]
    simp [orderedNodes,List.mem_flatMap,hFresh]
  have hFreshLeaf : Node.leaf a ∉ m.shape.nodes := by
    rw [m.nodes.mem_iff]
    simp [orderedNodes,List.mem_flatMap,hFresh]
  have hFreshJ : a ∉ m.shape.joints := by simpa only [Shape.joint_in_nodes] using hFreshJoint
  have hSlotFresh : hit.edge.joint ≠ some a := by
    intro he
    rcases hWindow.address with hRoot | ⟨j,hj,hAddress⟩
    · simp [hRoot,Edge.joint] at he
    · exact hFreshJ ((Option.some.inj (hAddress.symm.trans he)) ▸ hj)
  obtain ⟨depth,hAt,hTimed,hLeaves,hDepth⟩ := hWindow.install m.indexed m.timed hUniqueJoints hFreshJ
    (by simp [Edge.joint]) (by simp [Edge.joint])
  obtain ⟨target,hLocate⟩ := hWindow.locate
  obtain ⟨changed,hEdit⟩ := hLocate.context hUniqueJoints (by simp [Edge.joint]) (.fork a (.leaf a) target)
  have hSub := hLocate.subshape m.indexed
  have hSubLinks := hLocate.backlinked m.backlinks
  have hOutside := hLocate.slot_outside hUniqueJoints (by simp [Edge.joint])
  have hAtEdit := m.indexed.edit_insert hEdit hSub hSlotFresh hOutside (by simp [Edge.joint]) hFreshJ
  have hBack := m.backlinks.edit_insert hEdit hSub hSubLinks hNodes (hLocate.nodes_nodup hNodes) hFreshJoint hFreshLeaf
  rw [hAtEdit.shape_unique hAt] at hBack
  refine ⟨⟨m.shape.graftUpper a depth,hAt,hBack,hTimed,?_,?_,?_,?_⟩⟩
  · simp [hLeaves,m.leaves]
  · exact (m.shape.graftUpper_nodes a depth hDepth).trans (m.nodes.cons (.leaf a) |>.cons (.joint a))
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [hAgrees]
    · have hNe : i ≠ a := fun he => hFresh (he ▸ hi)
      simp [hNe,m.stops i hi]
  · intro i hi
    have hNe : i ≠ a := fun he => hi (he ▸ List.mem_cons_self)
    have hOld : i ∉ ordered := fun he => hi (List.mem_cons_of_mem _ he)
    simp [hNe,m.unused_stops i hOld]

end ConvexLean.EmptyTriangleClockwiseIndex
