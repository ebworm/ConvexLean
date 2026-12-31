import ConvexLean.EmptyTriangleClockwiseLocate

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat}

def Shape.node : Shape n → Node n
  | .dummy => .dummy
  | .leaf i => .leaf i
  | .fork i _ _ => .joint i

def Shape.nodes : Shape n → List (Node n)
  | .dummy => [.dummy]
  | .leaf i => [.leaf i]
  | .fork i upper lower => .joint i::upper.nodes++lower.nodes

theorem Shape.node_mem (shape : Shape n) : shape.node ∈ shape.nodes := by
  cases shape <;> simp [Shape.node,Shape.nodes]

theorem At.child_eq_node {t : Index n} {edge : Edge n} {line : Option (Fin n)} {shape : Shape n}
    (hAt : At t edge line shape) : t.child edge = shape.node := by
  cases hAt with
  | dummy h | leaf h | fork h _ _ _ => exact h

def Backlinked (t : Index n) : Edge n → Shape n → Prop
  | edge,.dummy => t.parent .dummy = edge
  | edge,.leaf i => t.parent (.leaf i) = edge
  | edge,.fork i upper lower => t.parent (.joint i) = edge ∧
      Backlinked t (.upper i) upper ∧ Backlinked t (.lower i) lower

theorem Backlinked.parent_eq {t : Index n} {edge : Edge n} {shape : Shape n} (h : Backlinked t edge shape) :
    t.parent shape.node = edge := by
  cases shape with
  | dummy | leaf => exact h
  | fork => exact h.1

theorem Locate.backlinked {slot edge : Edge n} {stop line : Option (Fin n)} {target shape : Shape n}
    (h : Locate slot stop target edge line shape) {t : Index n} (hLinks : Backlinked t edge shape) :
    Backlinked t slot target := by
  induction h with
  | here => exact hLinks
  | upper _ ih => exact ih hLinks.2.1
  | lower _ ih => exact ih hLinks.2.2

theorem Backlinked.move_root {t other : Index n} {edge newEdge : Edge n} {shape : Shape n}
    (hLinks : Backlinked t edge shape) (hRoot : other.parent shape.node = newEdge)
    (hDistinct : shape.nodes.Nodup)
    (hSame : ∀ node ∈ shape.nodes, node ≠ shape.node → other.parent node = t.parent node) :
    Backlinked other newEdge shape := by
  induction shape generalizing edge newEdge with
  | dummy | leaf => exact hRoot
  | fork i upper lower ihU ihL =>
    obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨hNdU,hNdL,_⟩ := List.nodup_append.mp hRest
    have hUp (node : Node n) (hn : node ∈ upper.nodes) : other.parent node = t.parent node :=
      hSame node (by simp [Shape.nodes,hn]) (fun he => hNot (List.mem_append_left _ (by simpa only [he,Shape.node] using hn)))
    have hLow (node : Node n) (hn : node ∈ lower.nodes) : other.parent node = t.parent node :=
      hSame node (by simp [Shape.nodes,hn]) (fun he => hNot (List.mem_append_right _ (by simpa only [he,Shape.node] using hn)))
    exact ⟨hRoot,ihU hLinks.2.1 ((hUp _ upper.node_mem).trans hLinks.2.1.parent_eq) hNdU (fun j hj _ => hUp j hj),
      ihL hLinks.2.2 ((hLow _ lower.node_mem).trans hLinks.2.2.parent_eq) hNdL (fun j hj _ => hLow j hj)⟩

theorem Backlinked.unaffected {t other : Index n} {edge : Edge n} {shape : Shape n}
    (hLinks : Backlinked t edge shape) (hSame : ∀ node ∈ shape.nodes, other.parent node = t.parent node) :
    Backlinked other edge shape := by
  induction shape generalizing edge with
  | dummy => exact (hSame .dummy (by simp [Shape.nodes])).trans hLinks
  | leaf i => exact (hSame (.leaf i) (by simp [Shape.nodes])).trans hLinks
  | fork i u l ihU ihL =>
    exact ⟨(hSame _ (by simp [Shape.nodes])).trans hLinks.1,
      ihU hLinks.2.1 (fun j hj => hSame j (by simp [Shape.nodes,hj])),
      ihL hLinks.2.2 (fun j hj => hSame j (by simp [Shape.nodes,hj]))⟩

theorem EditContext.nodes_subset {slot edge : Edge n} {stop line : Option (Fin n)} {before after old new : Shape n}
    (hEdit : EditContext slot stop old new edge line before after) : old.nodes ⊆ before.nodes := by
  induction hEdit with
  | here => exact fun _ h => h
  | upper _ _ _ _ ih | lower _ _ _ _ ih =>
    intro j hj
    have he := ih hj
    simp [Shape.nodes,he]

theorem Backlinked.edit {t other : Index n} {edge slot : Edge n} {line stop : Option (Fin n)}
    {before after old new : Shape n}
    (hOld : Backlinked t edge before) (hEdit : EditContext slot stop old new edge line before after)
    (hLocal : Backlinked other slot new) (hDistinct : before.nodes.Nodup)
    (hParent : ∀ node ∈ before.nodes, node ∉ old.nodes → other.parent node = t.parent node) :
    Backlinked other edge after := by
  induction hEdit with
  | here => exact hLocal
  | upper hEdit hEdge hSibling hJoints ih =>
    rename_i edge line i upper newUpper lower
    obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨hNdU,hNdL,hSep⟩ := List.nodup_append.mp hRest
    have hRoot := hParent (.joint i) (by simp [Shape.nodes])
      (fun hj => hNot (List.mem_append_left _ (hEdit.nodes_subset hj)))
    refine ⟨hRoot.trans hOld.1,ih hOld.2.1 hNdU (fun j hj hj' => hParent j (by simp [Shape.nodes,hj]) hj'),?_⟩
    exact hOld.2.2.unaffected (fun j hj => hParent j (by simp [Shape.nodes,hj])
      (fun hOld => hSep j (hEdit.nodes_subset hOld) j hj rfl))
  | lower hEdit hEdge hSibling hJoints ih =>
    rename_i edge line i upper lower newLower
    obtain ⟨hNot,hRest⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨hNdU,hNdL,hSep⟩ := List.nodup_append.mp hRest
    have hRoot := hParent (.joint i) (by simp [Shape.nodes])
      (fun hj => hNot (List.mem_append_right _ (hEdit.nodes_subset hj)))
    refine ⟨hRoot.trans hOld.1,?_,ih hOld.2.2 hNdL (fun j hj hj' => hParent j (by simp [Shape.nodes,hj]) hj')⟩
    exact hOld.2.1.unaffected (fun j hj => hParent j (by simp [Shape.nodes,hj])
      (fun hOld => hSep j hj j (hEdit.nodes_subset hOld) rfl))

theorem Backlinked.removeReady {t : Index n} {edge slot : Edge n} {line : Option (Fin n)}
    {before after : Shape n} {a b : Fin n}
    (hShape : Backlinked t edge before) (hSlot : t.parent (.joint a) = slot)
    (hDistinct : before.nodes.Nodup)
    (hEdit : EditContext slot (some b) (.fork a (.leaf a) (.leaf b)) (.leaf b) edge line before after) :
    Backlinked (t.removeReady a b) edge after := by
  rw [Index.removeReady,hSlot]
  refine hShape.edit hEdit (show Backlinked (t.rewire slot (.leaf b)) slot (.leaf b) from by
    change (t.rewire slot (.leaf b)).parent (.leaf b) = slot
    simp) hDistinct ?_
  intro node hn hOther
  have ht : node ≠ .leaf b := fun he => hOther (by simp [Shape.nodes,he])
  simp [ht]

private theorem Index.parent_setStop (t : Index n) (a : Fin n) (stop : Option (Fin n)) (read : Node n) :
    ({t with joints := EmptyTriangleDualSweep.setAt t.joints a {t.joints.get a with stop := stop}} : Index n).parent read =
      t.parent read := by
  cases read <;> simp [Index.parent]; split <;> first | rfl | subst_vars; rfl

@[simp] theorem Index.parent_insert (t : Index n) (edge : Edge n) (node : Node n) (a : Fin n) (stop : Option (Fin n)) :
    (t.insert edge a stop).parent node =
      if node = t.child edge then .lower a
      else if node = .leaf a then .upper a
      else if node = .joint a then edge else t.parent node := by
  simp only [Index.insert,Index.parent_rewire,Index.parent_setStop]

theorem Locate.nodes_nodup {slot edge : Edge n} {stop line : Option (Fin n)} {target shape : Shape n}
    (h : Locate slot stop target edge line shape) (hDistinct : shape.nodes.Nodup) : target.nodes.Nodup := by
  induction h with
  | here => exact hDistinct
  | upper h ih => exact ih (List.nodup_append.mp (List.nodup_cons.mp hDistinct).2).1
  | lower h ih => exact ih (List.nodup_append.mp (List.nodup_cons.mp hDistinct).2).2.1

theorem Backlinked.insert_here {t : Index n} {edge : Edge n} {line : Option (Fin n)} {shape : Shape n}
    (hAt : At t edge line shape) (hLinks : Backlinked t edge shape) (a : Fin n)
    (hUnique : shape.nodes.Nodup) (hFreshJoint : Node.joint a ∉ shape.nodes) (hFreshLeaf : Node.leaf a ∉ shape.nodes) :
    Backlinked (t.insert edge a line) edge (.fork a (.leaf a) shape) := by
  have hChild := hAt.child_eq_node
  have hJoint : Node.joint a ≠ shape.node := fun h => hFreshJoint (by simpa only [h] using shape.node_mem)
  have hLeaf : Node.leaf a ≠ shape.node := fun h => hFreshLeaf (by simpa only [h] using shape.node_mem)
  refine ⟨by simp [hChild,hJoint],by simp [Backlinked,hChild,hLeaf],hLinks.move_root (by simp [hChild]) hUnique ?_⟩
  intro j hj hDiff
  have hJ : j ≠ .joint a := fun h => hFreshJoint (h ▸ hj)
  have hL : j ≠ .leaf a := fun h => hFreshLeaf (h ▸ hj)
  simp [hChild,hDiff,hJ,hL]

theorem Backlinked.edit_insert {t : Index n} {edge slot : Edge n} {line stop : Option (Fin n)}
    {before after old : Shape n} {a : Fin n}
    (hOld : Backlinked t edge before)
    (hEdit : EditContext slot stop old (.fork a (.leaf a) old) edge line before after)
    (hAt : At t slot stop old) (hSub : Backlinked t slot old)
    (hDistinct : before.nodes.Nodup) (hSubDistinct : old.nodes.Nodup)
    (hFreshJoint : Node.joint a ∉ before.nodes) (hFreshLeaf : Node.leaf a ∉ before.nodes) :
    Backlinked (t.insert slot a stop) edge after := by
  refine hOld.edit hEdit (hSub.insert_here hAt a hSubDistinct
    (fun h => hFreshJoint (hEdit.nodes_subset h)) (fun h => hFreshLeaf (hEdit.nodes_subset h))) hDistinct ?_
  intro j hj hNot
  have hJ : j ≠ .joint a := fun h => hFreshJoint (h ▸ hj)
  have hL : j ≠ .leaf a := fun h => hFreshLeaf (h ▸ hj)
  have hNotRoot : j ≠ t.child slot := by
    rw [hAt.child_eq_node]
    intro he
    exact hNot (he.symm ▸ old.node_mem)
  simp [hNotRoot,hL,hJ]

end ConvexLean.EmptyTriangleClockwiseIndex
