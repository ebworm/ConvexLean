import ConvexLean.EmptyTriangleClockwisePath

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat}

@[simp] theorem Index.child_writeParent (t : Index n) (edge read : Edge n) (node : Node n) :
    (t.writeParent edge node).child read = t.child read := by
  cases node <;> cases read <;> simp [Index.child,Index.writeParent] <;> split <;> first | rfl | subst_vars; rfl

@[simp] theorem Index.child_writeChild (t : Index n) (edge read : Edge n) (node : Node n) :
    (t.writeChild node edge).child read = if read = edge then node else t.child read := by
  cases edge <;> cases read <;> simp [Index.child,Index.writeChild] <;> split <;> first | rfl | subst_vars; rfl

@[simp] theorem Index.child_rewire (t : Index n) (edge read : Edge n) (node : Node n) :
    (t.rewire edge node).child read = if read = edge then node else t.child read := by
  simp [Index.rewire]

@[simp] theorem Index.parent_writeChild (t : Index n) (edge : Edge n) (node selected : Node n) :
    (t.writeChild node edge).parent selected = t.parent selected := by
  cases edge <;> cases selected <;> simp [Index.parent,Index.writeChild] <;> split <;> first | rfl | subst_vars; rfl

@[simp] theorem Index.parent_writeParent (t : Index n) (edge : Edge n) (node selected : Node n) :
    (t.writeParent edge node).parent selected = if selected = node then edge else t.parent selected := by
  cases node <;> cases selected <;> simp [Index.parent,Index.writeParent]; split <;> rfl

@[simp] theorem Index.parent_rewire (t : Index n) (edge : Edge n) (node selected : Node n) :
    (t.rewire edge node).parent selected = if selected = node then edge else t.parent selected := by
  simp [Index.rewire]

@[simp] theorem Index.stop_writeChild (t : Index n) (edge : Edge n) (node : Node n) (i : Fin n) :
    ((t.writeChild node edge).joints.get i).stop = (t.joints.get i).stop := by
  cases edge <;> simp [Index.writeChild] <;> split <;> first | rfl | subst_vars; rfl

@[simp] theorem Index.stop_writeParent (t : Index n) (edge : Edge n) (node : Node n) (i : Fin n) :
    ((t.writeParent edge node).joints.get i).stop = (t.joints.get i).stop := by
  cases node <;> simp [Index.writeParent]; split <;> first | rfl | subst_vars; rfl

@[simp] theorem Index.stop_rewire (t : Index n) (edge : Edge n) (node : Node n) (i : Fin n) :
    ((t.rewire edge node).joints.get i).stop = (t.joints.get i).stop := by
  simp [Index.rewire]

def Shape.joints : Shape n → List (Fin n)
  | .dummy | .leaf _ => []
  | .fork i upper lower => i::upper.joints++lower.joints

def Edge.joint : Edge n → Option (Fin n)
  | .root => none
  | .upper i | .lower i => some i

theorem At.move_root {t other : Index n} {edge newEdge : Edge n} {line : Option (Fin n)}
    {shape : Shape n} (hShape : At t edge line shape)
    (hRoot : other.child newEdge = t.child edge)
    (hChildren : ∀ i ∈ shape.joints,
      other.child (.upper i) = t.child (.upper i) ∧ other.child (.lower i) = t.child (.lower i))
    (hStops : ∀ i ∈ shape.joints, (other.joints.get i).stop = (t.joints.get i).stop) :
    At other newEdge line shape := by
  induction hShape generalizing newEdge with
  | dummy h => exact .dummy (hRoot.trans h)
  | leaf h => exact .leaf (hRoot.trans h)
  | fork hChild hStop hUpper hLower ihU ihL =>
    rename_i edge i line u l
    have hi : i ∈ (Shape.fork i u l).joints := by simp [Shape.joints]
    refine .fork (hRoot.trans hChild) ((hStops i hi).trans hStop)
      (ihU (hChildren i hi).1 ?_ ?_) (ihL (hChildren i hi).2 ?_ ?_)
    all_goals intro j hj; first | apply hChildren | apply hStops
    all_goals simp [Shape.joints,hj]

private theorem Index.child_setStop (t : Index n) (a : Fin n) (stop : Option (Fin n)) (read : Edge n) :
    ({t with joints := EmptyTriangleDualSweep.setAt t.joints a {t.joints.get a with stop := stop}} : Index n).child read =
      t.child read := by
  cases read <;> simp [Index.child] <;> split <;> first | rfl | subst_vars; rfl

@[simp] theorem Index.child_insert (t : Index n) (edge read : Edge n) (a : Fin n) (stop : Option (Fin n)) :
    (t.insert edge a stop).child read =
      if read = .lower a then t.child edge
      else if read = .upper a then .leaf a
      else if read = edge then .joint a else t.child read := by
  simp only [Index.insert,Index.child_rewire,Index.child_setStop]

@[simp] theorem Index.stop_insert (t : Index n) (edge : Edge n) (a i : Fin n) (stop : Option (Fin n)) :
    ((t.insert edge a stop).joints.get i).stop = if i = a then stop else (t.joints.get i).stop := by
  simp only [Index.insert,Index.stop_rewire,EmptyTriangleDualSweep.get_setAt]
  split <;> rfl

theorem At.insert_here {t : Index n} {edge : Edge n} {line : Option (Fin n)} {shape : Shape n}
    (hShape : At t edge line shape) (a : Fin n) (hSlot : edge.joint ≠ some a)
    (hFresh : a ∉ shape.joints) (hOutside : ∀ j ∈ shape.joints, edge.joint ≠ some j) :
    At (t.insert edge a line) edge line (.fork a (.leaf a) shape) := by
  have hUpper : edge ≠ .upper a := fun he => hSlot (congrArg Edge.joint he)
  have hLower : edge ≠ .lower a := fun he => hSlot (congrArg Edge.joint he)
  refine .fork (by simp [hUpper,hLower]) (by simp) (.leaf (by simp)) ?_
  refine hShape.move_root (by simp) ?_ ?_
  · intro j hj
    have hNe : j ≠ a := fun he => hFresh (he ▸ hj)
    have hUp : .upper j ≠ edge := fun he => (hOutside j hj) (congrArg Edge.joint he).symm
    have hLo : .lower j ≠ edge := fun he => (hOutside j hj) (congrArg Edge.joint he).symm
    simp [hNe,hUp,hLo]
  · intro j hj
    have hNe : j ≠ a := fun he => hFresh (he ▸ hj)
    simp [hNe]

theorem At.rewire_disjoint {t : Index n} {edge altered : Edge n} {line : Option (Fin n)}
    {shape : Shape n} (hShape : At t edge line shape) (node : Node n)
    (hEdge : edge ≠ altered)
    (hJoints : ∀ i ∈ shape.joints, altered.joint ≠ some i) :
    At (t.rewire altered node) edge line shape := by
  induction hShape with
  | dummy h => exact .dummy (by simp [hEdge,h])
  | leaf h => exact .leaf (by simp [hEdge,h])
  | fork hChild hStop hUpper hLower ihU ihL =>
    rename_i edge i line u l
    have hAway := hJoints i (by simp [Shape.joints])
    have hUp : Edge.upper i ≠ altered := fun h => hAway (congrArg Edge.joint h).symm
    have hLo : Edge.lower i ≠ altered := fun h => hAway (congrArg Edge.joint h).symm
    exact .fork (by simp [hEdge,hChild]) (by simpa using hStop)
      (ihU hUp (fun j hj => hJoints j (by simp [Shape.joints,hj])))
      (ihL hLo (fun j hj => hJoints j (by simp [Shape.joints,hj])))

/-- The address of a single change and its unchanged sibling subtrees
    along a represented root-to-edge path. -/
inductive EditContext (slot : Edge n) (stop : Option (Fin n)) (old new : Shape n) :
    Edge n → Option (Fin n) → Shape n → Shape n → Prop where
  | here : EditContext slot stop old new slot stop old new
  | upper {edge line i oldUpper newUpper lower} :
      EditContext slot stop old new (.upper i) (some i) oldUpper newUpper →
      edge ≠ slot → Edge.lower i ≠ slot → (∀ j ∈ lower.joints, slot.joint ≠ some j) →
      EditContext slot stop old new edge line (.fork i oldUpper lower) (.fork i newUpper lower)
  | lower {edge line i upper oldLower newLower} :
      EditContext slot stop old new (.lower i) line oldLower newLower →
      edge ≠ slot → Edge.upper i ≠ slot → (∀ j ∈ upper.joints, slot.joint ≠ some j) →
      EditContext slot stop old new edge line (.fork i upper oldLower) (.fork i upper newLower)

theorem At.edit_rewire {t : Index n} {edge slot : Edge n} {line stop : Option (Fin n)}
    {before after old new : Shape n} {node : Node n}
    (hOld : At t edge line before) (hEdit : EditContext slot stop old new edge line before after)
    (hLocal : At (t.rewire slot node) slot stop new) : At (t.rewire slot node) edge line after := by
  induction hEdit with
  | here => exact hLocal
  | upper hEdit hEdge hSibling hJoints ih =>
    cases hOld with
    | fork hChild hStop hUpper hLower =>
      exact .fork (by simp [hEdge,hChild]) (by simpa using hStop)
        (ih hUpper) (hLower.rewire_disjoint node hSibling hJoints)
  | lower hEdit hEdge hSibling hJoints ih =>
    cases hOld with
    | fork hChild hStop hUpper hLower =>
      exact .fork (by simp [hEdge,hChild]) (by simpa using hStop)
        (hUpper.rewire_disjoint node hSibling hJoints) (ih hLower)

theorem At.removeReady {t : Index n} {edge slot : Edge n} {line : Option (Fin n)}
    {before after : Shape n} {a b : Fin n}
    (hShape : At t edge line before) (hSlot : t.parent (.joint a) = slot)
    (hEdit : EditContext slot (some b) (.fork a (.leaf a) (.leaf b)) (.leaf b) edge line before after) :
    At (t.removeReady a b) edge line after := by
  rw [Index.removeReady,hSlot]
  exact hShape.edit_rewire hEdit (.leaf (by simp))

theorem At.insert_disjoint {t : Index n} {edge slot : Edge n} {line stop : Option (Fin n)}
    {shape : Shape n} {a : Fin n} (hShape : At t edge line shape)
    (hEdge : edge ≠ slot) (hRootFresh : edge.joint ≠ some a)
    (hJoints : ∀ j ∈ shape.joints, slot.joint ≠ some j) (hFresh : a ∉ shape.joints) :
    At (t.insert slot a stop) edge line shape := by
  have hUpper : edge ≠ .upper a := fun he => hRootFresh (congrArg Edge.joint he)
  have hLower : edge ≠ .lower a := fun he => hRootFresh (congrArg Edge.joint he)
  refine hShape.move_root (by simp [hEdge,hUpper,hLower]) ?_ ?_
  · intro j hj
    have hNe : j ≠ a := fun he => hFresh (he ▸ hj)
    have hUp : .upper j ≠ slot := fun he => (hJoints j hj) (congrArg Edge.joint he).symm
    have hLo : .lower j ≠ slot := fun he => (hJoints j hj) (congrArg Edge.joint he).symm
    simp [hNe,hUp,hLo]
  · intro j hj
    have hNe : j ≠ a := fun he => hFresh (he ▸ hj)
    simp [hNe]

theorem At.edit_insert {t : Index n} {edge slot : Edge n} {line stop : Option (Fin n)}
    {before after old : Shape n} {a : Fin n}
    (hOld : At t edge line before)
    (hEdit : EditContext slot stop old (.fork a (.leaf a) old) edge line before after)
    (hLocal : At t slot stop old) (hSlot : slot.joint ≠ some a)
    (hOutside : ∀ j ∈ old.joints, slot.joint ≠ some j)
    (hRootFresh : edge.joint ≠ some a) (hFresh : a ∉ before.joints) :
    At (t.insert slot a stop) edge line after := by
  induction hEdit with
  | here => exact hLocal.insert_here a hSlot hFresh hOutside
  | upper hEdit hEdge hSibling hJoints ih =>
    rename_i edge line i oldUpper newUpper lower
    cases hOld with
    | fork hChild hStop hUpper hLower =>
      have hi : i ≠ a := fun h => hFresh (by simp [Shape.joints,h])
      have hi' : some i ≠ some a := fun h => hi (Option.some.inj h)
      have hU : edge ≠ .upper a := fun h => hRootFresh (congrArg Edge.joint h)
      have hL : edge ≠ .lower a := fun h => hRootFresh (congrArg Edge.joint h)
      exact .fork (by simp [hEdge,hU,hL,hChild]) (by simp [hi,hStop])
        (ih hUpper hi' (fun h => hFresh (by simp [Shape.joints,h])))
        (hLower.insert_disjoint hSibling hi' hJoints (fun h => hFresh (by simp [Shape.joints,h])))
  | lower hEdit hEdge hSibling hJoints ih =>
    rename_i edge line i upper oldLower newLower
    cases hOld with
    | fork hChild hStop hUpper hLower =>
      have hi : i ≠ a := fun h => hFresh (by simp [Shape.joints,h])
      have hi' : some i ≠ some a := fun h => hi (Option.some.inj h)
      have hU : edge ≠ .upper a := fun h => hRootFresh (congrArg Edge.joint h)
      have hL : edge ≠ .lower a := fun h => hRootFresh (congrArg Edge.joint h)
      exact .fork (by simp [hEdge,hU,hL,hChild]) (by simp [hi,hStop])
        (hUpper.insert_disjoint hSibling hi' hJoints (fun h => hFresh (by simp [Shape.joints,h])))
        (ih hLower hi' (fun h => hFresh (by simp [Shape.joints,h])))

end ConvexLean.EmptyTriangleClockwiseIndex
