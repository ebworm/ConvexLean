import ConvexLean.EmptyTriangleClockwiseBuild

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualBayGeometry (Frontier crossing)

variable {n : Nat} {P : Input n}

inductive LowerRoute (slot : Edge n) (target : Shape n) : Edge n → Shape n → Prop where
  | here : LowerRoute slot target slot target
  | step {edge i upper lower} : LowerRoute slot target (.lower i) lower →
      LowerRoute slot target edge (.fork i upper lower)

theorem LowerRoute.locate {slot edge : Edge n} {target shape : Shape n}
    (h : LowerRoute slot target edge shape) (line : Option (Fin n)) : Locate slot line target edge line shape := by
  induction h with
  | here => exact .here
  | step h ih => exact .lower ih

theorem Locate.carrier_route {slot edge : Edge n} {line : Option (Fin n)} {target shape : Shape n} {b : Fin n}
    (h : Locate slot (some b) target edge line shape) :
    (line = some b ∧ LowerRoute slot target edge shape) ∨
      ∃ turn carrier upper lower,
        Locate turn carrier (.fork b upper lower) edge line shape ∧ LowerRoute slot target (.upper b) upper := by
  induction h with
  | here => exact Or.inl ⟨rfl,.here⟩
  | upper h ih =>
    rcases ih with ⟨he,hRoute⟩ | ⟨turn,carrier,upper,lower,hOuter,hRoute⟩
    · have he' := Option.some.inj he
      subst_vars
      exact Or.inr ⟨_,_,_,_,.here,hRoute⟩
    · exact Or.inr ⟨turn,carrier,upper,lower,.upper hOuter,hRoute⟩
  | lower h ih =>
    rcases ih with ⟨he,hRoute⟩ | ⟨turn,carrier,upper,lower,hOuter,hRoute⟩
    · exact Or.inl ⟨he,.step hRoute⟩
    · exact Or.inr ⟨turn,carrier,upper,lower,.lower hOuter,hRoute⟩

theorem Locate.timed {slot edge : Edge n} {stop line : Option (Fin n)} {target shape : Shape n}
    (h : Locate slot stop target edge line shape) {right : Option ℝ} (hTimed : shape.Timed P line right) :
    ∃ cutRight, target.Timed P stop cutRight := by
  induction h generalizing right with
  | here => exact ⟨right,hTimed⟩
  | upper _ ih => exact ih hTimed.2.1
  | lower _ ih => exact ih hTimed.2.2

theorem ready_upper_stop {F : Frontier P} {a b : Fin n} (hr : F.Ready a b)
    (parents : EmptyTriangleDualSweep.Parents n) (hParents : F.upperParentModel parents) :
    parents.get a = some b := by
  have hAhead : F.ahead a b := by rw [Frontier.ahead,hr.adjacent]; omega
  have hs := hParents a
  cases hStop : parents.get a with
  | none =>
    rw [hStop] at hs
    exact False.elim (hs b hAhead hr.steeper)
  | some p =>
    rw [hStop] at hs
    congr 1
    by_contra hNe
    exact (hr.firstA p hNe (Or.inl ⟨hs.ahead,hs.steeper⟩)).not_ge (hs.first b hAhead hr.steeper)

structure ReadyBranches (shape : Shape n) (a b : Fin n) where
  slot : Edge n
  turn : Edge n
  carrier : Option (Fin n)
  upper : Shape n
  lower : Shape n
  outer : Locate turn carrier (.fork b upper lower) .root none shape
  inner : LowerRoute slot (.fork a (.leaf a) (.leaf b)) (.upper b) upper

theorem Model.ready_branches {t : Index n} {ordered : List (Fin n)} {parents : EmptyTriangleDualSweep.Parents n}
    (m : Model P t ordered parents) {F : Frontier P} {a b : Fin n} (hr : F.Ready a b) (ha : a ∈ ordered)
    (hParents : F.upperParentModel parents) : Nonempty (ReadyBranches m.shape a b) := by
  have hJoint : a ∈ m.shape.joints := by
    rw [← Shape.joint_in_nodes,m.nodes.mem_iff]
    simp [orderedNodes,List.mem_flatMap,ha]
  obtain ⟨slot,carrier,upper,lower,hLoc⟩ := Locate.find_joint hJoint .root none
  have hShape := hLoc.subshape m.indexed
  have hc : carrier = some b := by
    cases hShape with
    | fork hChild hStop hUpper hLower =>
      exact hStop.symm.trans ((m.stops a ha).trans (ready_upper_stop hr parents hParents))
  subst carrier
  obtain ⟨right,hTime⟩ := hLoc.timed m.timed
  have hStops (i j) (h : (t.joints.get i).stop = some j) : F.UpperStop i j := by
    have hi : i ∈ ordered := by
      by_contra hn
      have he := m.unused_stops i hn
      rw [he] at h
      cases h
    have hp := hParents i
    rw [← m.stops i hi,h] at hp
    exact hp
  obtain ⟨rfl,rfl⟩ := hShape.ready_children hTime hr hStops
  have hFound := hLoc.carrier_route
  obtain ⟨turn,carrier,upper,lower,hOuter,hInner⟩ := hFound.resolve_left (by simp)
  exact ⟨⟨slot,turn,carrier,upper,lower,hOuter,hInner⟩⟩

end ConvexLean.EmptyTriangleClockwiseIndex
