import ConvexLean.EmptyTriangleClockwiseInsert

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat}

/-- A subshape with its actual incoming edge and the line carried there. -/
inductive Locate (slot : Edge n) (stop : Option (Fin n)) (target : Shape n) :
    Edge n → Option (Fin n) → Shape n → Prop where
  | here : Locate slot stop target slot stop target
  | upper {edge line i upper lower} : Locate slot stop target (.upper i) (some i) upper →
      Locate slot stop target edge line (.fork i upper lower)
  | lower {edge line i upper lower} : Locate slot stop target (.lower i) line lower →
      Locate slot stop target edge line (.fork i upper lower)

theorem Locate.subshape {slot edge : Edge n} {stop line : Option (Fin n)} {target shape : Shape n}
    (h : Locate slot stop target edge line shape) {t : Index n} (hAt : At t edge line shape) : At t slot stop target := by
  induction h with
  | here => exact hAt
  | upper h ih => cases hAt with | fork _ _ hU _ => exact ih hU
  | lower h ih => cases hAt with | fork _ _ _ hL => exact ih hL

theorem Locate.join {slot middle edge : Edge n} {stop center line : Option (Fin n)} {target subtree shape : Shape n}
    (hOuter : Locate middle center subtree edge line shape) (hInner : Locate slot stop target middle center subtree) :
    Locate slot stop target edge line shape := by
  induction hOuter with
  | here => exact hInner
  | upper _ ih => exact .upper ih
  | lower _ ih => exact .lower ih

theorem Locate.address {slot edge : Edge n} {stop line : Option (Fin n)} {target shape : Shape n}
    (h : Locate slot stop target edge line shape) : slot = edge ∨ ∃ j ∈ shape.joints, slot.joint = some j := by
  induction h with
  | here => exact Or.inl rfl
  | upper h ih | lower h ih =>
    rename_i edge line i upper lower
    rcases ih with he | ⟨j,hj,hLoc⟩
    · exact Or.inr ⟨i,by simp [Shape.joints],by rw [he]; rfl⟩
    · exact Or.inr ⟨j,by simp [Shape.joints,hj],hLoc⟩

theorem Locate.find_joint {shape : Shape n} {j : Fin n} (hj : j ∈ shape.joints)
    (edge : Edge n) (line : Option (Fin n)) :
    ∃ slot stop upper lower, Locate slot stop (.fork j upper lower) edge line shape := by
  induction shape generalizing edge line with
  | dummy | leaf => simp [Shape.joints] at hj
  | fork i up down ihU ihL =>
    rcases List.mem_cons.mp hj with rfl | hBelow
    · exact ⟨edge,line,up,down,.here⟩
    · rcases List.mem_append.mp hBelow with hU | hL
      · obtain ⟨slot,stop,u,l,h⟩ := ihU hU (.upper i) (some i)
        exact ⟨slot,stop,u,l,.upper h⟩
      · obtain ⟨slot,stop,u,l,h⟩ := ihL hL (.lower i) line
        exact ⟨slot,stop,u,l,.lower h⟩

theorem Locate.context {slot edge : Edge n} {stop line : Option (Fin n)} {target shape : Shape n}
    (h : Locate slot stop target edge line shape) (hDistinct : shape.joints.Nodup)
    (hOutside : ∀ j ∈ shape.joints, edge.joint ≠ some j) (replacement : Shape n) :
    ∃ changed, EditContext slot stop target replacement edge line shape changed := by
  induction h with
  | here => exact ⟨replacement,.here⟩
  | upper h ih =>
    rename_i edge line i upper lower
    obtain ⟨hNoI,hRest⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨hUniU,hUniL,hSep⟩ := List.nodup_append.mp hRest
    have hAway : ∀ j ∈ upper.joints, (Edge.upper i).joint ≠ some j := by
      intro j hj he
      exact hNoI (List.mem_append_left _ ((Option.some.inj he).symm ▸ hj))
    obtain ⟨sub,hSub⟩ := ih hUniU hAway
    have hLoc := h.address
    have hRoot : edge ≠ slot := by
      intro he
      rcases hLoc with hLoc | ⟨j,hj,hLoc⟩
      · exact hOutside i (by simp [Shape.joints]) (by rw [he,hLoc]; rfl)
      · exact hOutside j (by simp [Shape.joints,hj]) (by rwa [he])
    have hSibling : Edge.lower i ≠ slot := by
      intro he
      rcases hLoc with hLoc | ⟨j,hj,hLoc⟩
      · have hBad := he.trans hLoc
        cases hBad
      · have hEq : i = j := Option.some.inj (by simpa [← he,Edge.joint] using hLoc)
        exact hNoI (List.mem_append_left _ (hEq.symm ▸ hj))
    have hJoints : ∀ j ∈ lower.joints, slot.joint ≠ some j := by
      intro j hj he
      rcases hLoc with hLoc | ⟨k,hk,hLoc⟩
      · have hEq : i = j := Option.some.inj (by simpa [hLoc,Edge.joint] using he)
        exact hNoI (List.mem_append_right _ (hEq.symm ▸ hj))
      · exact hSep k hk j hj (Option.some.inj (hLoc.symm.trans he))
    exact ⟨.fork i sub lower,.upper hSub hRoot hSibling hJoints⟩
  | lower h ih =>
    rename_i edge line i upper lower
    obtain ⟨hNoI,hRest⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨hUniU,hUniL,hSep⟩ := List.nodup_append.mp hRest
    have hAway : ∀ j ∈ lower.joints, (Edge.lower i).joint ≠ some j := by
      intro j hj he
      exact hNoI (List.mem_append_right _ ((Option.some.inj he).symm ▸ hj))
    obtain ⟨sub,hSub⟩ := ih hUniL hAway
    have hLoc := h.address
    have hRoot : edge ≠ slot := by
      intro he
      rcases hLoc with hLoc | ⟨j,hj,hLoc⟩
      · exact hOutside i (by simp [Shape.joints]) (by rw [he,hLoc]; rfl)
      · exact hOutside j (by simp [Shape.joints,hj]) (by rwa [he])
    have hSibling : Edge.upper i ≠ slot := by
      intro he
      rcases hLoc with hLoc | ⟨j,hj,hLoc⟩
      · have hBad := he.trans hLoc
        cases hBad
      · have hEq : i = j := Option.some.inj (by simpa [← he,Edge.joint] using hLoc)
        exact hNoI (List.mem_append_right _ (hEq.symm ▸ hj))
    have hJoints : ∀ j ∈ upper.joints, slot.joint ≠ some j := by
      intro j hj he
      rcases hLoc with hLoc | ⟨k,hk,hLoc⟩
      · have hEq : i = j := Option.some.inj (by simpa [hLoc,Edge.joint] using he)
        exact hNoI (List.mem_append_left _ (hEq.symm ▸ hj))
      · exact hSep j hj k hk (Option.some.inj (he.symm.trans hLoc))
    exact ⟨.fork i upper sub,.lower hSub hRoot hSibling hJoints⟩

theorem HitWindow.locate {P : Input n} {a : Fin n} {hit : Hit n} {shape : Shape n} {edge : Edge n}
    {line : Option (Fin n)} {right : Option ℝ} (h : HitWindow P a hit shape edge line right) :
    ∃ target, Locate hit.edge hit.stop target edge line shape := by
  induction h with
  | here hEdge hStop hRight hLeft => exact ⟨_,by rw [hEdge,hStop]; exact .here⟩
  | down h ih =>
    obtain ⟨target,hTarget⟩ := ih
    exact ⟨target,.upper hTarget⟩

end ConvexLean.EmptyTriangleClockwiseIndex
