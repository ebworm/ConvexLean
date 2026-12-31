import ConvexLean.PolygonMeshTraversalCuts

/-! The two actual child slots partition the entered dual component after
removing its first face. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal.MeshTraversalCuts

noncomputable section

variable {n faces : ℕ} {P : Input n} {T : RawTriangles n faces}

private def childCut (D : MeshTraversalCuts T) (hMesh : T.Conforming P)
    {e : Entry faces} {k : Fin 3} {f : Entry faces}
    (hLink : (buildLinks T).get (Entry.address ⟨e.face,k⟩) = some f) :
    DirectedDualCut T.dualAdjacent e.face f.face :=
  D.cut f ⟨e.face,k⟩ (T.buildLinks_reciprocal hMesh hLink)

private theorem child_faceSet_iff (D : MeshTraversalCuts T) (hMesh : T.Conforming P)
    {e : Entry faces} {k : Fin 3} {f : Entry faces}
    (hLink : (buildLinks T).get (Entry.address ⟨e.face,k⟩) = some f) (i : Fin faces) :
    i ∈ D.faceSet (some f) ↔ (D.childCut hMesh hLink).side i = true := by
  rw [D.mem_faceSet,D.side_some (T.buildLinks_reciprocal hMesh hLink)]
  rfl

private theorem child_faceSet_subset (D : MeshTraversalCuts T)
    (hGP : Projection.GeneralPosition P) (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hConnected : ∀ i j, Relation.ReflTransGen T.dualAdjacent i j)
    {e : Entry faces} {k : Fin 3} (hSlot : k ≠ e.incoming) {f : Entry faces}
    (hLink : (buildLinks T).get (Entry.address ⟨e.face,k⟩) = some f) :
    D.faceSet (some f) ⊆ D.faceSet (some e) := by
  intro i hi
  cases hParent : (buildLinks T).get e.address with
  | none =>
    rw [D.faceSet_of_boundary hParent]
    exact Finset.mem_univ i
  | some parent =>
    have hf : f.face ≠ parent.face := by
      intro hSame
      obtain ⟨hSlots,_⟩ := T.link_slots_eq_of_same_neighbor hGP hCW hMesh
        (a := ⟨e.face,k⟩) (b := e) rfl hSame hLink hParent
      exact hSlot (congrArg Entry.incoming hSlots)
    have hChildAdj : T.dualAdjacent e.face f.face := link_adjacent hMesh (e := ⟨e.face,k⟩) hLink
    have hFar := (D.child_faceSet_iff hMesh hLink i).mp hi
    have hSide := (D.childCut hMesh hLink).far_avoids_other_branch hConnected
      (D.cut e parent hParent).reverse hf hChildAdj hFar
    have hSide' : (D.cut e parent hParent).side i = true := by
      change Bool.not ((D.cut e parent hParent).side i) = false at hSide
      simpa only [Bool.not_eq_false_eq_eq_true] using hSide
    exact D.mem_faceSet.mpr ((D.side_some hParent).symm ▸ hSide')

private theorem child_faceSet_excludes_entry (D : MeshTraversalCuts T) (hMesh : T.Conforming P)
    {e : Entry faces} {k : Fin 3} {f : Entry faces}
    (hLink : (buildLinks T).get (Entry.address ⟨e.face,k⟩) = some f) :
    e.face ∉ D.faceSet (some f) := by
  intro h
  exact Bool.false_ne_true ((D.childCut hMesh hLink).source_near.symm.trans
    ((D.child_faceSet_iff hMesh hLink e.face).mp h))

private theorem entry_index_cases (k a : Fin 3) :
    k = a ∨ k = finRotate 3 (finRotate 3 a) ∨ k = finRotate 3 a := by
  fin_cases k <;> fin_cases a <;> decide

private theorem remaining_face_mem_child (D : MeshTraversalCuts T)
    (hMesh : T.Conforming P) (hConnected : ∀ i j, Relation.ReflTransGen T.dualAdjacent i j)
    {e : Entry faces} {i : Fin faces} (hNe : i ≠ e.face) (hi : i ∈ D.faceSet (some e)) :
    i ∈ D.faceSet ((buildDirectory T).out.find e).left ∪
      D.faceSet ((buildDirectory T).out.find e).right := by
  obtain ⟨u,hAdj,hu,hPath⟩ := DirectedDualCut.reaches_through_neighbor (hConnected e.face i) hNe
  obtain ⟨k,l,hLink⟩ := (T.dualAdjacent_iff_buildLinks hMesh).mp hAdj
  let f : Entry faces := ⟨u,l⟩
  have hFar : (D.childCut hMesh (e := e) (f := f) hLink).side i = true :=
    (D.childCut hMesh (e := e) (f := f) hLink).far_along_walk hPath
      (D.childCut hMesh (e := e) (f := f) hLink).target_far
  have hChild : i ∈ D.faceSet (some f) := (D.child_faceSet_iff hMesh (e := e) (f := f) hLink i).mpr hFar
  obtain ⟨_,hLeft,hRight⟩ := T.buildDirectory_lookup e
  rcases entry_index_cases k e.incoming with rfl | rfl | rfl
  · have hEnter : (buildLinks T).get e.address = some f := by
      have hEq : (⟨e.face,e.incoming⟩ : Entry faces) = e := by cases e; rfl
      simpa only [hEq] using hLink
    have hOwn : (D.cut e f hEnter).side i = true := D.side_some hEnter ▸ D.mem_faceSet.mp hi
    have hAway : (D.cut e f hEnter).reverse.side i = true :=
      (D.cut e f hEnter).reverse.far_along_walk hPath (D.cut e f hEnter).reverse.target_far
    change Bool.not ((D.cut e f hEnter).side i) = true at hAway
    rw [hOwn] at hAway
    contradiction
  · exact Finset.mem_union_left _ ((hLeft.trans hLink).symm ▸ hChild)
  · exact Finset.mem_union_right _ ((hRight.trans hLink).symm ▸ hChild)

theorem face_partition (D : MeshTraversalCuts T)
    (hGP : Projection.GeneralPosition P) (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hConnected : ∀ i j, Relation.ReflTransGen T.dualAdjacent i j) (e : Entry faces) :
    let row := (buildDirectory T).out.find e
    Disjoint (D.faceSet row.left) (D.faceSet row.right) ∧
      e.face ∉ D.faceSet row.left ∪ D.faceSet row.right ∧
      D.faceSet (some e) = insert e.face (D.faceSet row.left ∪ D.faceSet row.right) := by
  let row := (buildDirectory T).out.find e
  let left := finRotate 3 (finRotate 3 e.incoming)
  let right := finRotate 3 e.incoming
  have hSlots : left ≠ e.incoming ∧ right ≠ e.incoming := by
    have hs (k : Fin 3) : finRotate 3 (finRotate 3 k) ≠ k ∧ finRotate 3 k ≠ k := by
      fin_cases k <;> decide
    exact hs e.incoming
  obtain ⟨_,hLeft,hRight⟩ := T.buildDirectory_lookup e
  have hLeftRead {f : Entry faces} (h : row.left = some f) :
      (buildLinks T).get (Entry.address ⟨e.face,left⟩) = some f := hLeft.symm.trans h
  have hRightRead {f : Entry faces} (h : row.right = some f) :
      (buildLinks T).get (Entry.address ⟨e.face,right⟩) = some f := hRight.symm.trans h
  change Disjoint (D.faceSet row.left) (D.faceSet row.right) ∧
    e.face ∉ D.faceSet row.left ∪ D.faceSet row.right ∧
    D.faceSet (some e) = insert e.face (D.faceSet row.left ∪ D.faceSet row.right)
  refine ⟨?_,?_,?_⟩
  · cases hl : row.left with
    | none => simp [faceSet]
    | some l =>
      cases hr : row.right with
      | none => simp [faceSet]
      | some r =>
        apply Finset.disjoint_left.mpr
        intro i hi hj
        let hlCut := D.childCut hMesh (e := e) (hLeftRead hl)
        let hrCut := D.childCut hMesh (e := e) (hRightRead hr)
        have hNe := T.buildDirectory_children_faces_apart hGP hCW hMesh hl hr
        have hAdj : T.dualAdjacent e.face l.face := link_adjacent hMesh (e := ⟨e.face,left⟩) (hLeftRead hl)
        have hlf : hlCut.side i = true := (D.child_faceSet_iff hMesh (e := e) (hLeftRead hl) i).mp hi
        have hrf : hrCut.side i = true := (D.child_faceSet_iff hMesh (e := e) (hRightRead hr) i).mp hj
        exact Bool.false_ne_true ((hlCut.far_avoids_other_branch hConnected hrCut hNe hAdj hlf).symm.trans hrf)
  · have hAvoid (child : Option (Entry faces))
        (hRead : ∀ f, child = some f → ∃ k : Fin 3, (buildLinks T).get (Entry.address ⟨e.face,k⟩) = some f) :
        e.face ∉ D.faceSet child := by
      cases child with
      | none => simp [faceSet]
      | some f =>
        obtain ⟨k,hLink⟩ := hRead f rfl
        exact D.child_faceSet_excludes_entry hMesh (e := e) hLink
    exact fun h => (Finset.mem_union.mp h).elim
      (hAvoid row.left (fun _ h => ⟨left,hLeftRead h⟩))
      (hAvoid row.right (fun _ h => ⟨right,hRightRead h⟩))
  · have hSub (child : Option (Entry faces))
        (hRead : ∀ f, child = some f →
          ∃ k : Fin 3, k ≠ e.incoming ∧ (buildLinks T).get (Entry.address ⟨e.face,k⟩) = some f) :
        D.faceSet child ⊆ D.faceSet (some e) := by
      cases child with
      | none => simp [faceSet]
      | some f =>
        obtain ⟨k,hIndex,hLink⟩ := hRead f rfl
        exact D.child_faceSet_subset hGP hCW hMesh hConnected hIndex hLink
    apply Finset.Subset.antisymm
    · intro i hi
      by_cases h : i = e.face
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (D.remaining_face_mem_child hMesh hConnected h hi)
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact D.entry_mem_faceSet e
      · exact (Finset.mem_union.mp hi).elim
          (fun h => hSub row.left (fun _ hh => ⟨left,hSlots.1,hLeftRead hh⟩) h)
          (fun h => hSub row.right (fun _ hh => ⟨right,hSlots.2,hRightRead hh⟩) h)

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal.MeshTraversalCuts
