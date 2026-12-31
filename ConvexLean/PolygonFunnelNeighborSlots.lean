import ConvexLean.PolygonFunnelChildPortals

/-! Two link slots of one face cannot lead to the same neighboring face. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

noncomputable section

variable {n faces : ℕ} {P : Input n}

theorem RawTriangles.buildLinks_reciprocal (T : RawTriangles n faces) (hMesh : T.Conforming P)
    {e f : Entry faces} (h : (buildLinks T).get e.address = some f) :
    (buildLinks T).get f.address = some e := by
  obtain ⟨hne,hShared⟩ := (T.conforming_buildLinks_get hMesh e f).mp h
  exact (T.conforming_buildLinks_get hMesh f e).mpr ⟨hne.symm,hShared.symm⟩

private theorem RawTriangles.slots_eq_of_equal_segments (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hMesh : T.Conforming P) {e f : Entry faces}
    (hFace : e.face = f.face)
    (hEq : segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.occurrence e).second) =
      segment ℝ (P.pt (T.occurrence f).first) (P.pt (T.occurrence f).second)) :
    e = f := by
  let a := (T.occurrence e).first
  let b := (T.occurrence e).second
  let c := (T.occurrence f).first
  let d := (T.occurrence f).second
  have hAB : a ≠ b := by
    intro h
    have hTurn : orient (P.pt a) (P.pt b) (P.pt (T.opposite e)) ≠ 0 :=
      (T.occurrence_turn P e).trans_ne (hMesh.nondegenerate e.face)
    exact hTurn (by rw [h]; simp [orient])
  have hCD : c ≠ d := by
    intro h
    have hTurn : orient (P.pt c) (P.pt d) (P.pt (T.opposite f)) ≠ 0 :=
      (T.occurrence_turn P f).trans_ne (hMesh.nondegenerate f.face)
    exact hTurn (by rw [h]; simp [orient])
  have hc : P.pt c ∈ segment ℝ (P.pt a) (P.pt b) := hEq.symm ▸ left_mem_segment ℝ (P.pt c) (P.pt d)
  have hd : P.pt d ∈ segment ℝ (P.pt a) (P.pt b) := hEq.symm ▸ right_mem_segment ℝ (P.pt c) (P.pt d)
  apply T.same_face_shared_eq hMesh hFace
  apply (EdgeOccurrence.key_eq_iff _ _).mpr
  rcases vertex_or_endpoint hGP hAB (segment_collinear hc) with hC | hC <;>
    rcases vertex_or_endpoint hGP hAB (segment_collinear hd) with hD | hD
  · exact (hCD (hC.trans hD.symm)).elim
  · exact Or.inl (Prod.ext hC.symm hD.symm)
  · exact Or.inr (Prod.ext hD.symm hC.symm)
  · exact (hCD (hC.trans hD.symm)).elim

theorem RawTriangles.link_slots_eq_of_same_neighbor (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {a b u v : Entry faces} (hFace : a.face = b.face) (hNeighbor : u.face = v.face)
    (ha : (buildLinks T).get a.address = some u) (hb : (buildLinks T).get b.address = some v) :
    a = b ∧ u = v := by
  obtain ⟨hau,hA⟩ := (T.conforming_buildLinks_get hMesh a u).mp ha
  obtain ⟨hbv,hB⟩ := (T.conforming_buildLinks_get hMesh b v).mp hb
  have hu : a.face ≠ u.face := fun h => hau (T.same_face_shared_eq hMesh h hA).symm
  have hv : b.face ≠ v.face := fun h => hbv (T.same_face_shared_eq hMesh h hB).symm
  have hIntA := T.shared_edge_intersection hCW hMesh hu hA
  have hIntB := T.shared_edge_intersection hCW hMesh hv hB
  have hInt : T.faceRegion P a.face ∩ T.faceRegion P u.face =
      T.faceRegion P b.face ∩ T.faceRegion P v.face := by rw [hFace,hNeighbor]
  have hEq := T.slots_eq_of_equal_segments hGP hMesh hFace (hIntA.symm.trans (hInt.trans hIntB))
  subst b
  exact ⟨rfl,Option.some.inj (ha.symm.trans hb)⟩

private theorem child_slot_indices_apart (k : Fin 3) :
    finRotate 3 (finRotate 3 k) ≠ finRotate 3 k ∧
      finRotate 3 (finRotate 3 k) ≠ k ∧ finRotate 3 k ≠ k := by
  fin_cases k <;> decide

theorem RawTriangles.buildDirectory_children_faces_apart (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e l r : Entry faces} (hLeft : ((buildDirectory T).out.find e).left = some l)
    (hRight : ((buildDirectory T).out.find e).right = some r) :
    l.face ≠ r.face := by
  intro hEq
  obtain ⟨_,hL,hR⟩ := T.buildDirectory_lookup e
  obtain ⟨hSlots,_⟩ := T.link_slots_eq_of_same_neighbor hGP hCW hMesh
    (a := ⟨e.face,finRotate 3 (finRotate 3 e.incoming)⟩) (b := ⟨e.face,finRotate 3 e.incoming⟩) rfl hEq
    (hL.symm.trans hLeft) (hR.symm.trans hRight)
  exact (child_slot_indices_apart e.incoming).1 (congrArg Entry.incoming hSlots)

theorem RawTriangles.buildDirectory_children_avoid_parent (T : RawTriangles n faces)
    (hGP : Projection.GeneralPosition P) (hCW : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e parent : Entry faces} (hParent : (buildLinks T).get e.address = some parent) :
    (∀ l, ((buildDirectory T).out.find e).left = some l → l.face ≠ parent.face) ∧
      (∀ r, ((buildDirectory T).out.find e).right = some r → r.face ≠ parent.face) := by
  obtain ⟨_,hL,hR⟩ := T.buildDirectory_lookup e
  constructor
  · intro l hl hEq
    obtain ⟨hSlots,_⟩ := T.link_slots_eq_of_same_neighbor hGP hCW hMesh
      (a := ⟨e.face,finRotate 3 (finRotate 3 e.incoming)⟩) (b := e) rfl hEq (hL.symm.trans hl) hParent
    exact (child_slot_indices_apart e.incoming).2.1 (congrArg Entry.incoming hSlots)
  · intro r hr hEq
    obtain ⟨hSlots,_⟩ := T.link_slots_eq_of_same_neighbor hGP hCW hMesh
      (a := ⟨e.face,finRotate 3 e.incoming⟩) (b := e) rfl hEq (hR.symm.trans hr) hParent
    exact (child_slot_indices_apart e.incoming).2.2 (congrArg Entry.incoming hSlots)

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
