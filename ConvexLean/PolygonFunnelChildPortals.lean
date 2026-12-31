import ConvexLean.PolygonMeshSharedPortals

/-! The measured directory enters each child with the endpoint order of its
inherited funnel frame. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

noncomputable section

variable {n faces : ℕ} {P : Input n}

private theorem rotate_three (k : Fin 3) : finRotate 3 (finRotate 3 (finRotate 3 k)) = k := by
  fin_cases k <;> decide

theorem RawTriangles.left_source_portal (T : RawTriangles n faces) (e : Entry faces) :
    let left : Entry faces := ⟨e.face,finRotate 3 (finRotate 3 e.incoming)⟩
    (T.occurrence left).first = T.opposite e ∧ (T.occurrence left).second = (T.occurrence e).first := by
  change (T.get e.face).get (finRotate 3 (finRotate 3 (finRotate 3 e.incoming))) =
      (T.get e.face).get e.incoming ∧
    (T.get e.face).get (finRotate 3 (finRotate 3 (finRotate 3 (finRotate 3 e.incoming)))) =
      (T.get e.face).get (finRotate 3 e.incoming)
  simp only [rotate_three, and_self_iff]

theorem RawTriangles.right_source_portal (T : RawTriangles n faces) (e : Entry faces) :
    let right : Entry faces := ⟨e.face,finRotate 3 e.incoming⟩
    (T.occurrence right).first = (T.occurrence e).second ∧ (T.occurrence right).second = T.opposite e := by
  exact ⟨rfl,congrArg (T.get e.face).get (rotate_three e.incoming)⟩

private theorem RawTriangles.link_target_portal (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e f : Entry faces} (hLink : (buildLinks T).get e.address = some f) :
    e.face ≠ f.face ∧
      (T.occurrence f).first = (T.occurrence e).second ∧
      (T.occurrence f).second = (T.occurrence e).first := by
  obtain ⟨hNe,hShared⟩ := (T.conforming_buildLinks_get hMesh e f).mp hLink
  have hFaceNe : e.face ≠ f.face := fun h => hNe (T.same_face_shared_eq hMesh h hShared).symm
  obtain ⟨hFirst,hSecond⟩ := T.clockwise_shared_reversed hClockwise hMesh hFaceNe hShared
  exact ⟨hFaceNe,hSecond.symm,hFirst.symm⟩

theorem RawTriangles.buildDirectory_left_portal (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e f : Entry faces} (hChild : ((buildDirectory T).out.find e).left = some f) :
    e.face ≠ f.face ∧ (T.occurrence f).first = (T.occurrence e).first ∧
      (T.occurrence f).second = ((buildDirectory T).out.find e).opposite := by
  obtain ⟨hOpp,hLookup,_⟩ := T.buildDirectory_lookup e
  have hRead := hLookup.symm.trans hChild
  obtain ⟨hNe,hFirst,hSecond⟩ := T.link_target_portal hClockwise hMesh hRead
  obtain ⟨hp,hq⟩ := T.left_source_portal e
  exact ⟨hNe,hFirst.trans hq,hSecond.trans (hp.trans hOpp.symm)⟩

theorem RawTriangles.buildDirectory_right_portal (T : RawTriangles n faces)
    (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    {e f : Entry faces} (hChild : ((buildDirectory T).out.find e).right = some f) :
    e.face ≠ f.face ∧ (T.occurrence f).first = ((buildDirectory T).out.find e).opposite ∧
      (T.occurrence f).second = (T.occurrence e).second := by
  obtain ⟨hOpp,_,hLookup⟩ := T.buildDirectory_lookup e
  have hRead := hLookup.symm.trans hChild
  obtain ⟨hNe,hFirst,hSecond⟩ := T.link_target_portal hClockwise hMesh hRead
  obtain ⟨hp,hq⟩ := T.right_source_portal e
  exact ⟨hNe,hFirst.trans (hq.trans hOpp.symm),hSecond.trans hp⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
