import ConvexLean.VisibilityIndexedReporter

/-! Construct a traversal certificate from local partitions of an oriented
dual tree. The actual plan is read from the counted triangle directory. -/
namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

structure DirectedSubtreeCover (P : Input n) (R : Set Point) (root : Fin n) (dir : Directory n faces) where
  valid : Entry faces → Prop
  portal : Entry faces → Fin n × Fin n
  faceSet : Option (Entry faces) → Finset (Fin faces)
  vertexSet : Option (Entry faces) → Finset (Fin n)
  emptyFaces : faceSet none = ∅
  emptyVertices : vertexSet none = ∅
  left : ∀ e, valid e → ∀ next, (dir.find e).left = some next →
    valid next ∧ portal next = ((portal e).1, (dir.find e).opposite)
  right : ∀ e, valid e → ∀ next, (dir.find e).right = some next →
    valid next ∧ portal next = ((dir.find e).opposite, (portal e).2)
  facesPartition : ∀ e, valid e →
    let d := dir.find e
    Disjoint (faceSet d.left) (faceSet d.right) ∧ e.face ∉ faceSet d.left ∪ faceSet d.right ∧
    faceSet (some e) = insert e.face (faceSet d.left ∪ faceSet d.right)
  verticesPartition : ∀ e, valid e →
    let d := dir.find e
    Disjoint (vertexSet d.left) (vertexSet d.right) ∧ d.opposite ∉ vertexSet d.left ∪ vertexSet d.right ∧
    vertexSet (some e) = insert d.opposite (vertexSet d.left ∪ vertexSet d.right)
  geometry : ∀ e, valid e → FunnelFace P R root (portal e).1 (portal e).2 (dir.find e).opposite

private theorem distinct_partition {α : Type*} [DecidableEq α] {a : α} {l r : List α} {L R : Finset α}
    (hl : l.Nodup) (hr : r.Nodup) (hL : l.toFinset = L) (hR : r.toFinset = R)
    (hDisjoint : Disjoint L R) (hNew : a ∉ L ∪ R) :
    (a :: (l ++ r)).Nodup ∧ (a :: (l ++ r)).toFinset = insert a (L ∪ R) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro ha
      exact hNew ((List.mem_append.mp ha).elim (fun h => Finset.mem_union_left _ (hL ▸ List.mem_toFinset.mpr h))
        (fun h => Finset.mem_union_right _ (hR ▸ List.mem_toFinset.mpr h)))
    · refine List.nodup_append.mpr ⟨hl, hr, ?_⟩
      intro x hx y hy hxy
      subst y
      exact Finset.disjoint_left.mp hDisjoint (hL ▸ List.mem_toFinset.mpr hx) (hR ▸ List.mem_toFinset.mpr hy)
  · simp only [List.toFinset_cons, List.toFinset_append, hL, hR]

theorem DirectedSubtreeCover.plan {dir : Directory n faces} (C : DirectedSubtreeCover P R root dir)
    (entry : Option (Entry faces)) (p q : Fin n)
    (hEntry : ∀ e, entry = some e → C.valid e ∧ C.portal e = (p, q)) :
    ∃ plan visited, DirectoryVisits dir entry plan visited ∧ FrameGeometry P R root p q plan ∧
      visited.Nodup ∧ visited.toFinset = C.faceSet entry ∧
      plan.labels.Nodup ∧ plan.labels.toFinset = C.vertexSet entry := by
  classical
  generalize hk : (C.faceSet entry).card = k
  induction k using Nat.strong_induction_on generalizing entry p q with
  | ind size ih =>
    cases entry with
    | none => exact ⟨.done, [], .done, .done p q, .nil, C.emptyFaces.symm, .nil, C.emptyVertices.symm⟩
    | some entry =>
      obtain ⟨hv, hPortal⟩ := hEntry entry rfl
      let d := dir.find entry
      obtain ⟨hDisFace, hFreshFace, hFaces⟩ := C.facesPartition entry hv
      obtain ⟨hDisVertex, hFreshVertex, hVertices⟩ := C.verticesPartition entry hv
      change C.faceSet (some entry) = insert entry.face (C.faceSet d.left ∪ C.faceSet d.right) at hFaces
      have hCard : size = (C.faceSet d.left).card + (C.faceSet d.right).card + 1 := by
        rw [← hk, hFaces, Finset.card_insert_of_notMem hFreshFace, Finset.card_union_of_disjoint hDisFace]
      have hLeft : ∀ e, d.left = some e → C.valid e ∧ C.portal e = (p, d.opposite) := by
        intro e he
        obtain ⟨h, hEq⟩ := C.left entry hv e he
        exact ⟨h, hEq.trans (by rw [hPortal])⟩
      have hRight : ∀ e, d.right = some e → C.valid e ∧ C.portal e = (d.opposite, q) := by
        intro e he
        obtain ⟨h, hEq⟩ := C.right entry hv e he
        exact ⟨h, hEq.trans (by rw [hPortal])⟩
      obtain ⟨l, lf, hLV, hLG, hLN, hLF, hLL, hLS⟩ := ih _ (by omega) d.left p d.opposite hLeft rfl
      obtain ⟨r, rf, hRV, hRG, hRN, hRF, hRL, hRS⟩ := ih _ (by omega) d.right d.opposite q hRight rfl
      obtain ⟨hNodup, hCover⟩ := distinct_partition hLN hRN hLF hRF hDisFace hFreshFace
      obtain ⟨hLabels, hLabelCover⟩ := distinct_partition hLL hRL hLS hRS hDisVertex hFreshVertex
      have hGeo := C.geometry entry hv
      rw [hPortal] at hGeo
      exact ⟨.triangle d.opposite l r, entry.face :: (lf ++ rf), .enter rfl hLV hRV, .triangle hGeo hLG hRG,
        hNodup, hCover.trans hFaces.symm, hLabels, hLabelCover.trans hVertices.symm⟩

theorem DirectedSubtreeCover.entryCertified {triangles : RawTriangles n faces}
    (C : DirectedSubtreeCover P R root (buildDirectory triangles).out) (q : Fin n) (entry : Entry faces)
    (hValid : C.valid entry) (hPortal : C.portal entry = (root, q)) (hDistinct : root ≠ q)
    (hVisible : Sees R (P.pt root) (P.pt q)) (hVertices : C.vertexSet (some entry) = Finset.univ \ {q, root}) :
    IndexedTreeEntry.Certified P R triangles root ⟨q, some entry⟩ := by
  obtain ⟨plan, visited, hVisit, hGeo, hFaces, _, hLabels, hSet⟩ := C.plan (some entry) root q (by
    intro e he
    cases he
    exact ⟨hValid, hPortal⟩)
  refine ⟨hDistinct, hVisible, ⟨plan, visited, hVisit, hFaces, hGeo, ?_, hLabels, ?_⟩⟩
  · intro v hv
    have hMem : v ∈ C.vertexSet (some entry) := hSet ▸ List.mem_toFinset.mpr hv
    rw [hVertices] at hMem
    simpa using (Finset.mem_sdiff.mp hMem).2
  · intro v hv hq
    apply List.mem_toFinset.mp
    rw [hSet, hVertices]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hv, hq]⟩

end
end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
