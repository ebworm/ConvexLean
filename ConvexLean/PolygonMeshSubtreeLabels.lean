import ConvexLean.PolygonMeshDualConnected

/-! The labels of distinct dual-tree branches can meet only at the vertices
of their common entering edges. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open scoped Topology

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

def RawTriangles.faceLabels (T : RawTriangles n faces) (i : Fin faces) : Finset (Fin n) :=
  Finset.univ.image (T.get i).get

def RawTriangles.labelsOf (T : RawTriangles n faces) (A : Finset (Fin faces)) : Finset (Fin n) :=
  A.biUnion T.faceLabels

theorem RawTriangles.mem_faceLabels (T : RawTriangles n faces) {i : Fin faces} {v : Fin n} :
    v ∈ T.faceLabels i ↔ ∃ k : Fin 3, (T.get i).get k = v := by
  simp [RawTriangles.faceLabels]

theorem RawTriangles.mem_labelsOf (T : RawTriangles n faces) {A : Finset (Fin faces)} {v : Fin n} :
    v ∈ T.labelsOf A ↔ ∃ i ∈ A, v ∈ T.faceLabels i := by
  simp [RawTriangles.labelsOf]

theorem RawTriangles.label_in_face (T : RawTriangles n faces) {i : Fin faces} {v : Fin n}
    (h : v ∈ T.faceLabels i) : P.pt v ∈ T.faceRegion P i := by
  obtain ⟨k,rfl⟩ := T.mem_faceLabels.mp h
  fin_cases k <;> exact subset_convexHull ℝ _ (by simp)

private theorem occurrence_indices (i j : Fin 3) :
    j = finRotate 3 i ∨ j = finRotate 3 (finRotate 3 i) ∨ j = i := by
  fin_cases i <;> fin_cases j <;> decide

theorem RawTriangles.faceLabels_eq_occurrence (T : RawTriangles n faces) (e : Entry faces) :
    T.faceLabels e.face = {(T.occurrence e).first,(T.occurrence e).second,T.opposite e} := by
  ext v
  rw [T.mem_faceLabels]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    rcases occurrence_indices e.incoming j with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨finRotate 3 e.incoming,rfl⟩
    · exact ⟨finRotate 3 (finRotate 3 e.incoming),rfl⟩
    · exact ⟨e.incoming,rfl⟩

theorem RawTriangles.labelsOf_univ (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0)
    (hCover : (⋃ i, T.faceRegion P i) = R) :
    T.labelsOf Finset.univ = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  obtain ⟨e,_,he⟩ := T.boundary_side_reversed_occurs S hLeft hGP hCover hClockwise (B.outgoing v)
  refine T.mem_labelsOf.mpr ⟨e.face,Finset.mem_univ _,?_⟩
  rw [T.faceLabels_eq_occurrence e,he]
  simp

theorem RawTriangles.shared_label_across_dual_cut (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) {A : Finset (Fin faces)} {p q : Fin n} (hNe : p ≠ q)
    (hBridge : ∀ i j, T.dualAdjacent i j → i ∈ A → j ∉ A →
      T.faceRegion P i ∩ T.faceRegion P j ⊆ segment ℝ (P.pt p) (P.pt q))
    {i j : Fin faces} (hi : i ∈ A) (hj : j ∉ A) {v : Fin n}
    (hVi : v ∈ T.faceLabels i) (hVj : v ∈ T.faceLabels j) : v = p ∨ v = q := by
  have hStar := T.dual_vertex_star S B hLeft hGP hClockwise hMesh hCover
    (T.label_in_face (P := P) hVi) (T.label_in_face (P := P) hVj)
  suffices hOn : P.pt v ∈ segment ℝ (P.pt p) (P.pt q) from
    vertex_or_endpoint hGP hNe (segment_collinear hOn)
  by_contra hOff
  have hRemain {k : Fin faces}
      (path : Relation.ReflTransGen
        (fun u w => T.dualAdjacent u w ∧ P.pt v ∈ T.faceRegion P u ∧ P.pt v ∈ T.faceRegion P w) i k) :
      k ∈ A := by
    induction path with
    | refl => exact hi
    | tail _ hAdj ih =>
      by_contra hOut
      exact hOff (hBridge _ _ hAdj.1 ih hOut hAdj.2)
  exact hj (hRemain hStar)

theorem RawTriangles.label_sets_across_dual_cut (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) {A : Finset (Fin faces)} {p q : Fin n} (hNe : p ≠ q)
    (hBridge : ∀ i j, T.dualAdjacent i j → i ∈ A → j ∉ A →
      T.faceRegion P i ∩ T.faceRegion P j ⊆ segment ℝ (P.pt p) (P.pt q))
    {v : Fin n} (hIn : v ∈ T.labelsOf A) (hOut : v ∈ T.labelsOf (Finset.univ \ A)) : v = p ∨ v = q := by
  obtain ⟨i,hi,hV⟩ := T.mem_labelsOf.mp hIn
  obtain ⟨j,hj,hV'⟩ := T.mem_labelsOf.mp hOut
  exact T.shared_label_across_dual_cut S B hLeft hGP hClockwise hMesh hCover hNe hBridge
    hi (Finset.mem_sdiff.mp hj).2 hV hV'

private theorem labels_insert_union (T : RawTriangles n faces) (i : Fin faces) (A B : Finset (Fin faces)) :
    T.labelsOf (insert i (A ∪ B)) = T.faceLabels i ∪ T.labelsOf A ∪ T.labelsOf B := by
  ext v
  simp only [RawTriangles.mem_labelsOf,Finset.mem_union,Finset.mem_insert]
  constructor
  · rintro ⟨j,rfl | hA | hB,hV⟩
    · exact Or.inl (Or.inl hV)
    · exact Or.inl (Or.inr ⟨j,hA,hV⟩)
    · exact Or.inr ⟨j,hB,hV⟩
  · rintro ((h | ⟨j,hJ,h⟩) | ⟨j,hJ,h⟩)
    · exact ⟨i,Or.inl rfl,h⟩
    · exact ⟨j,Or.inr (Or.inl hJ),h⟩
    · exact ⟨j,Or.inr (Or.inr hJ),h⟩

theorem RawTriangles.subtree_label_partition (T : RawTriangles n faces)
    {i : Fin faces} {A B : Finset (Fin faces)} {p q t : Fin n}
    (hP : p ≠ t) (hQ : q ≠ t) (hPQ : p ≠ q)
    (hRoot : T.faceLabels i = {p,q,t})
    (hLeft : ∀ v ∈ T.labelsOf A, v ∈ T.faceLabels i ∪ T.labelsOf B → v = p ∨ v = t)
    (hRight : ∀ v ∈ T.labelsOf B, v ∈ T.faceLabels i ∪ T.labelsOf A → v = t ∨ v = q) :
    let left := T.labelsOf A \ {p,t}
    let right := T.labelsOf B \ {t,q}
    Disjoint left right ∧ t ∉ left ∪ right ∧
      T.labelsOf (insert i (A ∪ B)) \ {p,q} = insert t (left ∪ right) := by
  let left := T.labelsOf A \ {p,t}
  let right := T.labelsOf B \ {t,q}
  change Disjoint left right ∧ t ∉ left ∪ right ∧ _
  refine ⟨?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hvA hvB
    have ⟨hA,hNot⟩ := Finset.mem_sdiff.mp hvA
    rcases hLeft v hA (Finset.mem_union_right _ (Finset.mem_sdiff.mp hvB).1) with rfl | rfl <;> exact hNot (by simp)
  · rw [Finset.mem_union]
    exact fun h => h.elim (fun hA => (Finset.mem_sdiff.mp hA).2 (by simp))
      (fun hB => (Finset.mem_sdiff.mp hB).2 (by simp))
  · rw [labels_insert_union,hRoot]
    ext v
    constructor
    · intro hv
      obtain ⟨hIn,hNot⟩ := Finset.mem_sdiff.mp hv
      have hNotP : v ≠ p := fun h => hNot (h ▸ Finset.mem_insert_self _ _)
      have hNotQ : v ≠ q := fun h => hNot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hvT : v = t
      · exact Finset.mem_insert.mpr (Or.inl hvT)
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_union.mp hIn with h | hB
      · rcases Finset.mem_union.mp h with hRoot | hA
        · simp [hNotP,hNotQ,hvT] at hRoot
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA,by simp [hNotP,hvT]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB,by simp [hNotQ,hvT]⟩)
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)),?_⟩
        simp [hP.symm,hQ.symm]
      rcases Finset.mem_union.mp hv with hvA | hvB
      · obtain ⟨hA,hNot⟩ := Finset.mem_sdiff.mp hvA
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hA),?_⟩
        rintro h
        rcases Finset.mem_insert.mp h with rfl | hEq
        · exact hNot (by simp)
        · have hEq' : v = q := Finset.mem_singleton.mp hEq
          subst v
          have hBad := hLeft q hA (Finset.mem_union_left _ (hRoot.symm ▸ (by simp : q ∈ ({p,q,t} : Finset (Fin n)))))
          exact hBad.elim hPQ.symm hQ
      · obtain ⟨hB,hNot⟩ := Finset.mem_sdiff.mp hvB
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB,?_⟩
        rintro h
        rcases Finset.mem_insert.mp h with hEq | hEq
        · subst v
          have hBad := hRight p hB (Finset.mem_union_left _ (hRoot.symm ▸ (by simp : p ∈ ({p,q,t} : Finset (Fin n)))))
          exact hBad.elim hP hPQ
        · obtain rfl := Finset.mem_singleton.mp hEq
          exact hNot (by simp)

theorem RawTriangles.subtree_label_partition_from_cuts (T : RawTriangles n faces)
    (S : PolygonSides P R) (B : S.CyclicBoundary) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hClockwise : ∀ i, T.faceTurn P i < 0) (hMesh : T.Conforming P)
    (hCover : (⋃ i, T.faceRegion P i) = R) (e : Entry faces) {A D : Finset (Fin faces)}
    (hDis : Disjoint A D) (hOutA : e.face ∉ A) (hOutD : e.face ∉ D)
    (hBridgeA : ∀ i j, T.dualAdjacent i j → i ∈ A → j ∉ A →
      T.faceRegion P i ∩ T.faceRegion P j ⊆ segment ℝ (P.pt (T.occurrence e).first) (P.pt (T.opposite e)))
    (hBridgeD : ∀ i j, T.dualAdjacent i j → i ∈ D → j ∉ D →
      T.faceRegion P i ∩ T.faceRegion P j ⊆ segment ℝ (P.pt (T.opposite e)) (P.pt (T.occurrence e).second)) :
    let p := (T.occurrence e).first
    let q := (T.occurrence e).second
    let t := T.opposite e
    let left := T.labelsOf A \ {p,t}
    let right := T.labelsOf D \ {t,q}
    Disjoint left right ∧ t ∉ left ∪ right ∧
      T.labelsOf (insert e.face (A ∪ D)) \ {p,q} = insert t (left ∪ right) := by
  let p := (T.occurrence e).first
  let q := (T.occurrence e).second
  let t := T.opposite e
  have hTurn : orient (P.pt p) (P.pt q) (P.pt t) ≠ 0 :=
    (T.occurrence_turn P e).trans_ne (hMesh.nondegenerate e.face)
  have hP : p ≠ t := fun h => hTurn (by rw [h]; simp [orient])
  have hQ : q ≠ t := fun h => hTurn (by rw [h]; simp [orient,mul_comm])
  have hPQ : p ≠ q := fun h => hTurn (by rw [h]; simp [orient])
  apply T.subtree_label_partition hP hQ hPQ (T.faceLabels_eq_occurrence e) _ _
  · intro v hv hNeighbor
    obtain ⟨i,hi,hI⟩ := T.mem_labelsOf.mp hv
    rcases Finset.mem_union.mp hNeighbor with hV | hD
    · exact T.shared_label_across_dual_cut S B hLeft hGP hClockwise hMesh hCover hP hBridgeA hi hOutA hI hV
    · obtain ⟨j,hj,hJ⟩ := T.mem_labelsOf.mp hD
      have hOutside : j ∉ A := fun h => Finset.disjoint_left.mp hDis h hj
      exact T.shared_label_across_dual_cut S B hLeft hGP hClockwise hMesh hCover hP hBridgeA hi hOutside hI hJ
  · intro v hv hNeighbor
    obtain ⟨i,hi,hI⟩ := T.mem_labelsOf.mp hv
    rcases Finset.mem_union.mp hNeighbor with hV | hA
    · exact T.shared_label_across_dual_cut S B hLeft hGP hClockwise hMesh hCover hQ.symm hBridgeD hi hOutD hI hV
    · obtain ⟨j,hj,hJ⟩ := T.mem_labelsOf.mp hA
      have hOutside : j ∉ D := fun h => Finset.disjoint_left.mp hDis hj h
      exact T.shared_label_across_dual_cut S B hLeft hGP hClockwise hMesh hCover hQ.symm hBridgeD hi hOutside hI hJ

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
