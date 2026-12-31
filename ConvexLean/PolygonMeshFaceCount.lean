import ConvexLean.PolygonMeshIndexedReporter

/-! The actual dual traversal pairs each triangle with exactly one polygon
label other than the two initial portal endpoints. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

noncomputable section

variable {n faces : ℕ} {P : Input n} {R : Set Point}

private theorem plan_labels_length (p : Plan n) : p.labels.length = p.size := by
  induction p with
  | done => rfl
  | triangle v left right hl hr => simp [Plan.labels,Plan.size,hl,hr,Nat.add_assoc]

theorem RawTriangles.faces_eq_polygon_size [NeZero n] (T : RawTriangles n faces)
    (model : LoopRegion P R) (hn : 3 ≤ n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) (hCW : ∀ i, T.faceTurn P i < 0)
    (hMesh : T.Conforming P) (hCover : (⋃ i, T.faceRegion P i) = R) : faces = n-2 := by
  classical
  let root : Fin n := ⟨0,by omega⟩
  obtain ⟨start,hRoot,hPrevious⟩ := mesh_boundary_entries model hn T hGP hCW hCover root
  let B := model.boundary
  have hCycle := model.boundary_isCycle (by omega)
  let D := MeshTraversalCuts.ofPolygon T B (orderedBoundary hn) (orderedBoundary_next model hn)
    model.left model.compact model.exterior hGP hX hCW hMesh hCover
  have hConn := T.dual_connected_along_boundary model.sides B hCycle model.left hGP hCW hMesh hCover
  have hSide : ((T.occurrence start).second,(T.occurrence start).first) ∈ model.sides.sides := by
    rw [hRoot,hPrevious,orderedPrevious_get model hn]
    exact B.incoming root
  let C := D.directedSubtreeCover model.sides B hCycle model.left hGP hX model.compact
    model.exterior hCW hMesh hCover start hSide (D.face_partition hGP hCW hMesh hConn)
  let a := (T.occurrence start).first
  let b := (T.occurrence start).second
  obtain ⟨p,vis,hVisit,_,hVis,hFaces,hLabels,hVertices⟩ := C.plan (some start) a b (by
    intro e he
    cases he
    exact ⟨Or.inl rfl,rfl⟩)
  have hNo := T.boundary_entry_has_no_neighbor model.sides hCover hCW hMesh hSide (e := start) rfl rfl
  have hAll : D.faceSet (some start) = Finset.univ := D.faceSet_of_boundary hNo
  have hVisCount : vis.length = faces := by
    rw [← List.toFinset_card_of_nodup hVis]
    change vis.toFinset = D.faceSet (some start) at hFaces
    rw [hFaces,hAll,Finset.card_univ,Fintype.card_fin]
  have hVertexCount : p.labels.length = n-2 := by
    rw [← List.toFinset_card_of_nodup hLabels]
    change p.labels.toFinset = T.labelsOf (D.faceSet (some start)) \ {a,b} at hVertices
    have hNe : a ≠ b := T.occurrence_endpoints_ne hCW start
    rw [hVertices,hAll,T.labelsOf_univ model.sides B model.left hGP hCW hCover,
      Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin,Finset.card_pair hNe]
  have hLen : p.size = vis.length := (compilePlan_verified hVisit (Nat.le_refl _)).2.2
  rw [plan_labels_length,hLen,hVisCount] at hVertexCount
  exact hVertexCount

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
