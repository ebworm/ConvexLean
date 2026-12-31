import ConvexLean.PolygonFunnelDirectoryLinks

/-! Geometric conformity certifies every raw neighbor lookup. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

noncomputable section

variable {n faces : ℕ}

def RawTriangles.faceRegion (P : Input n) (triangles : RawTriangles n faces) (face : Fin faces) : Set Point :=
  let t := triangles.get face
  Projection.triangle (P.pt (t.get 0)) (P.pt (t.get 1)) (P.pt (t.get 2))

def RawTriangles.faceTurn (P : Input n) (triangles : RawTriangles n faces) (face : Fin faces) : ℝ :=
  let t := triangles.get face
  orient (P.pt (t.get 0)) (P.pt (t.get 1)) (P.pt (t.get 2))

def RawTriangles.opposite (triangles : RawTriangles n faces) (entry : Entry faces) : Fin n :=
  (triangles.get entry.face).get entry.incoming

/-- Nondegenerate triangular faces have no overlapping interiors. -/
structure RawTriangles.Conforming (P : Input n) (triangles : RawTriangles n faces) : Prop where
  nondegenerate : ∀ face, triangles.faceTurn P face ≠ 0
  disjoint : ∀ i j, i ≠ j →
    Disjoint (interior (triangles.faceRegion P i)) (interior (triangles.faceRegion P j))

private theorem rotateZero : finRotate 3 (0 : Fin 3) = 1 := by decide
private theorem rotateOne : finRotate 3 (1 : Fin 3) = 2 := by decide
private theorem rotateTwo : finRotate 3 (2 : Fin 3) = 0 := by decide

private theorem triangle_cycle (a b c : Point) :
    Projection.triangle b c a = Projection.triangle a b c := by
  unfold Projection.triangle
  congr 1
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

private theorem triangle_swap_vertices (a b c : Point) :
    Projection.triangle b a c = Projection.triangle a b c := by
  unfold Projection.triangle
  rw [Set.insert_comm]

private theorem triangle_of_occurrence (P : Input n) (triangles : RawTriangles n faces) (entry : Entry faces) :
    Projection.triangle (P.pt (triangles.occurrence entry).first) (P.pt (triangles.occurrence entry).second)
      (P.pt (triangles.opposite entry)) = triangles.faceRegion P entry.face := by
  rcases entry with ⟨face,k⟩
  fin_cases k
  all_goals simp only [RawTriangles.occurrence,RawTriangles.opposite,RawTriangles.faceRegion,
    rotateZero,rotateOne,rotateTwo]
  · exact triangle_cycle _ _ _
  · exact (triangle_cycle _ _ _).trans (triangle_cycle _ _ _)
  · rfl

private theorem turn_of_occurrence (P : Input n) (triangles : RawTriangles n faces) (entry : Entry faces) :
    orient (P.pt (triangles.occurrence entry).first) (P.pt (triangles.occurrence entry).second)
      (P.pt (triangles.opposite entry)) = triangles.faceTurn P entry.face := by
  rcases entry with ⟨face,k⟩
  fin_cases k
  all_goals simp only [RawTriangles.occurrence,RawTriangles.opposite,RawTriangles.faceTurn,
    rotateZero,rotateOne,rotateTwo]
  · exact (orient_cycle _ _ _).symm
  · exact orient_cycle _ _ _
  · rfl

private theorem entry_eq_of_shared_same_face {P : Input n} {triangles : RawTriangles n faces}
    (hMesh : triangles.Conforming P) {source target : Entry faces}
    (hShared : triangles.sharedEdge source target) (hFace : source.face = target.face) :
    source = target := by
  rcases source with ⟨face,i⟩
  rcases target with ⟨other,j⟩
  change face = other at hFace
  subst other
  let a := (triangles.get face).get 0
  let b := (triangles.get face).get 1
  let c := (triangles.get face).get 2
  have hTurn : orient (P.pt a) (P.pt b) (P.pt c) ≠ 0 := hMesh.nondegenerate face
  have hab : a ≠ b := fun h => hTurn (by rw [h]; simp [orient])
  have hac : a ≠ c := fun h => hTurn (by rw [h]; simp [orient])
  have hbc : b ≠ c := fun h => hTurn (by rw [h]; simp [orient,mul_comm])
  dsimp only [a,b,c] at hab hac hbc
  have hPair := (EdgeOccurrence.key_eq_iff _ _).mp hShared
  fin_cases i <;> fin_cases j <;>
    simp [RawTriangles.occurrence,rotateZero,rotateOne,rotateTwo,
      hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc] at hPair ⊢

private theorem region_and_turn_of_shared {P : Input n} {triangles : RawTriangles n faces}
    (hMesh : triangles.Conforming P) {source target : Entry faces}
    (hShared : triangles.sharedEdge source target) :
    let a := (triangles.occurrence source).first
    let b := (triangles.occurrence source).second
    let t := triangles.opposite target
    Projection.triangle (P.pt a) (P.pt b) (P.pt t) = triangles.faceRegion P target.face ∧
      orient (P.pt a) (P.pt b) (P.pt t) ≠ 0 := by
  have hTriangle := triangle_of_occurrence P triangles target
  have hTurn := (turn_of_occurrence P triangles target).trans_ne (hMesh.nondegenerate target.face)
  rcases (EdgeOccurrence.key_eq_iff _ _).mp hShared with h | h
  · have hA : (triangles.occurrence source).first = (triangles.occurrence target).first := congrArg Prod.fst h
    have hB : (triangles.occurrence source).second = (triangles.occurrence target).second := congrArg Prod.snd h
    dsimp only
    rw [hA,hB]
    exact ⟨hTriangle,hTurn⟩
  · have hA : (triangles.occurrence source).first = (triangles.occurrence target).second := congrArg Prod.fst h
    have hB : (triangles.occurrence source).second = (triangles.occurrence target).first := congrArg Prod.snd h
    dsimp only
    rw [hA,hB,triangle_swap_vertices,orient_swap]
    exact ⟨hTriangle,neg_ne_zero.mpr hTurn⟩

/-- A conforming raw edge has at most two distinct incident entries. -/
theorem RawTriangles.edge_only_two {P : Input n} {triangles : RawTriangles n faces}
    (hMesh : triangles.Conforming P) {source target : Entry faces} (hNe : source ≠ target)
    (hShared : triangles.sharedEdge source target) :
    ∀ entry, triangles.sharedEdge source entry → entry = source ∨ entry = target := by
  intro entry hEntry
  by_contra! hDifferent
  have hDiffST : source.face ≠ target.face := fun h => hNe (entry_eq_of_shared_same_face hMesh hShared h)
  have hDiffSE : source.face ≠ entry.face := fun h => hDifferent.1 (entry_eq_of_shared_same_face hMesh hEntry h).symm
  have hDiffTE : target.face ≠ entry.face := fun h =>
    hDifferent.2 (entry_eq_of_shared_same_face hMesh (hShared.symm.trans hEntry) h).symm
  obtain ⟨hS,hTurnS⟩ := region_and_turn_of_shared hMesh (show triangles.sharedEdge source source from rfl)
  obtain ⟨hT,hTurnT⟩ := region_and_turn_of_shared hMesh hShared
  obtain ⟨hE,hTurnE⟩ := region_and_turn_of_shared hMesh hEntry
  exact conforming_edge_at_most_two hTurnS hTurnT hTurnE
    (by rw [hS,hT]; exact hMesh.disjoint _ _ hDiffST)
    (by rw [hS,hE]; exact hMesh.disjoint _ _ hDiffSE)
    (by rw [hT,hE]; exact hMesh.disjoint _ _ hDiffTE)

/-- Each raw neighbor lookup returns exactly the other face on a shared
edge, provided the triangular mesh is conforming. -/
theorem RawTriangles.conforming_buildLinks_get {P : Input n} {triangles : RawTriangles n faces}
    (hMesh : triangles.Conforming P) (source target : Entry faces) :
    (buildLinks triangles).get source.address = some target ↔
      target ≠ source ∧ triangles.sharedEdge source target := by
  classical
  by_cases hExists : ∃ e, e ≠ source ∧ triangles.sharedEdge source e
  · obtain ⟨e,hNe,hShared⟩ := hExists
    have hOnly := triangles.edge_only_two hMesh hNe.symm hShared
    have hGet := triangles.buildLinks_get_shared hNe.symm hShared hOnly
    rw [hGet]
    constructor
    · intro h
      have hEq := Option.some.inj h
      exact hEq ▸ ⟨hNe,hShared⟩
    · rintro ⟨hTarget,hTargetMatch⟩
      exact congrArg some ((hOnly target hTargetMatch).resolve_left hTarget).symm
  · have hOnly (e : Entry faces) (h : triangles.sharedEdge source e) : e = source := by
      by_contra hn
      exact hExists ⟨e,hn,h⟩
    rw [triangles.buildLinks_get_boundary source hOnly]
    simp only [reduceCtorEq, false_iff,not_and]
    exact fun hNe h => hNe (hOnly target h)

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
