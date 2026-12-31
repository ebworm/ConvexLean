import ConvexLean.PolygonTriangulationRun
import ConvexLean.PolygonFunnelDirectoryGeometry

/-! Export the recursive triangulation in the raw array format of the
measured dual directory and shortest-path tree. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open ParentJournal.FunnelTraversal (RawTriangles)

noncomputable section

variable {n : ℕ}

def rawTrianglesOf (faces : List (BoundaryTriangle n)) : RawTriangles n faces.length :=
  ⟨faces.toArray, by simp⟩

theorem rawTrianglesOf_get (faces : List (BoundaryTriangle n)) (i : Fin faces.length) :
    (rawTrianglesOf faces).get i = faces[i.val] := by
  simp [rawTrianglesOf, Vector.get]

theorem BoundaryMesh.raw_conforming {P : Input n} {R : Set Point} {faces : List (BoundaryTriangle n)}
    (mesh : BoundaryMesh P R faces) : (rawTrianglesOf faces).Conforming P := by
  constructor
  · intro i
    have hi := mesh.clockwise faces[i.val] (List.getElem_mem i.isLt)
    unfold RawTriangles.faceTurn
    rw [rawTrianglesOf_get]
    exact hi.ne
  · intro i j hNe
    unfold RawTriangles.faceRegion
    rw [rawTrianglesOf_get, rawTrianglesOf_get]
    rcases lt_or_gt_of_ne hNe with h | h
    · exact List.pairwise_iff_getElem.mp mesh.disjoint i.val j.val i.isLt j.isLt h
    · exact (List.pairwise_iff_getElem.mp mesh.disjoint j.val i.val j.isLt i.isLt h).symm

theorem BoundaryMesh.raw_clockwise {P : Input n} {R : Set Point} {faces : List (BoundaryTriangle n)}
    (mesh : BoundaryMesh P R faces) (i : Fin faces.length) : (rawTrianglesOf faces).faceTurn P i < 0 := by
  unfold RawTriangles.faceTurn
  rw [rawTrianglesOf_get]
  exact mesh.clockwise faces[i.val] (List.getElem_mem i.isLt)

theorem BoundaryMesh.raw_cover {P : Input n} {R : Set Point} {faces : List (BoundaryTriangle n)}
    (mesh : BoundaryMesh P R faces) : (⋃ i, (rawTrianglesOf faces).faceRegion P i) = R := by
  rw [← mesh.cover]
  ext x
  simp only [Set.mem_iUnion, RawTriangles.faceRegion, rawTrianglesOf_get, triangleUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨faces[i.val], List.getElem_mem i.isLt, hi⟩
  · rintro ⟨t, ht, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    exact ⟨⟨i, hi⟩, hx⟩

private theorem BoundaryMesh.cast_raw {P : Input n} {R : Set Point} {faces : List (BoundaryTriangle n)}
    (mesh : BoundaryMesh P R faces) {f : ℕ} (h : faces.length = f) :
    let raw : RawTriangles n f := h ▸ rawTrianglesOf faces
    raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R := by
  subst f
  exact ⟨mesh.raw_conforming, mesh.raw_cover⟩

def prepareTriangleArray (P : Input n) (L : PolygonLoop n) : Counted (Option (RawTriangles n (L.size - 2))) :=
  let split := triangulateLoop P L.size L
  match split.out with
  | none => ⟨none, split.steps + 8⟩
  | some faces =>
    if h : faces.length = L.size - 2 then ⟨some (h ▸ rawTrianglesOf faces), split.steps + 16 * faces.length + 12⟩
    else ⟨none, split.steps + 8 * faces.length + 12⟩

theorem prepareTriangleArray_verified {P : Input n} {R : Set Point} {L : PolygonLoop n} (geometry : LoopRegionCertificate P L R) :
    let result := prepareTriangleArray P L
    ∃ raw, result.out = some raw ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      result.steps ≤ 1000 * (L.size - 2) ^ 2 + 16 * L.size + 12 := by
  obtain ⟨faces, hFaces, hMesh, hLen, hSteps⟩ := triangulateLoop_verified geometry L.size le_rfl
  obtain ⟨hConform, hCover⟩ := hMesh.cast_raw hLen
  refine ⟨_, ?_, hConform, hCover, ?_⟩
  · simp only [prepareTriangleArray, hFaces, dite_eq_left hLen]
  · simp only [prepareTriangleArray, hFaces, dite_eq_left hLen]
    omega

theorem prepareTriangleArray_clockwise {P : Input n} {R : Set Point} {L : PolygonLoop n} (geometry : LoopRegionCertificate P L R)
    {raw : RawTriangles n (L.size - 2)} (hRaw : (prepareTriangleArray P L).out = some raw) :
    ∀ i, raw.faceTurn P i < 0 := by
  obtain ⟨faces, hFaces, hMesh, hLen, _⟩ := triangulateLoop_verified geometry L.size le_rfl
  have hEq : (hLen ▸ rawTrianglesOf faces : RawTriangles n (L.size - 2)) = raw :=
    Option.some.inj (by simpa only [prepareTriangleArray, hFaces, dite_eq_left hLen] using hRaw)
  have hClockwise {f : ℕ} (h : faces.length = f) :
      ∀ i, (h ▸ rawTrianglesOf faces : RawTriangles n f).faceTurn P i < 0 := by
    subst f
    exact hMesh.raw_clockwise
  rw [← hEq]
  exact hClockwise hLen

end
end ConvexLean.PolygonVisibility
