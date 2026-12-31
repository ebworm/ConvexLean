import ConvexLean.PolygonTriangulationBase
import ConvexLean.PolygonTriangulationMesh
import ConvexLean.PolygonCutChildModels

/-! Certify the actual recursion from the boundary model of the input loop. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open Projection (GeneralPosition)
open ParentJournal.FunnelTraversal (RawTriangles)

noncomputable section

variable {n : ℕ}

theorem PolygonLoop.region_certificate (P : Input n) (hGP : GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (L : PolygonLoop n) {R : Set Point}
    (model : LoopRegion (L.localInput P) R) (hMin : 3 ≤ L.size) (fuel : ℕ) (hFuel : L.size ≤ fuel) :
    LoopRegionCertificate P L R := by
  induction fuel generalizing L R with
  | zero => omega
  | succ fuel ih =>
    by_cases hBase : L.size = 3
    · exact L.base_certificate P hBase model.boundary model.order model.left hGP model.compact model.exterior hX
    · have hLarge : 3 < L.size := by omega
      obtain ⟨cut, A, B, hCut, hCover, hDisjoint, ⟨modelA⟩, ⟨modelB⟩⟩ := L.split_regions_verified P hLarge model hGP hX
      have hSmallA := cut.leftSmaller
      have hSmallB := cut.rightSmaller
      exact .split hLarge cut hCut hCover hDisjoint
        (ih cut.left modelA cut.leftMin (by omega)) (ih cut.right modelB cut.rightMin (by omega))

theorem prepareLoopTriangulation_verified (P : Input n) (hGP : GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) (L : PolygonLoop n) {R : Set Point}
    (model : LoopRegion (L.localInput P) R) (hMin : 3 ≤ L.size) :
    let result := prepareTriangleArray P L
    ∃ raw, result.out = some raw ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      result.steps ≤ 1000 * (L.size - 2) ^ 2 + 16 * L.size + 12 :=
  prepareTriangleArray_verified (PolygonLoop.region_certificate P hGP hX L model hMin L.size le_rfl)

def PolygonLoop.full (n : ℕ) : PolygonLoop n := ⟨List.finRange n, List.nodup_finRange n⟩

theorem PolygonLoop.full_size (n : ℕ) : (PolygonLoop.full n).size = n := List.length_finRange

theorem PolygonLoop.full_index (i : Fin (PolygonLoop.full n).size) :
    (PolygonLoop.full n).index.get i = Fin.cast (PolygonLoop.full_size n) i := by
  rw [PolygonLoop.index_get]
  exact List.getElem_finRange i.isLt

def prepareBoundaryTriangulation (P : Input n) : Counted (Option (RawTriangles n (n - 2))) :=
  let L := PolygonLoop.full n
  let result := prepareTriangleArray P L
  let hLength : L.size - 2 = n - 2 := congrArg (· - 2) (PolygonLoop.full_size n)
  ⟨result.out.map (fun raw => hLength ▸ raw), result.steps + 8 * n + 4⟩

private theorem castTriangleArray {f g : ℕ} {P : Input n} {R : Set Point} (h : f = g) (raw : RawTriangles n f)
    (hFaces : raw.Conforming P) (hCover : (⋃ i, raw.faceRegion P i) = R) :
    let next : RawTriangles n g := h ▸ raw
    next.Conforming P ∧ (⋃ i, next.faceRegion P i) = R := by
  subst g
  exact ⟨hFaces, hCover⟩

theorem prepareBoundaryTriangulation_verified (P : Input n) (hGP : GeneralPosition P)
    (hX : Function.Injective fun v => (P.pt v).1) {R : Set Point} (model : LoopRegion P R) (hMin : 3 ≤ n) :
    let result := prepareBoundaryTriangulation P
    ∃ raw, result.out = some raw ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      (∀ i, raw.faceTurn P i < 0) ∧ result.steps ≤ 1000 * (n - 2) ^ 2 + 24 * n + 16 := by
  let L := PolygonLoop.full n
  have hSize : L.size = n := PolygonLoop.full_size n
  have hCoord (i : Fin n) : P.pt i = (L.localInput P).pt (Fin.cast hSize.symm i) := by
    change P.pt i = P.pt (L.index.get (Fin.cast hSize.symm i))
    rw [PolygonLoop.full_index]
    rfl
  let child := model.transport hSize.symm hCoord
  have hSize' : 3 ≤ L.size := hSize.symm ▸ hMin
  obtain ⟨raw, hRaw, hMesh, hCover, hTime⟩ := prepareLoopTriangulation_verified P hGP hX L child hSize'
  have hClockwise := prepareTriangleArray_clockwise (PolygonLoop.region_certificate P hGP hX L child hSize' L.size le_rfl) hRaw
  let hLength : L.size - 2 = n - 2 := congrArg (· - 2) hSize
  obtain ⟨hMesh', hCover'⟩ := castTriangleArray hLength raw hMesh hCover
  have hTurn {f : ℕ} (h : L.size - 2 = f) : ∀ i, (h ▸ raw : RawTriangles n f).faceTurn P i < 0 := by
    subst f
    exact hClockwise
  refine ⟨hLength ▸ raw, ?_, hMesh', hCover', hTurn hLength, ?_⟩
  · change (prepareTriangleArray P L).out.map (fun t => hLength ▸ t) = some (hLength ▸ raw)
    rw [hRaw, Option.map_some]
  · have hTime' := hTime.trans_eq (congrArg (fun k => 1000 * (k - 2) ^ 2 + 16 * k + 12) hSize)
    change (prepareTriangleArray P L).steps + 8 * n + 4 ≤ _
    omega

end
end ConvexLean.PolygonVisibility
