import ConvexLean.PolygonTriangulationCertified
import ConvexLean.CoordinateFastShear

/-! Triangulate a boundary given in its original coordinate order. The
charged shear resolves abscissa ties and preserves the resulting faces. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open Projection (GeneralPosition triangle)
open ParentJournal.FunnelTraversal (RawTriangles)

noncomputable section

variable {n faces : ℕ}

def LoopRegion.sheared {P : Input n} {R : Set Point} (model : LoopRegion P R) :
    LoopRegion (ConvexLean.sheared P) (shear (shearCoefficient P) '' R) where
  sides := model.sides.sheared
  boundary := model.boundary.sheared
  order := model.order
  left := model.sides.leftNeighborhood_sheared model.left
  compact := (shearHomeomorph (shearCoefficient P)).isCompact_image.mpr model.compact
  exterior := PolygonSides.exterior_sheared model.exterior

private theorem rawFaceRegion_sheared (P : Input n) (raw : RawTriangles n faces) (i : Fin faces) :
    raw.faceRegion (sheared P) i = shear (shearCoefficient P) '' raw.faceRegion P i := by
  let k := shearCoefficient P
  let a := P.pt ((raw.get i).get 0)
  let b := P.pt ((raw.get i).get 1)
  let c := P.pt ((raw.get i).get 2)
  change convexHull ℝ {shear k a, shear k b, shear k c} = (shearMap k) '' convexHull ℝ {a, b, c}
  rw [(shearMap k).image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rfl

theorem rawTriangles_preserved_by_shear (P : Input n) {R : Set Point} (raw : RawTriangles n faces)
    (hMesh : raw.Conforming (sheared P)) (hCover : (⋃ i, raw.faceRegion (sheared P) i) = shear (shearCoefficient P) '' R) :
    raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R := by
  let k := shearCoefficient P
  constructor
  · constructor
    · intro i
      have h := hMesh.nondegenerate i
      simpa only [RawTriangles.faceTurn, sheared, orient_shear] using h
    · intro i j hNe
      apply Set.disjoint_left.mpr
      intro x hi hj
      have hImage (a : Fin faces) : interior (raw.faceRegion (sheared P) a) = shear k '' interior (raw.faceRegion P a) := by
        rw [rawFaceRegion_sheared, ← shear_image_interior]
      have hI : shear k x ∈ interior (raw.faceRegion (sheared P) i) := hImage i ▸ Set.mem_image_of_mem _ hi
      have hJ : shear k x ∈ interior (raw.faceRegion (sheared P) j) := hImage j ▸ Set.mem_image_of_mem _ hj
      exact Set.disjoint_left.mp (hMesh.disjoint i j hNe) hI hJ
  · have hImage : shear k '' (⋃ i, raw.faceRegion P i) = shear k '' R := by
      rw [Set.image_iUnion, ← hCover]
      exact congrArg (fun Q : Fin faces → Set Point => ⋃ i, Q i) (funext fun i => (rawFaceRegion_sheared P raw i).symm)
    exact Set.Subset.antisymm ((Set.image_subset_image_iff (shear_injective k)).mp hImage.le)
      ((Set.image_subset_image_iff (shear_injective k)).mp hImage.ge)

def preparePolygonTriangulation (P : Input n) : Counted (Option (RawTriangles n (n - 2))) :=
  let rotated := CoordinateFastShear.run P
  let solved := prepareBoundaryTriangulation rotated.out
  ⟨solved.out, rotated.steps + solved.steps + 4⟩

theorem preparePolygonTriangulation_verified (P : Input n) (hGP : GeneralPosition P) {R : Set Point}
    (model : LoopRegion P R) (hMin : 3 ≤ n) :
    let result := preparePolygonTriangulation P
    ∃ raw, result.out = some raw ∧ raw.Conforming P ∧ (⋃ i, raw.faceRegion P i) = R ∧
      (∀ i, raw.faceTurn P i < 0) ∧ result.steps ≤ 1200 * (n + 1) ^ 2 := by
  obtain ⟨raw, hRaw, hConforming, hCover, hClockwise, hTime⟩ := prepareBoundaryTriangulation_verified (sheared P)
    ((generalPosition_sheared_iff P).mpr hGP) (sheared_x_injective P) model.sheared hMin
  obtain ⟨hMesh, hUnion⟩ := rawTriangles_preserved_by_shear P raw hConforming hCover
  have hTurns (i : Fin (n - 2)) : raw.faceTurn P i < 0 := by
    simpa only [RawTriangles.faceTurn, sheared, orient_shear] using hClockwise i
  refine ⟨raw, ?_, hMesh, hUnion, hTurns, ?_⟩
  · simp only [preparePolygonTriangulation, CoordinateFastShear.run_out, hRaw]
  · have hFrame := CoordinateFastShear.run_steps P
    have hPower : (n - 2) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
    have hWide : 4 * (n + 1) ≤ (n + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right (n + 1) (by omega)
    have hGap : 150 * (n.log2 + 2) * (n + 1) ≤ 150 * (n + 1) ^ 2 + 150 * (n + 1) := by
      calc
        _ ≤ 150 * (n + 2) * (n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self n) _))
        _ = _ := by ring
    simp only [preparePolygonTriangulation, CoordinateFastShear.run_out]
    omega

end
end ConvexLean.PolygonVisibility
