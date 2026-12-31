import ConvexLean.PolygonSpatialFanSolve
import ConvexLean.PolygonShear

/-! Transfer the contained maximum-area assertion through the input
shear without changing vertex indices or shoelace scores. -/

noncomputable section

namespace ConvexLean.PolygonArea

theorem det_shear (s : ℝ) (a b : Point) : det (shear s a) (shear s b) = det a b := by
  simp only [det, shear]
  ring

private theorem pathDet_shear (s : ℝ) (a : Point) (xs : List Point) :
    pathDet (shear s a) (xs.map (shear s)) = pathDet a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b tail ih => simp only [List.map_cons, pathDet, det_shear, ih]

private theorem lastFrom_shear (s : ℝ) (a : Point) (xs : List Point) :
    lastFrom (shear s a) (xs.map (shear s)) = shear s (lastFrom a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b tail ih => simp only [List.map_cons, lastFrom, ih]

theorem boundaryScore_sheared {n : ℕ} (P : Input n) (word : List (Fin n)) :
    boundaryScore (ConvexLean.sheared P) word = boundaryScore P word := by
  let s := shearCoefficient P
  change twiceSignedArea (word.map (shear s ∘ P.pt)) = twiceSignedArea (word.map P.pt)
  rw [← List.map_map]
  cases word.map P.pt with
  | nil => rfl
  | cons a tail => simp only [List.map_cons, twiceSignedArea, pathDet_shear, lastFrom_shear, det_shear]

end ConvexLean.PolygonArea

namespace ConvexLean.PolygonVisibility.FanPrepare

open AreaExhaustive (Feasible)
open EmptyDagSolve (WeightedCandidate)
open PolygonArea (boundaryScore boundaryScore_sheared)

variable {n : ℕ} {P : Input n} {R : Set Point}

theorem containedFeasible_sheared_iff (size : Option ℕ) (word : List (Fin n)) :
    containedFeasible (ConvexLean.sheared P) (shear (shearCoefficient P) '' R) size word ↔
      containedFeasible P R size word := by
  let s := shearCoefficient P
  have hPts : pts (ConvexLean.sheared P) word.toFinset = shearMap s '' pts P word.toFinset := by
    rw [pts, pts, Set.image_image]
    rfl
  have hHull : convexHull ℝ (pts (ConvexLean.sheared P) word.toFinset) = shear s '' convexHull ℝ (pts P word.toFinset) := by
    rw [hPts, ← (shearMap s).image_convexHull]
    rfl
  have hFeasible : Feasible (ConvexLean.sheared P) size word ↔ Feasible P size word :=
    ⟨fun h => ⟨h.distinct, (ccw_sheared_iff P word).mp h.ordered, h.polygon, h.requested,
      (emptyPosition_sheared_iff P word.toFinset).mp h.empty⟩,
    fun h => ⟨h.distinct, (ccw_sheared_iff P word).mpr h.ordered, h.polygon, h.requested,
      (emptyPosition_sheared_iff P word.toFinset).mpr h.empty⟩⟩
  unfold containedFeasible
  rw [hHull, hFeasible, Set.image_subset_image_iff (shear_injective s)]

theorem containedBest_sheared_iff (size : Option ℕ) (answer : Option (WeightedCandidate n)) :
    ContainedBest (ConvexLean.sheared P) (shear (shearCoefficient P) '' R) size answer ↔ ContainedBest P R size answer := by
  cases answer with
  | none => simp only [ContainedBest, containedFeasible_sheared_iff]
  | some result =>
    obtain ⟨word, score⟩ := result
    simp only [ContainedBest, containedFeasible_sheared_iff, boundaryScore_sheared]

end ConvexLean.PolygonVisibility.FanPrepare
