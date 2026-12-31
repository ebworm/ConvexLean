import ConvexLean.AreaSpatialUpperHull
import ConvexLean.AreaUpperRate

/-! Instantiate the batched support and all-anchor area algorithms
with the counted spatial hull constructor. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open Cost (Counted)

def runSpatialUpperSupport (writes : List Write) (queries : List TaggedQuery)
    (good : UpperBucketSites (writes.map rotateBucketWrite)) : Counted (List Answer) :=
  runRotatedSupport spatialUpperHullBuilder writes queries good

theorem runSpatialUpperSupport_verified (writes : List Write) (queries : List TaggedQuery)
    (good : UpperBucketSites (writes.map rotateBucketWrite)) :
    let result := runSpatialUpperSupport writes queries good
    let n := writes.length + queries.length
    result.out.map Prod.fst = queries ∧
      (∀ a ∈ result.out, Best a.1.query.point (fun w => w ∈ writes) a.2) ∧
      result.steps ≤ (spatialUpperHullBuilder.factor + 500070) * (n * (writes.length.log2 + 2)) + 4 := by
  exact ⟨runRotatedSupport_queryOrder spatialUpperHullBuilder writes queries good,
    runRotatedSupport_correct spatialUpperHullBuilder writes queries good,
    runRotatedSupport_site_steps spatialUpperHullBuilder writes queries good⟩

end ConvexLean.AreaBuckets

namespace ConvexLean.AreaRecurrence

open AreaBuckets (spatialUpperHullBuilder)
open Cost (Counted)
open EmptyDagSolve (WeightedCandidate)
open Projection (GeneralPosition)

def solveSpatialUpperArea {n : ℕ} (P : Input n) (hGP : GeneralPosition P) (size : Option ℕ) :
    Counted (Option (WeightedCandidate n)) :=
  solveUpperRecordedTerrain spatialUpperHullBuilder P hGP size

theorem solveSpatialUpperArea_verified {n : ℕ} (P : Input n) (hGP : GeneralPosition P) (size : Option ℕ)
    (hSize : ∀ k, size = some k → 3 ≤ k) :
    AreaExhaustive.GeometricBest P size (solveSpatialUpperArea P hGP size).out ∧
      (solveSpatialUpperArea P hGP size).steps ≤
        (3000 * (spatialUpperHullBuilder.factor + 500070) + 5000000200) *
          (n + 1) ^ 2 * (layerCount size + 1) * (n.log2 + 2) ^ 4 :=
  solveUpperRecordedTerrain_verified spatialUpperHullBuilder P hGP size hSize

theorem solveSpatialUpperArea_unrestricted_verified {n : ℕ} (P : Input n) (hGP : GeneralPosition P) :
    AreaExhaustive.GeometricBest P none (solveSpatialUpperArea P hGP none).out ∧
      (solveSpatialUpperArea P hGP none).steps ≤
        (6000 * (spatialUpperHullBuilder.factor + 500070) + 10000000400) * (n + 1) ^ 2 * (n.log2 + 2) ^ 4 := by
  obtain ⟨hCorrect, hRate⟩ := solveSpatialUpperArea_verified P hGP none (by simp)
  refine ⟨hCorrect, hRate.trans_eq ?_⟩
  simp only [layerCount]
  ring

theorem solveSpatialUpperArea_exact_verified {n : ℕ} (P : Input n) (hGP : GeneralPosition P)
    (k : ℕ) (hk : 3 ≤ k) :
    AreaExhaustive.GeometricBest P (some k) (solveSpatialUpperArea P hGP (some k)).out ∧
      (solveSpatialUpperArea P hGP (some k)).steps ≤
        (3000 * (spatialUpperHullBuilder.factor + 500070) + 5000000200) * (n + 1) ^ 2 * k * (n.log2 + 2) ^ 4 := by
  have hLayers : layerCount (some k) + 1 = k := by simp only [layerCount]; omega
  simpa only [hLayers] using solveSpatialUpperArea_verified P hGP (some k) (fun j hj => Option.some.inj hj ▸ hk)

end ConvexLean.AreaRecurrence
