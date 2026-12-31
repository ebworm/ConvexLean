import ConvexLean.AreaSweepHull
import ConvexLean.AreaSweepLocator

/-! Query the exact optimizer subdivision built from certified upper hull rows. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

def bandIndexInput (n : ℕ) : Input n where
  pt i := (i.val, 0)
  distinct := by
    intro u v h
    have hv : (u.val : ℝ) = v.val := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast hv)

structure UpperQueryPlan where
  rows : Array (SweepBand × Write)
  directory : SweepDirectory rows.size

def UpperQueryPlan.locate (plan : UpperQueryPlan) (q : Point) : Counted (Option Write) :=
  let result := plan.directory.locate (fun i : Fin plan.rows.size => plan.rows[i.val].1) q
  ⟨result.out.map (fun i => plan.rows[i.val].2), result.steps + 8⟩

def prepareUpperQueryPlan (r : ℝ) (rows : List UpperWriteRow) : Counted UpperQueryPlan :=
  let bands := prepareUpperSweepBands r rows
  let storage := bands.out.toArray
  let directory := prepareSweepDirectory (bandIndexInput storage.size) (fun i : Fin storage.size => storage[i.val].1)
  ⟨⟨storage, directory.out⟩, bands.steps + directory.steps + 12 * storage.size + 8⟩

theorem upperBandArray_boundaries (rows : List (SweepBand × Write))
    (hApart : rows.Pairwise fun a b => Disjoint a.1.openRegion b.1.openRegion) :
    ∀ i j : Fin rows.toArray.size, i ≠ j →
      Disjoint rows.toArray[i.val].1.openRegion rows.toArray[j.val].1.openRegion := by
  intro i j hne
  have hi : i.val < rows.length := by simpa using i.isLt
  have hj : j.val < rows.length := by simpa using j.isLt
  have hOrder := List.pairwise_iff_getElem.mp hApart
  rcases lt_or_gt_of_ne hne with hij | hji
  · simpa using hOrder i.val j.val hi hj hij
  · exact (by simpa using hOrder j.val i.val hj hi hji :
      Disjoint rows.toArray[j.val].1.openRegion rows.toArray[i.val].1.openRegion).symm

theorem prepareUpperQueryPlan_correct {ws : List Write} (hull : UpperHullOutput ws) (hNonempty : ws ≠ [])
    (hSlope : Set.InjOn Prod.fst (liftedSites ws))
    (hTurn : ∀ u ∈ liftedSites ws, ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws,
      a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0)
    {r : ℝ} (hr : 0 < r) {q : Point} (hq : q ∈ interior (queryRectangle r)) :
    let result := (prepareUpperQueryPlan r hull.rows).out.locate q
    Best q (fun w => w ∈ ws) result.out := by
  let bands := (prepareUpperSweepBands r hull.rows).out
  let storage := bands.toArray
  let band (i : Fin storage.size) := storage[i.val].1
  obtain ⟨hLabels, hCover, hApart⟩ := prepareUpperSweepBands_geometry hull hNonempty hSlope hTurn r hr
  have hSeparates : ∀ i j, i ≠ j → Disjoint (band i).openRegion (band j).openRegion :=
    upperBandArray_boundaries bands hApart
  have hCovers (p : Point) (hp : p ∈ interior (queryRectangle r)) : ∃ i, p ∈ (band i).closedRegion := by
    obtain ⟨entry, he, hP⟩ := hCover p (interior_subset hp)
    obtain ⟨j, hj, hGet⟩ := List.mem_iff_getElem.mp he
    let i : Fin storage.size := ⟨j, by simpa [storage] using hj⟩
    refine ⟨i, ?_⟩
    change p ∈ (bands[j]'hj).1.closedRegion
    rw [hGet]
    exact hP
  obtain ⟨i, hLocated, hHit⟩ := prepareSweepDirectory_correct (bandIndexInput storage.size) band
    (queryRectangle r) hSeparates hCovers hq
  let entry := storage[i.val]
  have hEntry : entry ∈ bands := by
    have hi : i.val < bands.length := by simpa [storage] using i.isLt
    simp [entry, storage]
  obtain ⟨hInput, hCell⟩ := hLabels entry hEntry
  have hOpt := hCell hHit
  change Best q (fun w => w ∈ ws) (((prepareSweepDirectory (bandIndexInput storage.size) band).out.locate band q).out.map
    (fun j : Fin storage.size => storage[j.val].2))
  rw [hLocated, Option.map_some]
  exact ⟨hInput, fun w hw => hOpt.2 w.lift ⟨w, hw, rfl⟩⟩

end
end ConvexLean.AreaBuckets
