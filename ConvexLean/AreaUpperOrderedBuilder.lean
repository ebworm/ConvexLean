import ConvexLean.AreaUpperSiteOrder
import ConvexLean.AreaRotatedSupport

/-! Charge the sort once before the hull procedure on distinct ordered sites. -/
namespace ConvexLean.AreaBuckets

open Cost (Counted)

noncomputable section

structure OrderedUpperHullBuilder where
  build (ws : List Write) : ws ≠ [] → UpperBucketSites ws →
    (ws.Pairwise fun u v => u.lift.1.1 < v.lift.1.1) → Counted (UpperHullOutput ws)
  factor : ℕ
  steps (ws : List Write) (hNonempty : ws ≠ []) (good : UpperBucketSites ws)
    (hSorted : ws.Pairwise fun u v => u.lift.1.1 < v.lift.1.1) :
    (build ws hNonempty good hSorted).steps ≤ factor * (ws.length * (ws.length.log2 + 2))

private theorem orderUpperSites_nonempty {ws : List Write} (hNonempty : ws ≠ []) (good : UpperBucketSites ws) :
    (orderUpperSites ws).out ≠ [] := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws hNonempty
  have hSite : w.lift ∈ liftedSites ws := ⟨w, hw, rfl⟩
  rw [← (orderUpperSites_verified ws good).2.1] at hSite
  intro hEmpty
  rw [hEmpty] at hSite
  simp [liftedSites] at hSite

private theorem bucketSites_of_eq {u v : List Write} (he : liftedSites u = liftedSites v)
    (good : UpperBucketSites v) : UpperBucketSites u := by
  constructor
  · rw [he]
    exact good.distinctX
  · rw [he]
    exact good.noncollinear

private def buildUpperFromOrder (builder : OrderedUpperHullBuilder) (ws : List Write)
    (hNonempty : ws ≠ []) (good : UpperBucketSites ws) : Counted (UpperHullOutput ws) :=
  let sorted := orderUpperSites ws
  let spec := orderUpperSites_verified ws good
  let hull := builder.build sorted.out (orderUpperSites_nonempty hNonempty good) (bucketSites_of_eq spec.2.1 good) spec.2.2.1
  ⟨hull.out.transportSites spec.1 spec.2.1, sorted.steps + hull.steps + 4⟩

def OrderedUpperHullBuilder.toUpperHullBuilder (builder : OrderedUpperHullBuilder) : UpperHullBuilder where
  build := buildUpperFromOrder builder
  factor := builder.factor + 132
  steps ws hNonempty good := by
    let sorted := orderUpperSites ws
    let spec := orderUpperSites_verified ws good
    let hull := builder.build sorted.out (orderUpperSites_nonempty hNonempty good) (bucketSites_of_eq spec.2.1 good) spec.2.2.1
    let n := ws.length
    let k := sorted.out.length
    let L := n.log2 + 2
    have hPos := List.length_pos_iff.mpr hNonempty
    have hk : k ≤ n := spec.2.2.2.1
    have hSort : sorted.steps ≤ 124 * (L * max 1 n) + 12 := spec.2.2.2.2
    rw [max_eq_right hPos, Nat.mul_comm L n] at hSort
    have hKPos : k ≠ 0 := Nat.ne_of_gt (List.length_pos_iff.mpr (orderUpperSites_nonempty hNonempty good))
    have hLog := (Nat.le_log2 hPos.ne').mpr ((Nat.log2_self_le hKPos).trans hk)
    have hRate : k * (k.log2 + 2) ≤ n * L := Nat.mul_le_mul hk (Nat.add_le_add_right hLog 2)
    have hHull := (builder.steps sorted.out (orderUpperSites_nonempty hNonempty good) (bucketSites_of_eq spec.2.1 good)
      spec.2.2.1).trans (Nat.mul_le_mul_left builder.factor hRate)
    change hull.steps ≤ builder.factor * (n * L) at hHull
    have hTiny : 2 ≤ n * L := (show 2 ≤ L by unfold L; omega).trans (Nat.le_mul_of_pos_left _ hPos)
    change sorted.steps + hull.steps + 4 ≤ (builder.factor + 132) * (n * L)
    rw [Nat.add_mul]
    omega

end
end ConvexLean.AreaBuckets
