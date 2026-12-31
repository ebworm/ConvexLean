import ConvexLean.AreaPlanarPrepare
import ConvexLean.AreaBatch

/-! Prepare the coplanar case directly from a bucket's write records. -/
namespace ConvexLean.AreaBuckets

open Cost (Counted)
open AreaEnvelope (LiftPlane value prepareLiftSupport coplanarQuery prepareLiftSupport_verified)

noncomputable section

private def coordinate (w : Write) : ℝ := w.lift.1.2

private def writeLE (a b : Write) : Bool := decide (coordinate a ≤ coordinate b)

structure RankedWrites (writes : List Write) where
  rows : Vector Write writes.length
  perm : rows.toList.Perm writes
  ordered : StrictMono fun i : Fin writes.length => coordinate (rows.get i)

def rankWrites (writes : List Write) (hDistinct : (writes.map coordinate).Nodup) : Counted (RankedWrites writes) := by
  let sorted := Cost.sort writeLE 16 writes
  have hPerm : sorted.out.Perm writes := Cost.sort_perm _ _ _
  have hLength := hPerm.length_eq
  have hOrder : sorted.out.Pairwise (fun a b => coordinate a ≤ coordinate b) := by
    apply (Cost.sort_pairwise writeLE 16 writes ?_ ?_).imp
    · simpa [writeLE]
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) : coordinate a ≤ coordinate c)
    · intro a b
      rcases le_total (coordinate a) (coordinate b) with h | h <;> simp [writeLE, h]
  have hNe : (sorted.out.map coordinate).Nodup := (hPerm.map coordinate).nodup_iff.mpr hDistinct
  have hPair : sorted.out.Pairwise (fun a b => coordinate a ≠ coordinate b) :=
    List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hNe)
  let rows : Vector Write writes.length := ⟨sorted.out.toArray, by simp [hLength]⟩
  refine ⟨⟨rows, ?_, ?_⟩, sorted.steps + 12 * writes.length + 8⟩
  · change sorted.out.toArray.toList.Perm writes
    simpa using hPerm
  · intro a b hab
    have ha : a.val < sorted.out.length := by simpa [hLength] using a.isLt
    have hb : b.val < sorted.out.length := by simpa [hLength] using b.isLt
    have hAB := List.pairwise_iff_getElem.mp hOrder a.val b.val ha hb hab
    have hDiff := List.pairwise_iff_getElem.mp hPair a.val b.val ha hb hab
    change coordinate (sorted.out.toArray[a.val]'(by simpa using ha)) < coordinate (sorted.out.toArray[b.val]'(by simpa using hb))
    rw [List.getElem_toArray, List.getElem_toArray]
    exact hAB.lt_of_ne hDiff

theorem rankWrites_steps (writes : List Write) (hDistinct : (writes.map coordinate).Nodup) :
    (rankWrites writes hDistinct).steps ≤ 124 * ((writes.length + 1) * (writes.length.log2 + 2)) + 8 := by
  have h := Cost.sort_steps_log writeLE 16 writes
  let capacity := (writes.length + 1) * (writes.length.log2 + 2)
  have hc : (writes.length.log2 + 2) * max 1 writes.length ≤ capacity := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.max_le.mpr ⟨Nat.succ_pos _, Nat.le_succ _⟩)
  have hSort : (Cost.sort writeLE 16 writes).steps ≤ 112 * capacity := h.trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hc)
  have hLen := (Nat.le_succ writes.length).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < writes.length.log2 + 2))
  change (Cost.sort writeLE 16 writes).steps + 12 * writes.length + 8 ≤ 124 * capacity + 8
  change writes.length ≤ capacity at hLen
  omega

theorem RankedWrites.mem_iff {writes : List Write} (r : RankedWrites writes) (w : Write) :
    w ∈ writes ↔ ∃ i : Fin writes.length, r.rows.get i = w := by
  rw [← r.perm.mem_iff]
  constructor
  · intro hw
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
    have hLen : r.rows.toList.length = writes.length := Vector.length_toList
    refine ⟨⟨i, hi.trans_eq hLen⟩, ?_⟩
    change r.rows[i]'(hi.trans_eq hLen) = w
    simpa only [Vector.getElem_toList] using he
  · rintro ⟨i, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i.val, by simpa using i.isLt, by simp [Vector.get]⟩

structure CoplanarWriteQueries (ws : List Write) where
  query : Point → Counted (Option Write)
  correct : ∀ q, Best q (fun w => w ∈ ws) (query q).out
  steps : ∀ q, (query q).steps ≤ 16 * (ws.length.log2 + 2) + 32

def prepareCoplanarWrites (ws : List Write) (hKeys : (ws.map coordinate).Nodup)
    (plane : LiftPlane) (hPlane : ∀ w ∈ ws, plane.Contains w.lift) : Counted (CoplanarWriteQueries ws) := by
  let ranked := rankWrites ws hKeys
  let lifts := fun i => (ranked.out.rows.get i).lift
  have hRank : StrictMono fun i => (lifts i).1.2 := ranked.out.ordered
  let prepared := prepareLiftSupport lifts hRank
  let ask := fun q => coplanarQuery prepared.out plane q
  have hLift i : plane.Contains (lifts i) := hPlane _ ((ranked.out.mem_iff _).mpr ⟨i, rfl⟩)
  refine ⟨⟨fun q => let z := ask q; ⟨z.out.map ranked.out.rows.get, z.steps + 8⟩, ?_, ?_⟩,
    ranked.steps + prepared.steps + 8⟩
  · intro q
    have h := (prepareLiftSupport_verified lifts hRank plane hLift q).1
    change Best q (fun w => w ∈ ws) ((coplanarQuery (prepareLiftSupport lifts hRank).out plane q).out.map ranked.out.rows.get)
    cases hr : (coplanarQuery (prepareLiftSupport lifts hRank).out plane q).out with
    | none =>
      rw [hr] at h
      have hNil := List.length_eq_zero_iff.mp h
      simp [hNil, Best]
    | some i =>
      rw [hr] at h
      refine ⟨(ranked.out.mem_iff _).mpr ⟨i, rfl⟩, ?_⟩
      intro w hw
      obtain ⟨j, rfl⟩ := (ranked.out.mem_iff w).mp hw
      exact h j
  · intro q
    exact Nat.add_le_add_right (prepareLiftSupport_verified lifts hRank plane hLift q).2.2 8

theorem prepareCoplanarWrites_steps (ws : List Write) (hKeys : (ws.map coordinate).Nodup)
    (plane : LiftPlane) (hPlane : ∀ w ∈ ws, plane.Contains w.lift) :
    (prepareCoplanarWrites ws hKeys plane hPlane).steps ≤ 1128 * ((ws.length + 1) * (ws.length.log2 + 2)) + 16 := by
  have hRank := rankWrites_steps ws hKeys
  let R := (rankWrites ws hKeys).out
  have hPrep := AreaEnvelope.preparePlanar_steps (AreaEnvelope.liftTerrain (fun i => (R.rows.get i).lift) R.ordered)
  change (rankWrites ws hKeys).steps + _ + 8 ≤ _
  exact (Nat.add_le_add_right (Nat.add_le_add hRank hPrep) 8).trans_eq (by ring)

end
end ConvexLean.AreaBuckets
