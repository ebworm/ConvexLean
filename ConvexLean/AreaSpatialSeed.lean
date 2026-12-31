import ConvexLean.AreaPlane
import ConvexLean.AreaLocationBackend

/-! A counted scan returns the first site outside the plane of three seed
lifts, retaining the other input sites on both sides of the fourth vertex. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open AreaEnvelope (LiftPlane liftDet throughLifts throughLifts_contains_iff throughLifts_anchors)
open Cost (Counted)
open scoped Classical

structure SpatialSeed where
  before : List Write
  fourth : Write
  after : List Write

def findSpatialSeed (a b c : Write) : List Write → Counted (Option SpatialSeed)
  | [] => ⟨none, 4⟩
  | w :: tail =>
    if liftDet a.lift b.lift c.lift w.lift = 0 then
      let rest := findSpatialSeed a b c tail
      ⟨rest.out.map (fun seed => ⟨w :: seed.before, seed.fourth, seed.after⟩), rest.steps + 38⟩
    else
      ⟨some ⟨[], w, tail⟩, 38⟩

theorem findSpatialSeed_verified (a b c : Write) (tail : List Write) :
    let found := findSpatialSeed a b c tail
    (match found.out with
    | none => ∀ w ∈ tail, liftDet a.lift b.lift c.lift w.lift = 0
    | some seed =>
      tail = seed.before ++ seed.fourth :: seed.after ∧
        (∀ w ∈ seed.before, liftDet a.lift b.lift c.lift w.lift = 0) ∧
        liftDet a.lift b.lift c.lift seed.fourth.lift ≠ 0) ∧
    found.steps ≤ 38 * tail.length + 4 := by
  induction tail with
  | nil => simp [findSpatialSeed]
  | cons w tail ih =>
    by_cases hw : liftDet a.lift b.lift c.lift w.lift = 0
    · obtain ⟨hOut, hSteps⟩ := ih
      cases h : (findSpatialSeed a b c tail).out with
      | none =>
        rw [h] at hOut
        constructor
        · simpa [findSpatialSeed, hw, h] using And.intro hw hOut
        · simp only [findSpatialSeed, if_pos hw, List.length_cons, Nat.mul_succ]
          omega
      | some seed =>
        rw [h] at hOut
        obtain ⟨hTail, hBefore, hFourth⟩ := hOut
        constructor
        · simp only [findSpatialSeed, if_pos hw, h, Option.map_some, List.cons_append,
            List.cons.injEq, true_and, List.forall_mem_cons]
          exact ⟨hTail, ⟨hw, hBefore⟩, hFourth⟩
        · simp only [findSpatialSeed, if_pos hw, List.length_cons, Nat.mul_succ]
          omega
    · constructor
      · simp [findSpatialSeed, hw]
      · simp only [findSpatialSeed, if_neg hw, List.length_cons, Nat.mul_succ]
        omega

theorem findSpatialSeed_coplanar (a b c : Write) (tail : List Write)
    (hTurn : orient a.lift.1 b.lift.1 c.lift.1 ≠ 0)
    (hNone : (findSpatialSeed a b c tail).out = none) :
    ∀ w ∈ a :: b :: c :: tail, (throughLifts a.lift b.lift c.lift).Contains w.lift := by
  have hAll := (findSpatialSeed_verified a b c tail).1
  rw [hNone] at hAll
  have hAnchors := throughLifts_anchors a.lift b.lift c.lift hTurn
  simp only [List.forall_mem_cons]
  exact ⟨hAnchors.1, hAnchors.2.1, hAnchors.2.2,
    fun w hw => (throughLifts_contains_iff a.lift b.lift c.lift w.lift hTurn).mpr (hAll w hw)⟩

theorem findSpatialSeed_of_nonplanar (a b c : Write) (tail : List Write)
    (hTurn : orient a.lift.1 b.lift.1 c.lift.1 ≠ 0)
    (hNonplanar : ¬ ∃ plane : LiftPlane, ∀ w ∈ a :: b :: c :: tail, plane.Contains w.lift) :
    ∃ seed, (findSpatialSeed a b c tail).out = some seed := by
  cases hOut : (findSpatialSeed a b c tail).out with
  | some seed => exact ⟨seed, rfl⟩
  | none => exact (hNonplanar ⟨_, findSpatialSeed_coplanar a b c tail hTurn hOut⟩).elim

end ConvexLean.AreaBuckets
