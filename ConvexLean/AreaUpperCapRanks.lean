import ConvexLean.AreaUpperMergeTape
import ConvexLean.AreaRetainedRanks

/-! Transform the ordinate-sorted cap tape along with the boundary rows. -/
namespace ConvexLean.AreaEnvelope

open Cost (Counted)

def UpperMergeJob.rename {m n : ℕ} (index : Fin m → Fin n) : UpperMergeJob m → UpperMergeJob n
  | .childCap u => .childCap (index u)
  | .seamChange a b c d => .seamChange (index a) (index b) (index c) (index d)

def UpperMergeMarker.rename {m n : ℕ} (index : Fin m → Fin n) (mark : UpperMergeMarker m) : UpperMergeMarker n :=
  ⟨mark.ordinate, mark.job.rename index⟩

def rebaseUpperCaps {m n : ℕ} (index : Fin m → Fin n) (marks : List (UpperMergeMarker m)) :
    Counted (List (UpperMergeMarker n)) :=
  ⟨marks.map (UpperMergeMarker.rename index), 24 * marks.length + 4⟩

theorem rebaseUpperCaps_verified {m n : ℕ} (index : Fin m → Fin n) (marks : List (UpperMergeMarker m))
    (hSorted : marks.Pairwise fun u v => u.ordinate ≤ v.ordinate) :
    let result := rebaseUpperCaps index marks
    (∀ y, y ∈ result.out ↔ ∃ x ∈ marks, x.rename index = y) ∧
      result.out.Pairwise (fun u v => u.ordinate ≤ v.ordinate) ∧
      result.out.length = marks.length ∧ result.steps = 24 * marks.length + 4 := by
  exact ⟨fun _ => List.mem_map, hSorted.map _ (fun _ _ h => h), List.length_map _, rfl⟩

private def UpperMergeJob.compact {n : ℕ} (rank : RetainedRanks n) : UpperMergeJob n → Option (UpperMergeJob rank.old.size)
  | .childCap u => (rank.newIndex u).map UpperMergeJob.childCap
  | .seamChange a b c d => do
    let newA ← rank.newIndex a
    let newB ← rank.newIndex b
    let newC ← rank.newIndex c
    let newD ← rank.newIndex d
    pure (.seamChange newA newB newC newD)

def UpperMergeMarker.compact {n : ℕ} (rank : RetainedRanks n) (mark : UpperMergeMarker n) :
    Option (UpperMergeMarker rank.old.size) :=
  (mark.job.compact rank).map (fun job => ⟨mark.ordinate, job⟩)

def compactUpperCaps {n : ℕ} (rank : RetainedRanks n) (marks : List (UpperMergeMarker n)) :
    Counted (List (UpperMergeMarker rank.old.size)) :=
  ⟨marks.filterMap (UpperMergeMarker.compact rank), 36 * marks.length + 4⟩

theorem compactUpperCaps_verified {n : ℕ} (rank : RetainedRanks n) (marks : List (UpperMergeMarker n))
    (hSorted : marks.Pairwise fun u v => u.ordinate ≤ v.ordinate) :
    let result := compactUpperCaps rank marks
    (∀ y, y ∈ result.out ↔ ∃ x ∈ marks, x.compact rank = some y) ∧
      result.out.Pairwise (fun u v => u.ordinate ≤ v.ordinate) ∧
      result.out.length ≤ marks.length ∧ result.steps = 36 * marks.length + 4 := by
  refine ⟨fun _ => List.mem_filterMap, ?_, List.length_filterMap_le _ _, rfl⟩
  change (marks.filterMap (UpperMergeMarker.compact rank)).Pairwise _
  rw [List.pairwise_filterMap]
  apply hSorted.imp
  intro a b he u hu v hv
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact he

theorem compactUpperCaps_child {n : ℕ} (mask : Vector Bool n) (marks : List (UpperMergeMarker n))
    (hChild : ∀ mark ∈ marks, ∃ i, mark.job = .childCap i) :
    let rank := (prepareRetainedRanks mask).out
    ∀ (i : Fin rank.old.size) (y : ℝ),
      (⟨y, .childCap i⟩ : UpperMergeMarker _) ∈ (compactUpperCaps rank marks).out ↔
        (⟨y, .childCap (rank.oldIndex i)⟩ : UpperMergeMarker _) ∈ marks := by
  intro rank i y
  change _ ∈ marks.filterMap (UpperMergeMarker.compact rank) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨mark, hm, he⟩
    obtain ⟨j, hJ⟩ := hChild mark hm
    obtain ⟨job, hJob, hMark⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hy, rfl⟩ := UpperMergeMarker.mk.inj hMark
    rw [hJ] at hJob
    change (rank.newIndex j).map UpperMergeJob.childCap = some (.childCap i) at hJob
    obtain ⟨k, hk, he⟩ := Option.map_eq_some_iff.mp hJob
    have hki : k = i := UpperMergeJob.childCap.inj he
    subst k
    have hOld : rank.oldIndex i = j := (prepareRetainedRanks_newIndex mask j i).mp hk
    have hM : mark = ⟨y, .childCap (rank.oldIndex i)⟩ := by
      cases mark
      simp_all
    exact hM ▸ hm
  · intro hm
    refine ⟨_, hm, ?_⟩
    have hRead : rank.newIndex (rank.oldIndex i) = some i := (prepareRetainedRanks_verified mask).2.2.1 i
    simp [UpperMergeMarker.compact, UpperMergeJob.compact, hRead]

end ConvexLean.AreaEnvelope
