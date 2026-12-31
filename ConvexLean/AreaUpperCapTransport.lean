import ConvexLean.AreaUpperCapRanks
import ConvexLean.AreaUpperCapTapeSpec
import ConvexLean.AreaRetainedDirectory

/-! Transform upper-hull cap certificates along with their physical rows. -/
namespace ConvexLean.AreaEnvelope

noncomputable section

theorem UpperChildCapTape.rebase {m n : ℕ} (index : Fin m ↪ Fin n) (lift : Fin n → Lift)
    (block : Finset (Fin m)) (rows : Array (BoundaryCursorData (Fin m))) (marks : List (UpperMergeMarker m))
    (old : UpperChildCapTape (lift ∘ index) block rows marks) (out : Array (BoundaryCursorData (Fin n)))
    (hRows : ∀ i, out.getD (index i).val (emptyBoundaryCursor _) = (rows.getD i.val (emptyBoundaryCursor _)).relabel index) :
    UpperChildCapTape lift (block.map index) out (rebaseUpperCaps index marks).out := by
  have hSpec := rebaseUpperCaps_verified index marks old.sorted
  have hSet : lift '' (block.map index : Set (Fin n)) = (lift ∘ index) '' (block : Set (Fin m)) := by
    ext z
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨index i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
  have hRename (i : Fin m) (y : ℝ) (hy : (⟨y, .childCap i⟩ : UpperMergeMarker m) ∈ marks) :
      (⟨y, .childCap (index i)⟩ : UpperMergeMarker n) ∈ (rebaseUpperCaps index marks).out :=
    (hSpec.1 _).mpr ⟨_, hy, rfl⟩
  refine ⟨hSpec.2.1, ?_, ?_, ?_⟩
  · intro mark hMark
    obtain ⟨before, hb, rfl⟩ := (hSpec.1 mark).mp hMark
    obtain ⟨i, hi, he⟩ := old.owners before hb
    exact ⟨index i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by simp [UpperMergeMarker.rename, he, UpperMergeJob.rename]⟩
  · intro j hj p hp y he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    rw [hRows] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hRename i y (old.pieceCap i hi q hq y he)
  · intro j hj y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    rw [hSet] at hy
    exact hRename i y (old.domainCap i hi y hy)

theorem UpperChildCapTape.compact {n : ℕ} (mask : Vector Bool n) (lift : Fin n → Lift)
    (rows : Array (BoundaryCursorData (Fin n))) (marks : List (UpperMergeMarker n))
    (old : UpperChildCapTape lift (prepareRetainedRanks mask).out.activeBlock rows marks) :
    let rank := (prepareRetainedRanks mask).out
    UpperChildCapTape (lift ∘ rank.oldIndex) Finset.univ (compactBoundaryRows rank rows).out (compactUpperCaps rank marks).out := by
  intro rank
  have hSpec := compactUpperCaps_verified rank marks old.sorted
  have hChild (m : UpperMergeMarker n) (hm : m ∈ marks) : ∃ i, m.job = .childCap i := by
    obtain ⟨i, _, h⟩ := old.owners m hm
    exact ⟨i, h⟩
  have hCaps := compactUpperCaps_child mask marks hChild
  have hIn (i : Fin rank.old.size) : rank.oldIndex i ∈ rank.activeBlock := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hSet : (lift ∘ rank.oldIndex) '' (↑(Finset.univ : Finset (Fin rank.old.size)) : Set (Fin rank.old.size)) =
      lift '' (rank.activeBlock : Set (Fin n)) := by
    ext z
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨rank.oldIndex i, hIn i, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i, Finset.mem_univ _, rfl⟩
  refine ⟨hSpec.2.1, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨before, hb, hOut⟩ := (hSpec.1 m).mp hm
    obtain ⟨j, hJ⟩ := hChild before hb
    obtain ⟨job, hJob, rfl⟩ := Option.map_eq_some_iff.mp hOut
    cases before with
    | mk y jobBefore =>
      change jobBefore = .childCap j at hJ
      subst jobBefore
      change (rank.newIndex j).map UpperMergeJob.childCap = some job at hJob
      obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp hJob
      exact ⟨i, Finset.mem_univ _, rfl⟩
  · intro i _ p hp y hEnd
    rw [compactBoundaryRows_lookup] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hCaps i y).mpr (old.pieceCap (rank.oldIndex i) (hIn i) q hq y hEnd)
  · intro i _ y hy
    rw [hSet] at hy
    exact (hCaps i y).mpr (old.domainCap (rank.oldIndex i) (hIn i) y hy)

end
end ConvexLean.AreaEnvelope
