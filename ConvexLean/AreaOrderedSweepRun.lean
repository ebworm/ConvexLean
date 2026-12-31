import ConvexLean.AreaOrderedSweepInput
import ConvexLean.AreaUpperMergeDriver

/-! Run the actual seam and boundary assembly on two compact child hulls. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

structure OrderedSweepPair (left right : List Write) where
  first : OrderedHullState left
  second : OrderedHullState right
  leftNonempty : left ≠ []
  rightNonempty : right ≠ []
  ordered : OrderedSiteList (left ++ right)

namespace OrderedSweepPair

variable {left right : List Write} (p : OrderedSweepPair left right)

abbrev a := p.first.directory.retained
abbrev b := p.second.directory.retained
abbrev size := p.a.length + p.b.length
abbrev lift := joinedChildLift p.a p.b
abbrev L : Finset (Fin p.size) := Finset.univ.map (leftBoundaryIndex p.a.length p.b.length)
abbrev R : Finset (Fin p.size) := Finset.univ.map (rightBoundaryIndex p.a.length p.b.length)
def isLeft : Fin p.size → Bool :=
  let cutoff := p.a.length
  fun i => decide (i.val < cutoff)
abbrev sites := List.finRange p.size
abbrev joinedRows := concatBoundaryRows p.first.directory.rows p.second.directory.rows
abbrev leftTape := rebaseUpperCaps (leftBoundaryIndex p.a.length p.b.length) p.first.extra.tape
abbrev rightTape := rebaseUpperCaps (rightBoundaryIndex p.a.length p.b.length) p.second.extra.tape

theorem retainedSublist : (p.a ++ p.b).Sublist (left ++ right) :=
  p.first.directory.retained_sublist.append p.second.directory.retained_sublist

theorem strictX : StrictMono fun i => (p.lift i).1.1 :=
  joinedChildLift_strict (p.ordered.sublist p.retainedSublist)

theorem static : IndexedUpperStatic p.lift p.isLeft p.sites p.L p.R p.joinedRows.out :=
  orderedChildSweep_static p.first p.second p.ordered

theorem leftTape_valid : UpperChildCapTape p.lift p.L p.joinedRows.out p.leftTape.out := by
  have hLift : p.lift ∘ leftBoundaryIndex p.a.length p.b.length = fun i => ((indexedWrites p.a).get i).lift := by
    funext i
    exact joinedChildLift_left p.a p.b i
  exact UpperChildCapTape.rebase _ p.lift _ _ _ (hLift.symm ▸ p.first.extra.valid) _
    (concatBoundaryRows_verified _ _ p.first.directory.size p.second.directory.size).2.1

theorem rightTape_valid : UpperChildCapTape p.lift p.R p.joinedRows.out p.rightTape.out := by
  have hLift : p.lift ∘ rightBoundaryIndex p.a.length p.b.length = fun i => ((indexedWrites p.b).get i).lift := by
    funext i
    exact joinedChildLift_right p.a p.b i
  exact UpperChildCapTape.rebase _ p.lift _ _ _ (hLift.symm ▸ p.second.extra.valid) _
    (concatBoundaryRows_verified _ _ p.first.directory.size p.second.directory.size).2.2.1

theorem leftExists : p.L.Nonempty := by
  let i : Fin p.a.length := ⟨0, List.length_pos_iff.mpr (p.first.directory.retained_ne_nil p.leftNonempty)⟩
  exact ⟨_, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

theorem rightExists : p.R.Nonempty := by
  let i : Fin p.b.length := ⟨0, List.length_pos_iff.mpr (p.second.directory.retained_ne_nil p.rightNonempty)⟩
  exact ⟨_, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

theorem rows_size : p.joinedRows.out.size = p.size :=
  (concatBoundaryRows_verified _ _ p.first.directory.size p.second.directory.size).1

theorem joinedRows_mass : indexedBoundaryWork p.size p.joinedRows.out ≤ 14 * p.size := by
  rw [← boundaryRowsPieces_eq_indexedWork _ p.rows_size,
    (concatBoundaryRows_verified _ _ p.first.directory.size p.second.directory.size).2.2.2.1,
    boundaryRowsPieces_eq_indexedWork _ p.first.directory.size, boundaryRowsPieces_eq_indexedWork _ p.second.directory.size,
    Nat.mul_add]
  exact Nat.add_le_add p.first.directory.mass p.second.directory.mass

abbrev merged := mergeClosedUpperRows p.lift p.strictX p.isLeft p.sites p.joinedRows.out p.leftTape.out p.rightTape.out

structure Run where
  seam : FullUpperSweep p.size
  result : AssembledUpperRows p.size
  assembled : result = (assembleUpperRows p.lift p.isLeft p.joinedRows.out p.leftTape.out p.rightTape.out seam).out
  chain : BridgeChain seam.sweep.segments seam.seed.ordinate
  length : seam.sweep.segments.length ≤ 20 * p.size + 2
  last : ∃ piece, seam.sweep.segments.getLast? = some piece ∧ piece.top = none
  trace : ∀ y, SpatialBridge.Valid p.lift y p.sites p.L p.R (some (fullUpperBridgeAt p.lift seam y))
  rowsSize : result.rows.size = p.size

theorem merged_verified : ∃ seam result, p.merged.out = some (seam, result) ∧ seam.sweep.complete = true ∧
    (∀ y, SpatialBridge.Valid p.lift y p.sites p.L p.R (some (fullUpperBridgeAt p.lift seam y))) ∧
    result.rows.size = p.size ∧ result.caps.Pairwise (fun a b => a.ordinate ≤ b.ordinate) ∧
    p.merged.steps ≤ 3528 * indexedBoundaryWork p.size p.joinedRows.out + 24924 * p.size + 192 * p.sites.length +
      1488 * (p.leftTape.out.length + p.rightTape.out.length) + 16 * boundaryRowsPieces result.rows + 3916 :=
  mergeClosedUpperRows_verified_run p.lift p.strictX p.isLeft p.sites p.joinedRows.out p.rows_size p.L p.R p.static
    (List.pairwise_lt_finRange _) p.leftExists p.rightExists p.leftTape.out p.rightTape.out p.leftTape_valid.sorted p.rightTape_valid.sorted

theorem merged_seam_of_some (seam : FullUpperSweep p.size) (result : AssembledUpperRows p.size)
    (h : p.merged.out = some (seam, result)) :
    (prepareCompleteChildUpperSweep p.lift p.strictX p.isLeft p.sites p.joinedRows.out).out = some seam ∧
      result = (assembleUpperRows p.lift p.isLeft p.joinedRows.out p.leftTape.out p.rightTape.out seam).out := by
  change (mergeClosedUpperRows p.lift p.strictX p.isLeft p.sites p.joinedRows.out p.leftTape.out p.rightTape.out).out =
    some (seam, result) at h
  cases hReturned : (prepareCompleteChildUpperSweep p.lift p.strictX p.isLeft p.sites p.joinedRows.out).out with
  | none => simp [mergeClosedUpperRows, hReturned] at h
  | some returned =>
    simp only [mergeClosedUpperRows, hReturned, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

def run : Counted p.Run := by
  have hVerified := p.merged_verified
  refine match h : p.merged.out with
  | none => False.elim ?_
  | some (seam, result) => ⟨⟨seam, result, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    p.joinedRows.steps + p.leftTape.steps + p.rightTape.steps + p.merged.steps + 512 * p.size + 12⟩
  · obtain ⟨s, r, he, _⟩ := hVerified
    rw [h] at he
    cases he
  · exact (p.merged_seam_of_some seam result h).2
  · exact (prepareFullUpperSweep_returned_chain p.lift p.strictX p.isLeft p.sites p.joinedRows.out _ seam
      (p.merged_seam_of_some seam result h).1).1
  · have hLen := (prepareFullUpperSweep_returned_chain p.lift p.strictX p.isLeft p.sites p.joinedRows.out _ seam
      (p.merged_seam_of_some seam result h).1).2.1
    have hMass := p.joinedRows_mass
    change seam.sweep.segments.length ≤ indexedBoundaryWork p.size p.joinedRows.out + 6 * p.size + 2 at hLen
    omega
  · obtain ⟨s, r, he, hDone, _⟩ := hVerified
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans he))
    exact (prepareFullUpperSweep_returned_chain p.lift p.strictX p.isLeft p.sites p.joinedRows.out _ seam
      (p.merged_seam_of_some seam result h).1).2.2 hDone
  · obtain ⟨s, r, he, _, hTrace, _⟩ := hVerified
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans he))
    exact hTrace
  · obtain ⟨s, r, he, _, _, hSize, _⟩ := hVerified
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans he))
    exact hSize

theorem run_steps : p.run.steps ≤ 104000 * (left.length + right.length) +
    16 * indexedBoundaryWork p.size p.run.out.result.rows := by
  obtain ⟨seam, result, hRun, _, _, hSize, _, hSteps⟩ := p.merged_verified
  have hConcat := concatOrderedDirectories_steps p.first.directory p.second.directory
  have hPieces := p.joinedRows_mass
  have hLen := Nat.add_le_add p.first.directory.retained_sublist.length_le p.second.directory.retained_sublist.length_le
  have hCaps := Nat.add_le_add p.first.extra.mass p.second.extra.mass
  have hNonzero : 0 < left.length + right.length := Nat.add_pos_left (List.length_pos_iff.mpr p.leftNonempty) _
  simp only [boundaryRowsPieces_eq_indexedWork _ hSize, rebaseUpperCaps, List.length_map, List.length_finRange] at hSteps
  simp only [run]
  split
  · rename_i hNone
    have he := hNone.symm.trans hRun
    cases he
  rename_i returned data hSome
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hSome.symm.trans hRun))
  change p.joinedRows.steps + (24 * p.first.extra.tape.length + 4) + (24 * p.second.extra.tape.length + 4) +
    p.merged.steps + 512 * p.size + 12 ≤ _
  change p.joinedRows.steps ≤ 256 * (left.length + right.length) + 8 at hConcat
  change p.size ≤ left.length + right.length at hLen
  change p.first.extra.tape.length + p.second.extra.tape.length ≤ 16 * p.a.length + 16 * p.b.length at hCaps
  change p.merged.steps ≤ 3528 * indexedBoundaryWork p.size p.joinedRows.out + 24924 * p.size + 192 * p.size +
    1488 * (p.first.extra.tape.length + p.second.extra.tape.length) + 16 * indexedBoundaryWork p.size data.rows + 3916 at hSteps
  dsimp only [size] at hPieces hLen hSteps ⊢
  omega

end OrderedSweepPair
end
end ConvexLean.AreaBuckets
