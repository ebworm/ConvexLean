import ConvexLean.AreaOrderedSweepKeep

/-! The assembled rows have bounded total size over their strict support sites. -/
namespace ConvexLean.AreaBuckets.OrderedSweepPair

open AreaEnvelope
open scoped BigOperators

noncomputable section

variable {left right : List Write} {p : OrderedSweepPair left right} (r : p.Run)

abbrev Run.markers := (prepareUpperMergeTape p.leftTape.out p.rightTape.out
  (seamSwitchMarkers r.seam.seed.left r.seam.seed.right r.seam.sweep.segments).out).out

theorem Run.prefix_caps (i : Fin p.size) (before after : List (BoundaryPiece (Fin p.size))) (piece : BoundaryPiece (Fin p.size))
    (hSplit : (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining = before ++ piece :: after) :
    ∀ q ∈ before, ∃ cap, q.endsAt = some cap :=
  assembledUpperRows_prefix_caps p.lift p.isLeft p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out r.seam r.chain
    p.leftTape_valid.sorted p.rightTape_valid.sorted i before after piece (r.assembled ▸ hSplit)

theorem Run.samples (i : Fin p.size) (hi : i ∈ r.rank.activeBlock) :
    UpperReversedSamples (UpperOrdinaryStrictSample p.lift (p.L ∪ p.R) r.markers i)
      (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining.reverse := by
  obtain ⟨witness, hw⟩ := (r.keep_exact i).mp hi
  obtain ⟨last, hLast, hEnd⟩ := r.last
  have hAll : p.lift '' (↑(p.L ∪ p.R) : Set (Fin p.size)) = Set.range p.lift := by
    rw [p.static.partition, Finset.coe_univ, Set.image_univ]
  have hIn : i ∈ p.L ∪ p.R := p.static.partition.symm ▸ Finset.mem_univ i
  rw [r.assembled]
  exact assembledUpperRows_samples p.lift p.strictX p.sites p.L p.R p.static.siteSet p.static.separated
    (fun a b w ha hb _ hwa hwb => p.static.turn a b w (p.static.separated a ha b hb).ne hwa.symm hwb.symm)
    p.isLeft selects_left selects_right p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
    p.static.leftDirectory p.static.rightDirectory p.leftTape_valid p.rightTape_valid r.seam r.chain last hLast hEnd r.trace
    i hIn witness (hAll.symm ▸ hw)

theorem Run.directional (i : Fin p.size) (hi : i ∈ r.rank.activeBlock) :
    let pieces := (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining
    (∀ piece ∈ pieces, boundaryPieceCanonical p.lift i piece) ∧
    directionalLabelRuns (fun piece => piece.west.map BoundaryLimit.neighbor) pieces ∧
    directionalLabelRuns (fun piece => piece.east.map BoundaryLimit.neighbor) pieces := by
  have hSame (v : Fin p.size) : v ∈ p.L ∪ p.R := p.static.partition.symm ▸ Finset.mem_univ v
  refine sampledClosedRow_directional p.lift p.strictX.injective r.rank.activeBlock r.result.rows r.retained_closed.1 i hi
    (UpperOrdinaryStrictSample p.lift (p.L ∪ p.R) r.markers i) ?_ ?_
    (fun before piece after => r.prefix_caps i before after piece) (r.samples i hi)
  · rintro y ⟨_, x, hx⟩
    refine ⟨x, fun w hw hn => ?_⟩
    obtain ⟨j, _, rfl⟩ := hw
    exact hx _ ⟨j, hSame j, rfl⟩ hn
  · rintro v hv _ w ⟨j, _, rfl⟩ hc hd
    exact p.static.turn i v j hv.symm (fun he => hc (congrArg p.lift he.symm)) (fun he => hd (congrArg p.lift he.symm))

theorem Run.kept_row_mass :
    (∑ i ∈ r.rank.activeBlock, (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining.length) ≤ 14 * r.rank.old.size := by
  have hRanks := prepareRetainedRanks_verified r.keepMask.out
  refine activeBoundaryRows_mass_of_coalesced r.rank p.lift r.result.rows hRanks.1 p.strictX.injective hRanks.2.2.1
    (fun i hi => (r.directional i hi).2.1) (fun i hi => (r.directional i hi).2.2) ?_ r.retained_closed.2.1
  intro i hi
  have hLeft (m : UpperMergeMarker p.size) (hm : m ∈ p.leftTape.out) : m.job.isSeam = false := by
    obtain ⟨j, _, he⟩ := p.leftTape_valid.owners m hm
    simp [he, UpperMergeJob.isSeam]
  have hRight (m : UpperMergeMarker p.size) (hm : m ∈ p.rightTape.out) : m.job.isSeam = false := by
    obtain ⟨j, _, he⟩ := p.rightTape_valid.owners m hm
    simp [he, UpperMergeJob.isSeam]
  have hChange := assembledUpperRows_bounds_change p.lift p.isLeft p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
    r.seam r.chain p.leftTape_valid.sorted p.rightTape_valid.sorted hLeft hRight i
  rw [← r.assembled] at hChange
  exact boundaryBoundsChange_directional p.lift i _ (r.directional i hi).1 hChange

theorem Run.rows_mass : indexedBoundaryWork p.size r.result.rows ≤ 14 * r.rank.old.size := by
  have hZero (i : Fin p.size) (_ : i ∈ Finset.univ) (hi : i ∉ r.rank.activeBlock) :
      (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining.length = 0 := by
    have he := not_ne_iff.mp (fun h => hi ((r.active_iff_nonempty i).mpr h))
    rw [he]
    rfl
  have hSum := Finset.sum_subset (Finset.subset_univ r.rank.activeBlock) hZero
  exact hSum.ge.trans r.kept_row_mass

end
end ConvexLean.AreaBuckets.OrderedSweepPair
