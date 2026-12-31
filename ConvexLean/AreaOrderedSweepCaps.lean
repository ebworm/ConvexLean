import ConvexLean.AreaOrderedSweepMass
import ConvexLean.AreaUpperBoundedCapSpec
import ConvexLean.AreaUpperFrontierOrigins
import ConvexLean.AreaUpperFrontierHints

/-! Recover the sorted linear-size cap tape for the next recursive merge. -/
namespace ConvexLean.AreaBuckets.OrderedSweepPair

open AreaEnvelope
open Cost (Counted)
open scoped BigOperators

noncomputable section

variable {left right : List Write} {p : OrderedSweepPair left right} (r : p.Run)

abbrev Run.switches := seamSwitchMarkers r.seam.seed.left r.seam.seed.right r.seam.sweep.segments

theorem Run.markers_sorted : r.markers.Pairwise (fun a b => a.ordinate ≤ b.ordinate) := by
  have hs := (seamSwitchMarkers_verified r.seam.sweep.segments r.seam.seed.ordinate r.chain r.seam.seed.left r.seam.seed.right).1
  exact (prepareUpperMergeTape_verified p.leftTape.out p.rightTape.out r.switches.out
    p.leftTape_valid.sorted p.rightTape_valid.sorted hs).1

theorem Run.row_order (i : Fin p.size) :
    (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore := by
  rw [r.assembled]
  exact (assembledUpperRows_shape_at p.lift p.isLeft p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
    r.seam r.chain p.leftTape_valid.sorted p.rightTape_valid.sorted i).2.1

theorem Run.last_cap (i : Fin p.size) (piece : BoundaryPiece (Fin p.size))
    (hp : (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining.getLast? = some piece) : piece.endsAt = none :=
  (assembledUpperRows_shape_at p.lift p.isLeft p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
    r.seam r.chain p.leftTape_valid.sorted p.rightTape_valid.sorted i).2.2 piece (r.assembled ▸ hp)

theorem Run.retained_domain (i : Fin p.size) :
    upperOrdinateDomain (p.lift '' (r.rank.activeBlock : Set (Fin p.size))) (p.lift i) =
      upperOrdinateDomain (p.lift '' (↑(p.L ∪ p.R) : Set (Fin p.size))) (p.lift i) := by
  have hAll : p.lift '' (↑(p.L ∪ p.R) : Set (Fin p.size)) = Set.range p.lift := by
    rw [p.static.partition, Finset.coe_univ, Set.image_univ]
  rw [hAll]
  ext y
  constructor
  · rintro ⟨x, hx⟩
    have hSlope : Set.InjOn (fun w : Lift => w.1.1) (Set.range p.lift) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
      exact congrArg p.lift (p.strictX.injective h)
    exact ⟨x, r.retained_closed.2.2.strictSupport ((Finset.finite_toSet _).image p.lift) hSlope ⟨i, rfl⟩ hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun w hw hn => ?_⟩
    obtain ⟨j, _, he⟩ := hw
    exact hx w ⟨j, he⟩ hn

abbrev Run.caps := prepareBoundedUpperCapTape r.result.rows r.markers

theorem Run.caps_valid : UpperChildCapTape p.lift r.rank.activeBlock r.result.rows r.caps.out := by
  obtain ⟨last, hLast, hEnd⟩ := r.last
  have hAll (i : Fin p.size) : i ∈ p.L ∪ p.R := p.static.partition.symm ▸ Finset.mem_univ i
  refine prepareBoundedUpperCapTape_isChildTape p.lift r.rank.activeBlock r.result.rows r.rowsSize r.markers r.markers_sorted
    r.previous_none r.row_order (fun i before piece after => r.prefix_caps i before after piece)
    (fun i hi => not_ne_iff.mp fun h => hi ((r.active_iff_nonempty i).mpr h)) ?_ ?_
  · intro i _ piece hPiece y hY
    have hCarry := assembledUpperRows_cap_requested p.lift p.isLeft p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
      r.seam r.chain p.leftTape_valid.sorted p.rightTape_valid.sorted i piece y (r.assembled ▸ hPiece) hY
    exact ((expandUpperCapRequests_verified r.markers r.markers_sorted).2.1 (y, i)).mp hCarry
  · intro i hi y hy
    refine ⟨?_, ?_⟩
    · have hy' := hy
      rw [r.retained_domain i] at hy'
      exact assembledUpperRows_frontier_requested p.lift p.strictX p.sites p.L p.R p.static.siteSet p.static.separated
        (fun a b w ha hb _ hwa hwb => p.static.turn a b w (p.static.separated a ha b hb).ne hwa.symm hwb.symm)
        p.joinedRows.out p.leftTape.out p.rightTape.out p.leftTape_valid p.rightTape_valid r.seam r.chain last hLast hEnd r.trace
        i (hAll i) y hy'
    · refine sampledClosedRow_frontier_hints p.lift p.strictX.injective r.rank.activeBlock r.result.rows r.retained_closed.1
        i hi (UpperOrdinaryStrictSample p.lift (p.L ∪ p.R) r.markers i) ?_
        (fun before piece after => r.prefix_caps i before after piece) (r.last_cap i)
        ((r.active_iff_nonempty i).mp hi) (r.samples i hi) y hy
      rintro t ⟨_, x, hx⟩
      exact ⟨x, fun w ⟨j, _, hJ⟩ hn => hx w ⟨j, hAll j, hJ⟩ hn⟩

theorem Run.caps_mass : r.caps.out.length ≤ 16 * r.rank.old.size := by
  have hLen := prepareBoundedUpperCapTape_active_length r.result.rows r.rowsSize r.markers r.markers_sorted
    r.previous_none r.row_order (fun i before piece after => r.prefix_caps i before after piece) r.rank.activeBlock r.caps_valid.owners
  have hCard : r.rank.activeBlock.card = r.rank.old.size := by
    unfold RetainedRanks.activeBlock
    rw [Finset.card_image_of_injective _ (prepareRetainedRanks_verified r.keepMask.out).1.injective, Finset.card_univ, Fintype.card_fin]
  rw [hCard] at hLen
  have hRows := r.kept_row_mass
  change r.caps.out.length ≤ _ at hLen
  omega

def Run.capWork : ℕ := p.leftTape.steps + p.rightTape.steps + r.switches.steps +
  (prepareUpperMergeTape p.leftTape.out p.rightTape.out r.switches.out).steps + r.caps.steps

theorem Run.capWork_steps : r.capWork ≤ 45000 * p.size + 2500 := by
  obtain ⟨hs, _, hLen, hSwitchWork⟩ :=
    seamSwitchMarkers_verified r.seam.sweep.segments r.seam.seed.ordinate r.chain r.seam.seed.left r.seam.seed.right
  obtain ⟨_, _, hTapeLen, hTapeWork⟩ := prepareUpperMergeTape_verified p.leftTape.out p.rightTape.out r.switches.out
    p.leftTape_valid.sorted p.rightTape_valid.sorted hs
  have hCapWork := (prepareBoundedUpperCapTape_verified r.result.rows r.rowsSize r.markers r.markers_sorted).2.2.2.2
  have hMass := r.rows_mass
  have hKept := (prepareRetainedRanks_verified r.keepMask.out).2.2.2.1
  have hCaps := Nat.add_le_add p.first.extra.mass p.second.extra.mass
  change p.first.extra.tape.length + p.second.extra.tape.length ≤ 16 * p.a.length + 16 * p.b.length at hCaps
  rw [← Nat.mul_add] at hCaps
  have hSeam := r.length
  change r.caps.steps ≤ 8 * boundaryRowsPieces r.result.rows + 12 * indexedBoundaryWork p.size r.result.rows +
    1088 * r.markers.length + 68 * p.size + 24 at hCapWork
  rw [boundaryRowsPieces_eq_indexedWork _ r.rowsSize] at hCapWork
  change r.switches.out.length ≤ r.seam.sweep.segments.length at hLen
  change r.switches.steps ≤ 24 * r.seam.sweep.segments.length + 4 at hSwitchWork
  change r.markers.length = p.leftTape.out.length + p.rightTape.out.length + r.switches.out.length at hTapeLen
  change (prepareUpperMergeTape p.leftTape.out p.rightTape.out r.switches.out).steps ≤
    56 * (p.leftTape.out.length + p.rightTape.out.length) + 28 * r.switches.out.length + 12 at hTapeWork
  have hLeft : p.leftTape.out.length = p.first.extra.tape.length := List.length_map _
  have hRight : p.rightTape.out.length = p.second.extra.tape.length := List.length_map _
  rw [hLeft, hRight] at hTapeLen hTapeWork
  change r.rank.old.size ≤ p.size at hKept
  change p.first.extra.tape.length + p.second.extra.tape.length ≤ 16 * p.size at hCaps
  unfold Run.capWork
  change (24 * p.first.extra.tape.length + 4) + (24 * p.second.extra.tape.length + 4) + r.switches.steps +
    (prepareUpperMergeTape p.leftTape.out p.rightTape.out r.switches.out).steps + r.caps.steps ≤ _
  omega

end
end ConvexLean.AreaBuckets.OrderedSweepPair
