import ConvexLean.AreaOrderedSweepRun
import ConvexLean.AreaUpperAssembledClosed
import ConvexLean.AreaUpperInactiveRows
import ConvexLean.AreaUpperClosedRowMass
import ConvexLean.AreaCompactedBoundaryMass

/-! The physical nonempty rows are exactly the strict sites of the merged hull. -/
namespace ConvexLean.AreaBuckets.OrderedSweepPair

open AreaEnvelope
open Cost (Counted)
open scoped BigOperators

noncomputable section

variable {left right : List Write} {p : OrderedSweepPair left right} (r : p.Run)

def Run.keepMask : Counted (Vector Bool p.size) :=
  ⟨Vector.ofFn (fun i => !(r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining.isEmpty), 12 * p.size + 4⟩

abbrev Run.rank := (prepareRetainedRanks r.keepMask.out).out

theorem Run.active_iff_nonempty (i : Fin p.size) :
    i ∈ r.rank.activeBlock ↔ (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining ≠ [] := by
  change i ∈ (Finset.univ.image r.rank.oldIndex) ↔ _
  rw [Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  rw [← (prepareRetainedRanks_verified r.keepMask.out).2.1 i]
  simp [Run.keepMask, Vector.getElem_ofFn]

theorem selects_left (i : Fin p.size) (hi : i ∈ p.L) : p.isLeft i = true := (p.static.selectsLeft i).mpr hi

theorem selects_right (i : Fin p.size) (hi : i ∈ p.R) : p.isLeft i = false := by
  have hOut : i ∉ p.L := fun h => (lt_irrefl i) (p.static.separated i h i hi)
  exact Bool.eq_false_iff.mpr fun he => hOut ((p.static.selectsLeft i).mp he)

theorem Run.previous_none (i : Fin p.size) : (r.result.rows.getD i.val (emptyBoundaryCursor _)).previous = none := by
  rw [r.assembled]
  exact (assembledUpperRows_shape_at p.lift p.isLeft p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
    r.seam r.chain p.leftTape_valid.sorted p.rightTape_valid.sorted i).1

private theorem unionSites (p : OrderedSweepPair left right) :
    p.lift '' (↑(p.L ∪ p.R) : Set (Fin p.size)) = Set.range p.lift := by
  rw [p.static.partition, Finset.coe_univ, Set.image_univ]

private theorem all_mem_union (p : OrderedSweepPair left right) (i : Fin p.size) : i ∈ p.L ∪ p.R := by
  rw [p.static.partition]
  exact Finset.mem_univ _

theorem Run.keep_exact (i : Fin p.size) :
    i ∈ r.rank.activeBlock ↔ ∃ q, StrictSupport (Set.range p.lift) (p.lift i) q := by
  classical
  let keep := Finset.univ.filter (fun i : Fin p.size => ∃ q, StrictSupport (Set.range p.lift) (p.lift i) q)
  have hKeep (j : Fin p.size) : j ∈ keep ↔ j ∈ p.L ∪ p.R ∧
      ∃ q, StrictSupport (p.lift '' (↑(p.L ∪ p.R) : Set (Fin p.size))) (p.lift j) q := by
    rw [unionSites]
    simp [keep, all_mem_union p j]
  obtain ⟨last, hLast, hEnd⟩ := r.last
  rw [r.active_iff_nonempty]
  constructor
  · intro h
    by_contra! hNo
    have hEmpty := assembledUpperRows_inactive_empty p.lift p.strictX p.sites p.L p.R p.static.siteSet p.static.separated
      p.isLeft selects_left selects_right p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
      p.static.leftDirectory p.static.rightDirectory p.leftTape_valid p.rightTape_valid r.seam r.chain last hLast hEnd r.trace
      i (all_mem_union p i) (by rwa [unionSites])
    rw [r.assembled, hEmpty] at h
    exact h rfl
  · rintro ⟨⟨x, y⟩, hq⟩ hEmpty
    have hi : i ∈ keep := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (x, y), hq⟩
    obtain ⟨hClosed, _, _⟩ := assembledUpperRows_closed p.lift p.strictX p.sites p.L p.R p.static.siteSet p.static.separated
      p.static.turn p.isLeft selects_left selects_right p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
      p.static.leftDirectory p.static.rightDirectory p.leftTape_valid p.rightTape_valid r.seam r.chain last hLast hEnd r.trace
      ((p.leftExists).mono Finset.subset_union_left) keep hKeep
    obtain ⟨piece, hRead, _⟩ := hClosed.cover i hi y x (by
      intro u hu
      by_cases he : u = p.lift i
      · simp [he]
      · obtain ⟨j, _, rfl⟩ := hu
        exact (hq _ ⟨j, rfl⟩ he).le)
    rw [r.assembled] at hEmpty
    rw [hEmpty] at hRead
    cases hRead

theorem Run.retained_closed :
    ClosedUpperBoundaryDirectory p.lift r.rank.activeBlock r.result.rows ∧
    (∀ i ∈ r.rank.activeBlock, ∀ piece ∈ (r.result.rows.getD i.val (emptyBoundaryCursor _)).remaining,
      ∀ j ∈ pieceLabels (some piece), j ∈ r.rank.activeBlock ∧ j ≠ i ∧
        UpperHullEdge (p.lift '' (r.rank.activeBlock : Set (Fin p.size))) (p.lift i) (p.lift j)) ∧
    UpperEnvelopeCovered (Set.range p.lift) (p.lift '' (r.rank.activeBlock : Set (Fin p.size))) := by
  obtain ⟨last, hLast, hEnd⟩ := r.last
  rw [r.assembled, ← unionSites]
  exact assembledUpperRows_closed p.lift p.strictX p.sites p.L p.R p.static.siteSet p.static.separated
    p.static.turn p.isLeft selects_left selects_right p.joinedRows.out p.rows_size p.leftTape.out p.rightTape.out
    p.static.leftDirectory p.static.rightDirectory p.leftTape_valid p.rightTape_valid r.seam r.chain last hLast hEnd r.trace
    (p.leftExists.mono Finset.subset_union_left) _ (fun i => by rw [r.keep_exact, unionSites]; simp [all_mem_union p i])

end
end ConvexLean.AreaBuckets.OrderedSweepPair
