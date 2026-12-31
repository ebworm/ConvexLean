import ConvexLean.AreaOrderedSweepCaps
import ConvexLean.AreaOrderedSweepFinish

/-! The linear ordered merge yields a certified three-dimensional upper hull. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

namespace OrderedSweepPair

variable {left right : List Write} (p : OrderedSweepPair left right)

theorem lift_range : Set.range p.lift = liftedSites (p.a ++ p.b) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    let j : Fin (p.a ++ p.b).length := Fin.cast List.length_append.symm i
    refine ⟨(indexedWrites (p.a ++ p.b)).get j, ?_, rfl⟩
    rw [indexedWrites_get]
    exact List.getElem_mem j.isLt
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hw
    refine ⟨Fin.cast List.length_append ⟨j, hj⟩, ?_⟩
    simp only [joinedChildLift, indexedWrites_get, Fin.val_cast, he]

def Run.finish {p : OrderedSweepPair left right} (r : p.Run) : IndexedSweepFinish (p.a ++ p.b) (left ++ right) p.size p.lift := by
  refine ⟨p.retainedSublist, r.keepMask.out, r.result.rows, r.caps.out, r.retained_closed.1, ?_, ?_, r.kept_row_mass,
    r.caps_valid, r.caps_mass, fun i hi => (r.keep_exact i).mp hi⟩
  · intro i hi piece hp j hj
    rcases hp with hp | hp
    · exact (r.retained_closed.2.1 i hi piece hp j hj).1
    · rw [r.previous_none i] at hp
      cases hp
  · intro _ q
    have hChildren := p.first.directory.concat_envelope p.second.directory p.leftNonempty p.rightNonempty q
    rw [← p.lift_range] at hChildren
    obtain ⟨u, hu, hU⟩ := hChildren
    obtain ⟨v, hv, hV⟩ := r.retained_closed.2.2 q
    exact ⟨v, hv, fun w hw => (hU w hw).trans (hV u hu)⟩

def join : Counted (OrderedHullState (left ++ right)) :=
  let scan := p.run
  let finish := scan.out.finish.normalize (List.length_append.symm) (fun _ => rfl)
  let keep := finish.compact
  ⟨keep.out, scan.steps + scan.out.keepMask.steps + scan.out.capWork + keep.steps + 32 * p.size + 12⟩

theorem join_steps : p.join.steps ≤ 155000 * (left.length + right.length) := by
  let scan := p.run
  let finish := scan.out.finish.normalize (List.length_append.symm) (fun _ => rfl)
  have hRowMass := scan.out.rows_mass
  have hCapMass := scan.out.caps_mass
  have hLen := Nat.add_le_add p.first.directory.retained_sublist.length_le p.second.directory.retained_sublist.length_le
  have hNonzero : 0 < left.length + right.length := Nat.add_pos_left (List.length_pos_iff.mpr p.leftNonempty) _
  have hKept := (prepareRetainedRanks_verified scan.out.keepMask.out).2.2.2.1
  have hRun := p.run_steps
  have hCaps := scan.out.capWork_steps
  have hFinish := finish.compact_steps
  have hNorm := scan.out.finish.normalize_work List.length_append.symm (fun _ => rfl)
  change indexedBoundaryWork _ finish.rows = indexedBoundaryWork p.size scan.out.result.rows ∧
    finish.caps.length = scan.out.caps.out.length at hNorm
  rw [hNorm.1, hNorm.2, List.length_append] at hFinish
  change finish.compact.steps ≤ 16 * indexedBoundaryWork p.size scan.out.result.rows + 88 * p.size +
    36 * scan.out.caps.out.length + 40 at hFinish
  change scan.out.rank.old.size ≤ p.size at hKept
  change p.size ≤ left.length + right.length at hLen
  change scan.steps ≤ 104000 * (left.length + right.length) + 16 * indexedBoundaryWork p.size scan.out.result.rows at hRun
  change scan.steps + (12 * p.size + 4) + scan.out.capWork + finish.compact.steps + 32 * p.size + 12 ≤ _
  omega

end OrderedSweepPair

def spatialOrderedMerge : OrderedSiteMerge OrderedHullState where
  empty := orderedHullEmpty
  one := orderedHullOne
  join _ _ hl hr good a b := (⟨a, b, hl, hr, good⟩ : OrderedSweepPair _ _).join
  factor := 155000
  empty_steps := by decide
  one_steps w := by change 16 ≤ 155000; decide
  join_steps _ _ hl hr good a b := (⟨a, b, hl, hr, good⟩ : OrderedSweepPair _ _).join_steps

def spatialUpperHullBuilder : UpperHullBuilder := spatialOrderedMerge.toOrderedUpperHullBuilder.toUpperHullBuilder

theorem spatialUpperHullBuilder_steps (ws : List Write) (hNonempty : ws ≠ []) (good : UpperBucketSites ws) :
    (spatialUpperHullBuilder.build ws hNonempty good).steps ≤
      spatialUpperHullBuilder.factor * (ws.length * (ws.length.log2 + 2)) :=
  spatialUpperHullBuilder.steps ws hNonempty good

end
end ConvexLean.AreaBuckets
