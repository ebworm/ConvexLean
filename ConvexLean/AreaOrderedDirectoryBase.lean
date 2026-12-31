import ConvexLean.AreaClosedBoundaryBase
import ConvexLean.AreaRecursiveUpperHull

/-! The empty and singleton states of the ordered hull recursion. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

def prepareEmptyOrderedDirectory (pieceFactor : ℕ) : Counted (CertifiedOrderedDirectory pieceFactor []) :=
  ⟨⟨[], List.Sublist.slnil, fun h => (h rfl).elim, #[], rfl,
    ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩,
    by simp [indexedBoundaryWork]⟩, 4⟩

def prepareOneOrderedDirectory (pieceFactor : ℕ) (hFactor : 1 ≤ pieceFactor) (w : Write) :
    Counted (CertifiedOrderedDirectory pieceFactor [w]) :=
  let spec := prepareSingletonBoundary_verified fun i => ((indexedWrites [w]).get i).lift
  have cover : UpperEnvelopeCovered (liftedSites [w]) (liftedSites [w]) := by
    intro q
    refine ⟨w.lift, ⟨w, List.mem_singleton_self _, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain rfl := List.mem_singleton.mp hv
    exact le_rfl
  ⟨⟨[w], List.Sublist.refl _, fun _ => cover, prepareSingletonBoundary.out, spec.1, spec.2, by
    change indexedBoundaryWork 1 prepareSingletonBoundary.out ≤ pieceFactor * 1
    simpa [prepareSingletonBoundary_mass] using hFactor⟩, prepareSingletonBoundary.steps + 4⟩

end ConvexLean.AreaBuckets
