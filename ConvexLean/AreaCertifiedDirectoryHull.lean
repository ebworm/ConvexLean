import ConvexLean.AreaDirectoryWitnesses
import ConvexLean.AreaUpperDirectoryOutput

/-! Turn a completed closed directory directly into the upper hull query input. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

private theorem vectorGet_toList {n : ℕ} (writes : Vector Write n) (i : Fin n) :
    writes.toList[i.val]'(by simp) = writes.get i := by
  rw [Vector.getElem_toList, ← Vector.getElem_toArray]
  rfl

private theorem vector_liftedSites {n : ℕ} (writes : Vector Write n) :
    Set.range (fun i : Fin n => (writes.get i).lift) = liftedSites writes.toList := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i.val < writes.toList.length := by simp
    exact ⟨writes.get i, vectorGet_toList writes i ▸ (List.getElem_mem hi : writes.toList[i.val] ∈ writes.toList), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
    have hin : i < n := by simpa using hi
    exact ⟨⟨i, hin⟩, congrArg Write.lift ((vectorGet_toList writes ⟨i, hin⟩).symm.trans he)⟩

def certifiedDirectoryHull {n : ℕ} (writes : Vector Write n) (directory : Array (BoundaryCursorData (Fin n)))
    (hX : StrictMono fun i => (writes.get i).lift.1.1)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (writes.get a).lift.1 (writes.get b).lift.1 (writes.get c).lift.1 ≠ 0)
    (certified : ClosedUpperBoundaryDirectory (fun i => (writes.get i).lift) Finset.univ directory) :
    Counted (UpperHullOutput writes.toList) := by
  let witnesses := prepareDirectoryWitnesses directory
  have hSpec := prepareDirectoryWitnesses_verified (fun i => (writes.get i).lift) hX directory certified
  have hStrict := hSpec.2.1
  have hCover := hSpec.2.2
  have hFrom (i : Fin n) : writes.get i ∈ writes.toList := by
    have hi : i.val < writes.toList.length := by simp
    exact vectorGet_toList writes i ▸ (List.getElem_mem hi : writes.toList[i.val] ∈ writes.toList)
  have hRange := vector_liftedSites writes
  rw [hRange] at hStrict hCover
  let hull := prepareDirectoryHull writes directory witnesses.out hFrom hRange hX hTurn certified.toUpperBoundaryDirectory
    hSpec.1 hStrict hCover
  exact ⟨hull.out, witnesses.steps + hull.steps + 8⟩

theorem certifiedDirectoryHull_steps {n : ℕ} (writes : Vector Write n) (directory : Array (BoundaryCursorData (Fin n)))
    (hX : StrictMono fun i => (writes.get i).lift.1.1)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (writes.get a).lift.1 (writes.get b).lift.1 (writes.get c).lift.1 ≠ 0)
    (certified : ClosedUpperBoundaryDirectory (fun i => (writes.get i).lift) Finset.univ directory) :
    let mass := indexedBoundaryWork n directory
    (certifiedDirectoryHull writes directory hX hTurn certified).steps ≤
      (208 * ((2 * mass + 2).log2 + 2) + 80) * (mass + n) + 96 * mass + 28 * n + 24 := by
  let mass := indexedBoundaryWork n directory
  let witnesses := prepareDirectoryWitnesses directory
  have hUnique := (prepareDirectoryWitnesses_verified (fun i => (writes.get i).lift) hX directory certified).1
  have hWitness : witnesses.steps ≤ 96 * mass + 24 * n + 8 := prepareDirectoryWitnesses_steps directory
  have hRows := prepareDirectoryRows_rate writes directory witnesses.out hUnique
  change (prepareDirectoryRows writes directory witnesses.out).steps ≤
    (208 * ((2 * mass + 2).log2 + 2) + 80) * (mass + n) + 4 * n + 4 at hRows
  change witnesses.steps + ((prepareDirectoryRows writes directory witnesses.out).steps + 4) + 8 ≤
    (208 * ((2 * mass + 2).log2 + 2) + 80) * (mass + n) + 96 * mass + 28 * n + 24
  omega

end
end ConvexLean.AreaBuckets
