import ConvexLean.AreaOrderedMergeFold
import ConvexLean.AreaCertifiedDirectoryHull
import ConvexLean.AreaUpperOrderedBuilder
import ConvexLean.AreaUpperOutputCull

/-! Connect a linear ordered merge with the measured export of its final closed directory. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

def indexedWrites (ws : List Write) : Vector Write ws.length := ⟨ws.toArray, by simp⟩

@[simp] private theorem indexedWrites_toList (ws : List Write) : (indexedWrites ws).toList = ws := by
  simp [indexedWrites]

theorem indexedWrites_get (ws : List Write) (i : Fin ws.length) :
    (indexedWrites ws).get i = ws[i.val] := by
  simp [indexedWrites, Vector.get]

structure CertifiedOrderedDirectory (pieceFactor : ℕ) (ws : List Write) where
  retained : List Write
  retained_sublist : retained.Sublist ws
  envelope : ws ≠ [] → UpperEnvelopeCovered (liftedSites ws) (liftedSites retained)
  rows : Array (BoundaryCursorData (Fin retained.length))
  size : rows.size = retained.length
  closed : ClosedUpperBoundaryDirectory (fun i => ((indexedWrites retained).get i).lift) Finset.univ rows
  mass : indexedBoundaryWork retained.length rows ≤ pieceFactor * retained.length

structure OrderedDirectoryState (pieceFactor : ℕ)
    (Extra : ∀ ws, CertifiedOrderedDirectory pieceFactor ws → Type) (ws : List Write) where
  directory : CertifiedOrderedDirectory pieceFactor ws
  extra : Extra ws directory

private theorem orderedLift_strict {ws : List Write} (good : OrderedSiteList ws) :
    StrictMono fun i : Fin ws.length => ((indexedWrites ws).get i).lift.1.1 := by
  intro i j hij
  change ((indexedWrites ws).get i).lift.1.1 < ((indexedWrites ws).get j).lift.1.1
  rw [indexedWrites_get, indexedWrites_get]
  exact List.pairwise_iff_getElem.mp good.sorted i.val j.val i.isLt j.isLt hij

theorem orderedLift_turn {ws : List Write} (good : OrderedSiteList ws) :
    ∀ a b c : Fin ws.length, a ≠ b → a ≠ c → b ≠ c →
      orient ((indexedWrites ws).get a).lift.1 ((indexedWrites ws).get b).lift.1 ((indexedWrites ws).get c).lift.1 ≠ 0 := by
  let lift := fun i : Fin ws.length => ((indexedWrites ws).get i).lift
  have hMem (i : Fin ws.length) : lift i ∈ liftedSites ws := by
    refine ⟨(indexedWrites ws).get i, ?_, rfl⟩
    rw [indexedWrites_get]
    exact List.getElem_mem i.isLt
  have hInject : Function.Injective lift := fun _ _ he => (orderedLift_strict good).injective (congrArg (fun z : Lift => z.1.1) he)
  intro a b c hab hac hbc
  exact good.geometry.noncollinear (lift a) (hMem a) (lift b) (hMem b) (lift c) (hMem c)
    (fun he => hab (hInject he.symm)) (fun he => hac (hInject he.symm)) (fun he => hbc (hInject he))

def buildRecursiveUpperHull {pieceFactor : ℕ} {Extra : ∀ ws, CertifiedOrderedDirectory pieceFactor ws → Type}
    (merge : OrderedSiteMerge (OrderedDirectoryState pieceFactor Extra))
    (ws : List Write) (good : OrderedSiteList ws) (hNonempty : ws ≠ []) : Counted (UpperHullOutput ws) :=
  let tree := buildOrderedSiteTree merge ws good
  let directory := tree.out.directory
  let retainedGood := good.sublist directory.retained_sublist
  let hull := certifiedDirectoryHull (indexedWrites directory.retained) directory.rows
    (orderedLift_strict retainedGood) (orderedLift_turn retainedGood) directory.closed
  let retainedHull : UpperHullOutput directory.retained := indexedWrites_toList directory.retained ▸ hull.out
  ⟨retainedHull.extendEnvelope (fun _ hw => directory.retained_sublist.subset hw) good.geometry
      (directory.envelope hNonempty), tree.steps + hull.steps + 8 * ws.length + 8⟩

private def directoryExportFactor (pieceFactor : ℕ) : ℕ :=
  (208 * ((2 * pieceFactor + 2).log2 + 2) + 80) * (pieceFactor + 1) + 96 * pieceFactor + 60

theorem buildRecursiveUpperHull_steps {pieceFactor : ℕ} {Extra : ∀ ws, CertifiedOrderedDirectory pieceFactor ws → Type}
    (merge : OrderedSiteMerge (OrderedDirectoryState pieceFactor Extra))
    (ws : List Write) (good : OrderedSiteList ws) (hNonempty : ws ≠ []) :
    (buildRecursiveUpperHull merge ws good hNonempty).steps ≤
      (merge.factor + 42 + directoryExportFactor pieceFactor) * (ws.length * (ws.length.log2 + 2)) := by
  let n := ws.length
  let L := n.log2 + 2
  let tree := buildOrderedSiteTree merge ws good
  let directory := tree.out.directory
  let d := directory.retained.length
  let retainedGood := good.sublist directory.retained_sublist
  let hull := certifiedDirectoryHull (indexedWrites directory.retained) directory.rows
    (orderedLift_strict retainedGood) (orderedLift_turn retainedGood) directory.closed
  let mass := indexedBoundaryWork d directory.rows
  let k := pieceFactor
  let c := (2 * k + 2).log2 + 1
  let A := 208 * (c + 1) + 80
  have hn : 0 < n := List.length_pos_iff.mpr hNonempty
  have hd : d ≤ n := directory.retained_sublist.length_le
  have hMass : mass ≤ k * n := directory.mass.trans (Nat.mul_le_mul_left _ hd)
  have hTree : tree.steps ≤ (merge.factor + 42) * (n * L) := by
    have h := buildOrderedSiteTree_steps merge ws good
    rw [max_eq_right hn] at h
    simpa only [n, L, Nat.mul_assoc, Nat.mul_comm L n] using h
  have hScale : 2 * mass + 2 ≤ (2 * k + 2) * n := calc
    _ ≤ 2 * (k * n) + 2 * n := by omega
    _ = _ := by ring
  have hLogStrict : 2 * mass + 2 < 2 ^ (n.log2 + c + 1) := calc
    _ ≤ (2 * k + 2) * n := hScale
    _ ≤ 2 ^ c * n := Nat.mul_le_mul_right _ Nat.lt_log2_self.le
    _ < 2 ^ c * 2 ^ (n.log2 + 1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.two_pow_pos _)
    _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  have hLog := (Nat.log2_lt (by omega : 2 * mass + 2 ≠ 0)).mpr hLogStrict
  have hLog' : (2 * mass + 2).log2 + 2 ≤ (c + 1) * L := by
    have hc : c ≤ c * L := Nat.le_mul_of_pos_right _ (by unfold L; omega)
    rw [Nat.add_mul, Nat.one_mul]
    change _ < n.log2 + c + 1 at hLog
    unfold L at *
    omega
  have hLinear (b : ℕ) : b ≤ b * L := Nat.le_mul_of_pos_right _ (by unfold L; omega)
  have hRate : 208 * ((2 * mass + 2).log2 + 2) + 80 ≤ A * L := calc
    _ ≤ 208 * ((c + 1) * L) + 80 * L := Nat.add_le_add (Nat.mul_le_mul_left _ hLog') (hLinear 80)
    _ = _ := by unfold A; ring
  have hSum : mass + n ≤ (k + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hOut : (208 * ((2 * mass + 2).log2 + 2) + 80) * (mass + n) ≤ (A * (k + 1)) * (n * L) := calc
    _ ≤ (A * L) * ((k + 1) * n) := Nat.mul_le_mul hRate hSum
    _ = _ := by ring
  have hHull := certifiedDirectoryHull_steps (indexedWrites directory.retained) directory.rows
    (orderedLift_strict retainedGood) (orderedLift_turn retainedGood) directory.closed
  change hull.steps ≤ (208 * ((2 * mass + 2).log2 + 2) + 80) * (mass + d) + 96 * mass + 28 * d + 24 at hHull
  have hOut' : (208 * ((2 * mass + 2).log2 + 2) + 80) * (mass + d) ≤ (A * (k + 1)) * (n * L) :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hd mass)).trans hOut
  have hSize : n ≤ n * L := hLinear n
  have hFixed : 2 ≤ n * L := (show 2 ≤ L by unfold L; omega).trans (Nat.le_mul_of_pos_left _ hn)
  have hTerms : 96 * mass ≤ (96 * k) * (n * L) := calc
    _ ≤ 96 * (k * n) := Nat.mul_le_mul_left _ hMass
    _ = (96 * k) * n := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hSize
  change tree.steps + hull.steps + 8 * n + 8 ≤
    (merge.factor + 42 + directoryExportFactor pieceFactor) * (n * L)
  have hFactor : directoryExportFactor pieceFactor = A * (k + 1) + 96 * k + 60 := rfl
  calc
    _ ≤ (merge.factor + 42) * (n * L) + (A * (k + 1)) * (n * L) + (96 * k) * (n * L) + 60 * (n * L) := by omega
    _ = _ := by rw [hFactor]; ring

def OrderedSiteMerge.toOrderedUpperHullBuilder {pieceFactor : ℕ}
    {Extra : ∀ ws, CertifiedOrderedDirectory pieceFactor ws → Type}
    (merge : OrderedSiteMerge (OrderedDirectoryState pieceFactor Extra)) : OrderedUpperHullBuilder where
  build ws hNonempty geometry sorted := buildRecursiveUpperHull merge ws ⟨geometry, sorted⟩ hNonempty
  factor := merge.factor + 42 + directoryExportFactor pieceFactor
  steps ws hNonempty geometry sorted := buildRecursiveUpperHull_steps merge ws ⟨geometry, sorted⟩ hNonempty

end
end ConvexLean.AreaBuckets
