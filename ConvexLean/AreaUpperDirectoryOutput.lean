import ConvexLean.AreaBoundaryNeighborRows
import ConvexLean.AreaMergedWitnesses
import ConvexLean.AreaUpperHullOutput

/-! Export directory labels and strict optimizer witnesses as physical upper hull rows. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)
open scoped Classical BigOperators

private def directoryWriteRow {n : ℕ} (writes : Vector Write n) (directory : Array (BoundaryCursorData (Fin n)))
    (witness : UpperHullWitness n) : Counted UpperWriteRow :=
  let site := witness.site
  let adjacent := prepareBoundaryNeighbors (directory.getD site.val (emptyBoundaryCursor _)) site
  let neighborLifts := adjacent.out.map (fun j => (writes.get j).lift)
  ⟨⟨writes.get site, witness.query, neighborLifts⟩, adjacent.steps + 8 * neighborLifts.length + 12⟩

def prepareDirectoryRows {n : ℕ} (writes : Vector Write n) (directory : Array (BoundaryCursorData (Fin n))) :
    List (UpperHullWitness n) → Counted (List UpperWriteRow)
  | [] => ⟨[], 4⟩
  | witness :: tail =>
    let here := directoryWriteRow writes directory witness
    let rest := prepareDirectoryRows writes directory tail
    ⟨here.out :: rest.out, here.steps + rest.steps + 8⟩

private theorem prepareDirectoryRows_out {n : ℕ} (writes : Vector Write n)
    (directory : Array (BoundaryCursorData (Fin n))) (witnesses : List (UpperHullWitness n)) :
    (prepareDirectoryRows writes directory witnesses).out = witnesses.map fun w => (directoryWriteRow writes directory w).out := by
  induction witnesses with
  | nil => rfl
  | cons w rest ih => simp only [prepareDirectoryRows, List.map_cons, ih]

private def witnessBoundarySize {n : ℕ} (directory : Array (BoundaryCursorData (Fin n))) (w : UpperHullWitness n) : ℕ :=
  (directory.getD w.site.val (emptyBoundaryCursor _)).remaining.length

private theorem prepareDirectoryRows_steps {n : ℕ} (writes : Vector Write n)
    (directory : Array (BoundaryCursorData (Fin n))) (witnesses : List (UpperHullWitness n)) (cap : ℕ)
    (hCap : ∀ w ∈ witnesses, witnessBoundarySize directory w ≤ cap) :
    let L := (2 * cap + 2).log2 + 2
    let mass := (witnesses.map (witnessBoundarySize directory)).sum
    (prepareDirectoryRows writes directory witnesses).steps ≤
      (208 * L + 80) * (mass + witnesses.length) + 4 * witnesses.length + 4 := by
  let L := (2 * cap + 2).log2 + 2
  induction witnesses with
  | nil => simp [prepareDirectoryRows]
  | cons head tail ih =>
    let k := witnessBoundarySize directory head
    let mass := (tail.map (witnessBoundarySize directory)).sum
    let row := directory.getD head.site.val (emptyBoundaryCursor _)
    let here := prepareBoundaryNeighbors row head.site
    let rest := prepareDirectoryRows writes directory tail
    have hK : k ≤ cap := hCap head List.mem_cons_self
    have hLog : (2 * k + 2).log2 + 2 ≤ L := by
      have hLow : 2 * k + 2 ≤ 2 * cap + 2 := by omega
      have hArg := (Nat.log2_self_le (show 2 * k + 2 ≠ 0 by omega)).trans hLow
      exact Nat.add_le_add_right ((Nat.le_log2 (by omega : 2 * cap + 2 ≠ 0)).mpr hArg) 2
    obtain ⟨_, _, hLen, hSteps⟩ := prepareBoundaryNeighbors_verified row head.site
    change here.out.length ≤ 2 * k + 2 at hLen
    change here.steps ≤ 104 * ((2 * k + 2).log2 + 2) * (2 * k + 2) + 64 * k + 48 at hSteps
    have hSort : 104 * ((2 * k + 2).log2 + 2) * (2 * k + 2) ≤ 208 * L * (k + 1) := calc
      _ ≤ 104 * L * (2 * k + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLog)
      _ = _ := by ring
    have hTail := ih (fun w hw => hCap w (List.mem_cons_of_mem _ hw))
    change rest.steps ≤ (208 * L + 80) * (mass + tail.length) + 4 * tail.length + 4 at hTail
    change here.steps + 8 * (here.out.map _).length + 12 + rest.steps + 8 ≤
      (208 * L + 80) * (k + mass + (tail.length + 1)) + 4 * (tail.length + 1) + 4
    rw [List.length_map]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at hSteps hSort hTail ⊢
    omega

theorem prepareDirectoryRows_rate {n : ℕ} (writes : Vector Write n)
    (directory : Array (BoundaryCursorData (Fin n))) (witnesses : List (UpperHullWitness n))
    (hUnique : (witnesses.map UpperHullWitness.site).Nodup) :
    let mass := indexedBoundaryWork n directory
    (prepareDirectoryRows writes directory witnesses).steps ≤
      (208 * ((2 * mass + 2).log2 + 2) + 80) * (mass + n) + 4 * n + 4 := by
  classical
  let len (i : Fin n) := (directory.getD i.val (emptyBoundaryCursor _)).remaining.length
  let mass := indexedBoundaryWork n directory
  let L := (2 * mass + 2).log2 + 2
  let ids := witnesses.map UpperHullWitness.site
  have hLen : witnesses.length ≤ n := by
    have h := Finset.card_le_univ (s := ids.toFinset)
    rwa [List.toFinset_card_of_nodup hUnique, List.length_map, Fintype.card_fin] at h
  have hCap (w : UpperHullWitness n) (_ : w ∈ witnesses) : witnessBoundarySize directory w ≤ mass :=
    Finset.single_le_sum (f := len) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w.site)
  have hSum : (witnesses.map (witnessBoundarySize directory)).sum ≤ mass := calc
    _ = (ids.map len).sum := by rw [show ids = witnesses.map UpperHullWitness.site from rfl, List.map_map]; rfl
    _ = ∑ i ∈ ids.toFinset, len i := (List.sum_toFinset _ hUnique).symm
    _ ≤ mass := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hWork := prepareDirectoryRows_steps writes directory witnesses mass hCap
  exact hWork.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left (208 * L + 80) (Nat.add_le_add hSum hLen)) (Nat.mul_le_mul_left 4 hLen)) _)

def prepareDirectoryHull {n : ℕ} (writes : Vector Write n) (directory : Array (BoundaryCursorData (Fin n)))
    (witnesses : List (UpperHullWitness n)) {ws : List Write}
    (hFrom : ∀ i, writes.get i ∈ ws)
    (hRange : Set.range (fun i => (writes.get i).lift) = liftedSites ws)
    (hX : StrictMono fun i => (writes.get i).lift.1.1)
    (hTurn : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (writes.get a).lift.1 (writes.get b).lift.1 (writes.get c).lift.1 ≠ 0)
    (certified : UpperBoundaryDirectory (fun i => (writes.get i).lift) Finset.univ directory)
    (hUnique : (witnesses.map UpperHullWitness.site).Nodup)
    (hStrict : ∀ w ∈ witnesses, StrictSupport (liftedSites ws) (writes.get w.site).lift w.query)
    (hCover : ∀ i, (∃ q, StrictSupport (liftedSites ws) (writes.get i).lift q) → ∃ w ∈ witnesses, w.site = i) :
    Counted (UpperHullOutput ws) := by
  let rows := prepareDirectoryRows writes directory witnesses
  let lift := fun i : Fin n => (writes.get i).lift
  have hInj : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun z : Lift => z.1.1) he)
  have hRows := prepareDirectoryRows_out writes directory witnesses
  refine ⟨⟨rows.out, ?_, ?_, ?_, ?_, ?_, ?_⟩, rows.steps + 4⟩
  · intro row hr
    change row ∈ (prepareDirectoryRows writes directory witnesses).out at hr
    rw [hRows] at hr
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    exact hFrom w.site
  · intro row hr
    change row ∈ (prepareDirectoryRows writes directory witnesses).out at hr
    rw [hRows] at hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact hStrict w hw
  · intro z hz hWin
    rw [← hRange] at hz
    obtain ⟨i, rfl⟩ := hz
    obtain ⟨w, hw, he⟩ := hCover i hWin
    refine ⟨(directoryWriteRow writes directory w).out, ?_, congrArg lift he⟩
    change _ ∈ (prepareDirectoryRows writes directory witnesses).out
    rw [hRows]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  · change (prepareDirectoryRows writes directory witnesses).out.Pairwise _
    rw [hRows, List.pairwise_map]
    change List.Pairwise (· ≠ ·) (witnesses.map UpperHullWitness.site) at hUnique
    rw [List.pairwise_map] at hUnique
    exact hUnique.imp fun h he => h (hX.injective (congrArg Prod.fst he))
  · intro row hr
    change row ∈ (prepareDirectoryRows writes directory witnesses).out at hr
    rw [hRows] at hr
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    exact (prepareBoundaryNeighbors_verified _ w.site).2.1.map hInj
  · intro row hr z
    change row ∈ (prepareDirectoryRows writes directory witnesses).out at hr
    rw [hRows] at hr
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    let row := directory.getD w.site.val (emptyBoundaryCursor _)
    change z ∈ (prepareBoundaryNeighbors row w.site).out.map lift ↔
      z ∈ liftedSites ws ∧ z ≠ lift w.site ∧ UpperHullEdge (liftedSites ws) (lift w.site) z
    rw [← hRange]
    constructor
    · intro hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hne, hEdge⟩ := (prepareBoundaryNeighbors_exact lift hX directory certified hTurn w.site j).mp hj
      exact ⟨⟨j, rfl⟩, fun he => hne (hInj he), hEdge⟩
    · rintro ⟨⟨j, rfl⟩, hne, hEdge⟩
      exact List.mem_map.mpr ⟨j, (prepareBoundaryNeighbors_exact lift hX directory certified hTurn w.site j).mpr
        ⟨fun he => hne (congrArg lift he), hEdge⟩, rfl⟩

end ConvexLean.AreaBuckets
