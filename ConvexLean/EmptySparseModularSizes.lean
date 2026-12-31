import ConvexLean.EmptySparseModular
import ConvexLean.DagLengthsModular

/-! Sum the sparse size histograms directly in a residue ring. -/
namespace ConvexLean.EmptySparseMeasured

open Cost (Counted)
open Projection (GeneralPosition)
open EmptyDagSolve (AnchorDAG actualPolygons countSizesFrom sizeCountsAt)
open DagDP.Indexed (residueLength getLength)

noncomputable section

variable {n : ℕ}

private def sizeResiduesAt {P : Input n} {p : Fin n} (A : AnchorDAG P p) (m cap : ℕ) :
    Counted (Vector (ZMod m) (cap + 1)) :=
  let r := A.dag.runLengthsMod m (fun v => (A.emit v).isSome) A.target cap
  ⟨Vector.ofFn fun k => residueLength m r.out A.source k, r.steps + 5 * (cap + 1) + 3⟩

private theorem sizeResiduesAt_spec {P : Input n} {p : Fin n} (A : AnchorDAG P p) (m cap : ℕ) :
    (∀ k : Fin (cap + 1), (sizeResiduesAt A m cap).out.get k = ((sizeCountsAt A cap).out.get k : ZMod m)) ∧
    (sizeResiduesAt A m cap).steps = (cap + 1) * (16 * A.size + 12 * A.dag.arcCount + 5) + 3 := by
  have h := A.dag.runLengthsMod_verified m (fun v => (A.emit v).isSome) A.target cap
  constructor
  · intro k
    let label := fun v => (A.emit v).isSome
    change (Vector.ofFn fun i => residueLength m (A.dag.runLengthsMod m label A.target cap).out A.source i)[k.val]'k.isLt =
      ((Vector.ofFn fun i => getLength (A.dag.runLengthsCounted label A.target cap).out A.source i)[k.val]'k.isLt : ZMod m)
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, h.1]
    rw [DagDP.Indexed.runLengthsCounted, DagDP.Indexed.foldLengthsCounted_out]
    rfl
  · change (A.dag.runLengthsMod m (fun v => (A.emit v).isSome) A.target cap).steps + 5 * (cap + 1) + 3 = _
    rw [h.2]
    unfold DagDP.Indexed.arcCount
    ring

private def sizeResiduesFrom (m cap : ℕ) {P : Input n} (make : (p : Fin n) → Counted (AnchorDAG P p)) :
    List (Fin n) → Counted (Vector (ZMod m) (cap + 1))
  | [] => ⟨Vector.replicate (cap + 1) 0, 2 * (cap + 1) + 2⟩
  | p :: ps =>
    let here := make p
    let row := sizeResiduesAt here.out m cap
    let rest := sizeResiduesFrom m cap make ps
    ⟨Vector.ofFn fun k => row.out.get k + rest.out.get k,
      here.steps + row.steps + rest.steps + 8 * (cap + 1) + 3⟩

private theorem sizeResiduesFrom_spec (m cap : ℕ) {P : Input n}
    (make : (p : Fin n) → Counted (AnchorDAG P p)) (xs : List (Fin n)) (k : Fin (cap + 1)) :
    (sizeResiduesFrom m cap make xs).out.get k = ((countSizesFrom make cap xs).out.get k : ZMod m) := by
  induction xs with
  | nil => simp [sizeResiduesFrom, countSizesFrom, Vector.get]
  | cons p ps ih =>
    have hRow := (sizeResiduesAt_spec (make p).out m cap).1 k
    change (Vector.ofFn fun i => (sizeResiduesAt (make p).out m cap).out.get i + (sizeResiduesFrom m cap make ps).out.get i)[k.val]'k.isLt =
      ((Vector.ofFn fun i => (sizeCountsAt (make p).out cap).out.get i + (countSizesFrom make cap ps).out.get i)[k.val]'k.isLt : ZMod m)
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, Nat.cast_add]
    exact congrArg₂ (· + ·) hRow ih

def histogramMod (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] (cap : ℕ) :
    Counted (Vector ℕ (cap + 1)) :=
  let prep := EmptyDenseSolve.memoSheared P
  let rows := sizeResiduesFrom m cap (forOriginal P hGP prep.out) (List.finRange n)
  ⟨rows.out.map ZMod.val, prep.steps + rows.steps + 4 * (cap + 1) + 6⟩

theorem histogramMod_correct (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] (cap : ℕ)
    (k : Fin (cap + 1)) : (histogramMod P hGP m cap).out.get k =
      ((actualPolygons P).filter fun s => s.card = k.val + 1).card % m := by
  let prep := forOriginal P hGP (EmptyDenseSolve.memoSheared P).out
  have h := EmptyDagSolve.countPolygonSizes_correct P hGP prep (forOriginal_unambiguous P hGP _) cap k
  change (countSizesFrom prep cap (List.finRange n)).out.get k = _ at h
  change ((sizeResiduesFrom m cap prep (List.finRange n)).out.map ZMod.val)[k.val]'k.isLt = _
  rw [Vector.getElem_map]
  change ((sizeResiduesFrom m cap prep (List.finRange n)).out.get k).val = _
  rw [sizeResiduesFrom_spec, h, ZMod.val_natCast]

private theorem sizeResiduesFrom_steps (P : Input n) (hGP : GeneralPosition P) (m cap : ℕ)
    (memo : {Q : Input n // Q = sheared P}) (xs : List (Fin n)) :
    (sizeResiduesFrom m cap (forOriginal P hGP memo) xs).steps ≤
      xs.length * ((cap + 1) * (16100000000 * EmptySparseApplicationsCore.budget n)) + 2 * (cap + 1) + 2 := by
  let K := EmptySparseApplicationsCore.budget n
  have hK : 1 ≤ K := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (n.log2 + 1))
  induction xs with
  | nil => simp [sizeResiduesFrom]
  | cons p ps ih =>
    let A := forOriginal P hGP memo p
    obtain ⟨hP, hN, hA⟩ := forOriginal_bounds P hGP memo p
    change A.steps ≤ 14000000210 * K at hP
    change A.out.size ≤ 1122010 * K at hN
    change A.out.dag.arcCount ≤ 150000000 * K at hA
    have hEach : 16 * A.out.size + 12 * A.out.dag.arcCount + 13 ≤ 1900000000 * K := by omega
    have hRead : A.steps + 6 ≤ 14200000000 * K := by omega
    have hCharge := Nat.mul_le_mul_left (cap + 1) hEach
    have hRead' : A.steps + 6 ≤ (cap + 1) * (14200000000 * K) :=
      hRead.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos cap))
    have hTogether := Nat.add_le_add hCharge hRead'
    rw [← Nat.mul_add, ← Nat.add_mul, show 1900000000 + 14200000000 = 16100000000 by decide] at hTogether
    change (sizeResiduesFrom m cap (forOriginal P hGP memo) ps).steps ≤
      ps.length * ((cap + 1) * (16100000000 * K)) + 2 * (cap + 1) + 2 at ih
    change A.steps + (sizeResiduesAt A.out m cap).steps + (sizeResiduesFrom m cap (forOriginal P hGP memo) ps).steps +
      8 * (cap + 1) + 3 ≤ (ps.length + 1) * ((cap + 1) * (16100000000 * K)) + 2 * (cap + 1) + 2
    rw [(sizeResiduesAt_spec A.out m cap).2, Nat.add_mul ps.length 1, Nat.one_mul]
    rw [show 16 * A.out.size + 12 * A.out.dag.arcCount + 13 = 16 * A.out.size + 12 * A.out.dag.arcCount + 5 + 8 by omega,
      Nat.mul_add (cap + 1) _ 8] at hTogether
    omega

theorem histogramMod_steps (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] (cap : ℕ) :
    (histogramMod P hGP m cap).steps ≤ 64 * n * n + 16 * n + 40 + 6 * (cap + 1) +
      n * ((cap + 1) * (16100000000 * EmptySparseApplicationsCore.budget n)) := by
  have h := sizeResiduesFrom_steps P hGP m cap (EmptyDenseSolve.memoSheared P).out (List.finRange n)
  rw [List.length_finRange] at h
  change 64 * n * n + 16 * n + 32 + _ + 4 * (cap + 1) + 6 ≤ _
  omega

end
end ConvexLean.EmptySparseMeasured
