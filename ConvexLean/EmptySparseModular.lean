import ConvexLean.EmptySparseApplications
import Mathlib.Data.ZMod.Basic

/-! Evaluate the sparse empty-polygon graph with a residue in each table cell. -/
namespace ConvexLean.EmptySparseMeasured

open Cost (Counted)
open Projection (GeneralPosition)
open EmptyDagSolve (AnchorDAG actualPolygons countAnchors countAnchors_spec)

noncomputable section

variable {n : ℕ}

private theorem residuePathCount (D : DagDP.Indexed n) (m : ℕ) (s t : Fin n) :
    (D.run (fun _ => (1 : ZMod m)) t).get s = ((D.paths t s).length : ZMod m) := by
  change (D.run (fun _ => (1 : ZMod m)) t)[s.val]'s.isLt = _
  rw [D.run_spec, D.value_eq_path_sum]
  simp [List.sum_replicate]

private def countAnchorMod (m : ℕ) {P : Input n} {p : Fin n} (A : AnchorDAG P p) : Counted (ZMod m) :=
  let table := A.dag.run (fun _ => (1 : ZMod m)) A.target
  ⟨table.get A.source, 16 * A.size + 12 * A.dag.arcCount + 4⟩

private theorem countAnchorMod_spec (m : ℕ) {P : Input n} {p : Fin n} (A : AnchorDAG P p) :
    (countAnchorMod m A).out = (A.words.length : ZMod m) := by
  change (A.dag.run (fun _ => (1 : ZMod m)) A.target).get A.source = _
  rw [residuePathCount]
  simp [AnchorDAG.words]

private def countAnchorsMod (m : ℕ) {P : Input n}
    (make : (p : Fin n) → Counted (AnchorDAG P p)) : List (Fin n) → Counted (ZMod m)
  | [] => ⟨0, 2⟩
  | p :: rest =>
    let built := make p
    let first := countAnchorMod m built.out
    let next := countAnchorsMod m make rest
    ⟨first.out + next.out, built.steps + first.steps + next.steps + 4⟩

private theorem countAnchorsMod_spec (m : ℕ) {P : Input n}
    (make : (p : Fin n) → Counted (AnchorDAG P p)) (vertices : List (Fin n)) :
    (countAnchorsMod m make vertices).out = ((((vertices.map fun p => (make p).out.words.length).sum) : ℕ) : ZMod m) := by
  induction vertices with
  | nil => simp [countAnchorsMod]
  | cons a as ih => simp [countAnchorsMod, countAnchorMod_spec, ih, Nat.cast_add]

def countMod (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] : Counted ℕ :=
  let memo := EmptyDenseSolve.memoSheared P
  let r := countAnchorsMod m (forOriginal P hGP memo.out) (List.finRange n)
  ⟨r.out.val, memo.steps + r.steps + 6⟩

theorem countMod_correct (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] :
    (countMod P hGP m).out = (actualPolygons P).card % m := by
  let make := forOriginal P hGP (EmptyDenseSolve.memoSheared P).out
  have hExact := EmptyDagSolve.countPolygons_correct P hGP make
    (forOriginal_unambiguous P hGP _)
  change (countAnchors make (List.finRange n)).out = _ at hExact
  have h := ((countAnchors_spec make (List.finRange n)).1).symm.trans hExact
  change (countAnchorsMod m make (List.finRange n)).out.val = _
  rw [countAnchorsMod_spec, h, ZMod.val_natCast]

private theorem countAnchorsMod_steps (P : Input n) (hGP : GeneralPosition P) (m : ℕ)
    (memo : {Q : Input n // Q = sheared P}) (xs : List (Fin n)) :
    (countAnchorsMod m (forOriginal P hGP memo) xs).steps ≤
      xs.length * (16000000000 * EmptySparseApplicationsCore.budget n) + 2 := by
  let K := EmptySparseApplicationsCore.budget n
  have hK : 1 ≤ K := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (n.log2 + 1))
  induction xs with
  | nil => simp [countAnchorsMod]
  | cons p ps ih =>
    let A := forOriginal P hGP memo p
    obtain ⟨hP, hN, hA⟩ := forOriginal_bounds P hGP memo p
    change A.steps ≤ 14000000210 * K at hP
    change A.out.size ≤ 1122010 * K at hN
    change A.out.dag.arcCount ≤ 150000000 * K at hA
    change A.steps + (16 * A.out.size + 12 * A.out.dag.arcCount + 4) +
      (countAnchorsMod m (forOriginal P hGP memo) ps).steps + 4 ≤ (ps.length + 1) * (16000000000 * K) + 2
    change (countAnchorsMod m (forOriginal P hGP memo) ps).steps ≤ ps.length * (16000000000 * K) + 2 at ih
    rw [Nat.add_mul ps.length 1, Nat.one_mul]
    omega

theorem countMod_steps (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] :
    (countMod P hGP m).steps ≤ 64 * n * n + 16 * n + 40 +
      n * (16000000000 * EmptySparseApplicationsCore.budget n) := by
  have h := countAnchorsMod_steps P hGP m (EmptyDenseSolve.memoSheared P).out (List.finRange n)
  rw [List.length_finRange] at h
  change 64 * n * n + 16 * n + 32 + _ + 6 ≤ _
  omega

theorem residue_registers {m : ℕ} (hm : 0 < m) {a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m < m ∧ a + b < 2 * m ∧ a * b < m ^ 2 := by
  exact ⟨Nat.mod_lt _ hm, by omega, by
    rw [pow_two]
    exact (Nat.mul_le_mul_right b ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left hb hm)⟩

end
end ConvexLean.EmptySparseMeasured
