import ConvexLean.EmptySparseModular
import ConvexLean.DagIncidenceModular

/-! End-to-end sparse vertex incidences with all counters reduced modulo a word. -/
namespace ConvexLean.EmptySparseMeasured

open Cost (Counted)
open Projection (GeneralPosition)
open EmptyDagSolve (AnchorDAG actualPolygons incidenceAt incidenceAnchors)
open DagDP.Indexed (runIncidences runIncidencesMod runIncidencesMod_correct runIncidencesMod_steps)

noncomputable section

variable {n : ℕ}

private def incidenceResiduesAt {P : Input n} {p : Fin n} (A : AnchorDAG P p) (m : ℕ) : Counted (Vector (ZMod m) n) :=
  let r := A.dag.runIncidencesMod m A.originalLabel A.source A.target
  ⟨r.out.1.set p.val r.out.2 p.isLt, r.steps + 8⟩

private theorem incidenceResiduesAt_correct {P : Input n} {p : Fin n} (A : AnchorDAG P p) (m : ℕ) (a : Fin n) :
    (incidenceResiduesAt A m).out.get a = ((incidenceAt A).out.get a : ZMod m) := by
  let r := A.dag.runIncidencesMod m A.originalLabel A.source A.target
  let exactRun := A.dag.runIncidences A.originalLabel A.source A.target
  have ⟨hRow, hSum⟩ := A.dag.runIncidencesMod_correct m A.originalLabel A.source A.target
  change (r.out.1.set p.val r.out.2 p.isLt)[a.val]'a.isLt =
    ((exactRun.out.1.set p.val exactRun.out.2 p.isLt)[a.val]'a.isLt : ZMod m)
  by_cases he : p = a
  · subst a
    rw [Vector.getElem_set_self, Vector.getElem_set_self]
    exact hSum
  · rw [Vector.getElem_set_ne p.isLt a.isLt (fun h => he (Fin.ext h)),
      Vector.getElem_set_ne p.isLt a.isLt (fun h => he (Fin.ext h))]
    exact hRow a

private def incidenceResiduesFrom (m : ℕ) {P : Input n} (make : (p : Fin n) → Counted (AnchorDAG P p)) :
    List (Fin n) → Counted (Vector (ZMod m) n)
  | [] => ⟨Vector.replicate n 0, 4 * n + 4⟩
  | p :: ps =>
    let built := make p
    let here := incidenceResiduesAt built.out m
    let next := incidenceResiduesFrom m make ps
    ⟨Vector.ofFn (fun a => here.out.get a + next.out.get a), built.steps + here.steps + next.steps + 12 * n + 8⟩

private theorem incidenceResiduesFrom_correct (m : ℕ) {P : Input n} (make : (p : Fin n) → Counted (AnchorDAG P p))
    (xs : List (Fin n)) (a : Fin n) :
    (incidenceResiduesFrom m make xs).out.get a = ((incidenceAnchors make xs).out.get a : ZMod m) := by
  induction xs with
  | nil =>
    change (Vector.replicate n (0 : ZMod m))[a.val]'a.isLt = ((Vector.replicate n (0 : Nat))[a.val]'a.isLt : ZMod m)
    simp only [Vector.getElem_replicate, Nat.cast_zero]
  | cons p ps ih =>
    change (Vector.ofFn fun i => (incidenceResiduesAt (make p).out m).out.get i + (incidenceResiduesFrom m make ps).out.get i)[a.val]'a.isLt =
      ((Vector.ofFn fun i => (incidenceAt (make p).out).out.get i + (incidenceAnchors make ps).out.get i)[a.val]'a.isLt : ZMod m)
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, Nat.cast_add, incidenceResiduesAt_correct, ih]

def incidencesMod (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] : Counted (Vector ℕ n) :=
  let memo := EmptyDenseSolve.memoSheared P
  let r := incidenceResiduesFrom m (forOriginal P hGP memo.out) (List.finRange n)
  ⟨r.out.map ZMod.val, memo.steps + r.steps + 4 * n + 6⟩

theorem incidencesMod_correct (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] (q : Fin n) :
    (incidencesMod P hGP m).out.get q = ((actualPolygons P).filter fun s => q ∈ s).card % m := by
  let make := forOriginal P hGP (EmptyDenseSolve.memoSheared P).out
  have h := EmptyDagSolve.incidencePolygons_correct P hGP make (forOriginal_unambiguous P hGP _) q
  change (incidenceAnchors make (List.finRange n)).out.get q = _ at h
  change ((incidenceResiduesFrom m make (List.finRange n)).out.map ZMod.val)[q.val]'q.isLt = _
  rw [Vector.getElem_map]
  change ((incidenceResiduesFrom m make (List.finRange n)).out.get q).val = _
  rw [incidenceResiduesFrom_correct, h, ZMod.val_natCast]

private theorem incidenceResiduesFrom_steps (P : Input n) (hGP : GeneralPosition P) (m : ℕ)
    (memo : {Q : Input n // Q = sheared P}) (xs : List (Fin n)) :
    (incidenceResiduesFrom m (forOriginal P hGP memo) xs).steps ≤
      xs.length * (20200000000 * EmptySparseApplicationsCore.budget n) + 4 * n + 4 := by
  let K := EmptySparseApplicationsCore.budget n
  have hK : n + 1 ≤ K := Nat.le_mul_of_pos_right _ (Nat.succ_pos (n.log2 + 1))
  induction xs with
  | nil => simp [incidenceResiduesFrom]
  | cons p ps ih =>
    let A := forOriginal P hGP memo p
    obtain ⟨hPrep, hNodes, hArcs⟩ := forOriginal_bounds P hGP memo p
    change A.steps ≤ 14000000210 * K at hPrep
    change A.out.size ≤ 1122010 * K at hNodes
    change A.out.dag.arcCount ≤ 150000000 * K at hArcs
    have hVisit := A.out.dag.runIncidencesMod_steps m A.out.originalLabel A.out.source A.out.target
    change (incidenceResiduesFrom m (forOriginal P hGP memo) ps).steps ≤ ps.length * (20200000000 * K) + 4 * n + 4 at ih
    change A.steps + ((A.out.dag.runIncidencesMod m A.out.originalLabel A.out.source A.out.target).steps + 8) +
      (incidenceResiduesFrom m (forOriginal P hGP memo) ps).steps + 12 * n + 8 ≤ (ps.length + 1) * (20200000000 * K) + 4 * n + 4
    rw [Nat.add_mul ps.length 1, Nat.one_mul]
    omega

theorem incidencesMod_steps (P : Input n) (hGP : GeneralPosition P) (m : ℕ) [NeZero m] :
    (incidencesMod P hGP m).steps ≤ 64 * n * n + 24 * n + 42 +
      n * (20200000000 * EmptySparseApplicationsCore.budget n) := by
  have h := incidenceResiduesFrom_steps P hGP m (EmptyDenseSolve.memoSheared P).out (List.finRange n)
  rw [List.length_finRange] at h
  change 64 * n * n + 16 * n + 32 + _ + 4 * n + 6 ≤ _
  omega

end
end ConvexLean.EmptySparseMeasured
