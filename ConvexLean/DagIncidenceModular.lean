import ConvexLean.DagIncidence
import ConvexLean.DagLengthsModular
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Incidence counts use two residue path tables and indexed accumulation. -/
namespace ConvexLean.DagDP.Indexed

open Cost (Counted)
open scoped BigOperators

variable {n m : ℕ}

private def accumulateResidues (modulus : ℕ) (label : Fin n → Option (Fin m)) (value : Fin n → ZMod modulus)
    (initial : Vector (ZMod modulus) m) : List (Fin n) → Counted (Vector (ZMod modulus) m)
  | [] => ⟨initial, 4⟩
  | u :: us =>
    let rest := accumulateResidues modulus label value initial us
    match label u with
    | none => ⟨rest.out, rest.steps + 8⟩
    | some a => ⟨rest.out.set a.val (rest.out.get a + value u) a.isLt, rest.steps + 24⟩

private theorem accumulateResidues_get (modulus : ℕ) (label : Fin n → Option (Fin m))
    (value : Fin n → ZMod modulus) (initial : Vector (ZMod modulus) m) (us : List (Fin n)) (a : Fin m) :
    (accumulateResidues modulus label value initial us).out.get a =
      initial.get a + (us.map fun u => if label u = some a then value u else 0).sum := by
  induction us with
  | nil => simp [accumulateResidues]
  | cons u us ih =>
    cases h : label u with
    | none => simp [accumulateResidues, h, ih]
    | some b =>
      let rest := (accumulateResidues modulus label value initial us).out
      simp only [accumulateResidues, h]
      by_cases he : b = a
      · subst b
        change (rest.set a.val (rest.get a + value u) a.isLt)[a.val]'a.isLt = _
        rw [Vector.getElem_set_self]
        change rest.get a + value u = _
        rw [show rest.get a = _ from ih]
        simp [h, add_left_comm, add_comm, add_assoc]
      · change (rest.set b.val (rest.get b + value u) b.isLt)[a.val]'a.isLt = _
        rw [Vector.getElem_set_ne b.isLt a.isLt (fun h => he (Fin.ext h))]
        change rest.get a = _
        simpa [h, he, rest] using ih

private theorem accumulateResidues_steps (modulus : ℕ) (label : Fin n → Option (Fin m))
    (value : Fin n → ZMod modulus) (initial : Vector (ZMod modulus) m) (us : List (Fin n)) :
    (accumulateResidues modulus label value initial us).steps ≤ 24 * us.length + 4 := by
  induction us with
  | nil => simp [accumulateResidues]
  | cons u us ih => cases h : label u <;> simp only [accumulateResidues, h, List.length_cons] <;> omega

private theorem residueZero (D : Indexed n) (modulus : ℕ) (s t : Fin n) :
    residueLength modulus (D.runLengthsMod modulus (fun _ => false) t 0).out s 0 = ((D.paths t s).length : ZMod modulus) := by
  rw [(D.runLengthsMod_verified modulus (fun _ => false) t 0).1, D.runLengths_spec]
  simp [labelCount]

def runIncidencesMod (D : Indexed n) (modulus : ℕ) (label : Fin n → Option (Fin m)) (s t : Fin n) :
    Counted (Vector (ZMod modulus) m × ZMod modulus) :=
  let reverse := D.transpose
  let prefixes := reverse.out.runLengthsMod modulus (fun _ => false) s.rev 0
  let suffixes := D.runLengthsMod modulus (fun _ => false) t 0
  let value := fun u => residueLength modulus prefixes.out u.rev 0 * residueLength modulus suffixes.out u 0
  let totals := accumulateResidues modulus label value (Vector.replicate m 0) (List.finRange n)
  ⟨(totals.out, residueLength modulus suffixes.out s 0),
    reverse.steps + prefixes.steps + suffixes.steps + totals.steps + 4 * m + 12⟩

theorem runIncidencesMod_correct (D : Indexed n) (modulus : ℕ) (label : Fin n → Option (Fin m)) (s t : Fin n) :
    (∀ a, (D.runIncidencesMod modulus label s t).out.1.get a = ((D.runIncidences label s t).out.1.get a : ZMod modulus)) ∧
    (D.runIncidencesMod modulus label s t).out.2 = ((D.runIncidences label s t).out.2 : ZMod modulus) := by
  classical
  constructor
  · intro a
    let value (u : Fin n) := residueLength modulus (D.transpose.out.runLengthsMod modulus (fun _ => false) s.rev 0).out u.rev 0 *
      residueLength modulus (D.runLengthsMod modulus (fun _ => false) t 0).out u 0
    have hValue (u : Fin n) : value u = ((D.throughPaths s t u).card : ZMod modulus) := by
      unfold value
      rw [residueZero, D.transpose_paths_length, residueZero, D.card_through, Nat.cast_mul]
    change (accumulateResidues modulus label value (Vector.replicate m 0) (List.finRange n)).out.get a = _
    rw [accumulateResidues_get, D.runIncidences_sum]
    have hz : (Vector.replicate m (0 : ZMod modulus)).get a = 0 := by
      change (Vector.replicate m (0 : ZMod modulus))[a.val]'a.isLt = 0
      rw [Vector.getElem_replicate]
    simp only [hValue, hz, zero_add]
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    have hAll : (List.finRange n).toFinset = Finset.univ := by ext u; simp
    rw [hAll, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ => by split <;> simp
  · rw [D.runIncidences_total]
    exact residueZero D modulus s t

theorem runIncidencesMod_steps (D : Indexed n) (modulus : ℕ) (label : Fin n → Option (Fin m)) (s t : Fin n) :
    (D.runIncidencesMod modulus label s t).steps ≤ 40 * D.arcCount + 76 * n + 4 * m + 28 := by
  let reverse := D.transpose
  let prefixes := reverse.out.runLengthsMod modulus (fun _ => false) s.rev 0
  let suffixes := D.runLengthsMod modulus (fun _ => false) t 0
  let value := fun u => residueLength modulus prefixes.out u.rev 0 * residueLength modulus suffixes.out u 0
  let totals := accumulateResidues modulus label value (Vector.replicate m 0) (List.finRange n)
  have hPrefix : prefixes.steps = 16 * n + 12 * reverse.out.arcCount := by
    simpa [prefixes, arcCount] using (reverse.out.runLengthsMod_verified modulus (fun _ => false) s.rev 0).2
  have hSuffix : suffixes.steps = 16 * n + 12 * D.arcCount := by
    simpa [suffixes, arcCount] using (D.runLengthsMod_verified modulus (fun _ => false) t 0).2
  have hTotal : totals.steps ≤ 24 * n + 4 := by
    simpa only [totals, List.length_finRange] using accumulateResidues_steps modulus label value
      (Vector.replicate m 0) (List.finRange n)
  change reverse.steps + prefixes.steps + suffixes.steps + totals.steps + 4 * m + 12 ≤ _
  rw [show reverse.steps = _ from D.transpose_steps, hPrefix, hSuffix,
    show reverse.out.arcCount = D.arcCount from D.transpose_arcCount]
  omega

end ConvexLean.DagDP.Indexed
