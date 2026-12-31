import ConvexLean.DagLengths
import Mathlib.Data.ZMod.Basic

/-! The size-counting dynamic program over a word-size residue ring. -/
namespace ConvexLean.DagDP.Indexed

open Cost (Counted)

variable {n cap : ℕ} (D : Indexed n)

abbrev ResidueLengthTable (m n cap : ℕ) := Vector (Vector (ZMod m) (cap + 1)) n

def residueLength (m : ℕ) (t : ResidueLengthTable m n cap) (u : Fin n) (k : Fin (cap + 1)) : ZMod m :=
  (t.get u).get k

def castLengthTable (m : ℕ) (t : LengthTable n cap) : ResidueLengthTable m n cap :=
  t.map fun row => row.map fun (c : ℕ) => (c : ZMod m)

@[simp] theorem residueLength_cast (m : ℕ) (t : LengthTable n cap) (u : Fin n) (k : Fin (cap + 1)) :
    residueLength m (castLengthTable m t) u k = (getLength t u k : ZMod m) := by
  simp [residueLength, castLengthTable, getLength, Vector.get] <;> rfl

def lengthResidueRow (m : ℕ) (label : Fin n → Bool) (goal u : Fin n) (t : ResidueLengthTable m n cap) :
    Vector (ZMod m) (cap + 1) :=
  Vector.ofFn fun k =>
    if u = goal then if k.val = (if label u then 1 else 0) then 1 else 0
    else if k.val = 0 ∧ label u then 0
    else ((D.successors u).attach.map fun v => residueLength m t v.val (shifted label u k)).sum

def lengthResidueUpdate (m : ℕ) (label : Fin n → Bool) (goal u : Fin n) (t : ResidueLengthTable m n cap) :
    ResidueLengthTable m n cap :=
  t.set u.val (D.lengthResidueRow m label goal u t) u.isLt

private theorem cast_sum (m : ℕ) (xs : List ℕ) : ((xs.sum : ℕ) : ZMod m) = (xs.map fun (a : ℕ) => (a : ZMod m)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.cast_add]

private theorem lengthResidueRow_cast (m : ℕ) (label : Fin n → Bool) (goal u : Fin n) (t : LengthTable n cap) :
    D.lengthResidueRow m label goal u (castLengthTable m t) = (D.lengthRow label goal u t).map (fun (a : ℕ) => (a : ZMod m)) := by
  apply Vector.ext
  intro k hk
  simp only [lengthResidueRow, lengthRow, Vector.getElem_ofFn, Vector.getElem_map, residueLength_cast]
  by_cases he : u = goal
  · by_cases h : k = (if label u then 1 else 0) <;> simp [he, h]
  · by_cases h : k = 0 ∧ label u <;> simp [he, h, cast_sum, List.map_map, Function.comp_def]

private theorem lengthResidueUpdate_cast (m : ℕ) (label : Fin n → Bool) (goal u : Fin n) (t : LengthTable n cap) :
    D.lengthResidueUpdate m label goal u (castLengthTable m t) = castLengthTable m (D.lengthUpdate label goal u t) := by
  apply Vector.ext
  intro i hi
  by_cases h : i = u.val
  · subst i
    simp [lengthResidueUpdate, lengthUpdate, castLengthTable] at ⊢
    exact D.lengthResidueRow_cast m label goal u t
  · simp only [lengthResidueUpdate, lengthUpdate, castLengthTable, Vector.getElem_map,
      Vector.getElem_set_ne _ _ (Ne.symm h)]

def foldLengthsModCounted (m : ℕ) (label : Fin n → Bool) (goal : Fin n) (order : List (Fin n)) :
    Counted (ResidueLengthTable m n cap) :=
  order.foldr (fun u state =>
    ⟨D.lengthResidueUpdate m label goal u state.out, state.steps + (cap + 1) * (12 + 12 * (D.successors u).length)⟩)
    ⟨Vector.replicate n (Vector.replicate (cap + 1) 0), 4 * (cap + 1) * n⟩

theorem foldLengthsModCounted_spec (m : ℕ) (label : Fin n → Bool) (goal : Fin n) (order : List (Fin n)) :
    ((D.foldLengthsModCounted m label goal order : Counted (ResidueLengthTable m n cap))).out =
      castLengthTable m (D.lengthFold label goal order) ∧
    ((D.foldLengthsModCounted m label goal order : Counted (ResidueLengthTable m n cap))).steps =
      (cap + 1) * (4 * n + 12 * order.length + 12 * (order.map fun u => (D.successors u).length).sum) := by
  induction order with
  | nil => simp [foldLengthsModCounted, lengthFold, castLengthTable, Nat.mul_assoc, Nat.mul_left_comm]
  | cons u us ih =>
    obtain ⟨hOut, hSteps⟩ := ih
    constructor
    · change D.lengthResidueUpdate m label goal u (D.foldLengthsModCounted m label goal us).out =
        castLengthTable m (D.lengthUpdate label goal u (D.lengthFold label goal us))
      rw [hOut, D.lengthResidueUpdate_cast]
    · change (D.foldLengthsModCounted m label goal us : Counted (ResidueLengthTable m n cap)).steps + _ = _
      rw [hSteps, List.length_cons, List.map_cons, List.sum_cons, ← Nat.mul_add]
      congr 1
      omega

def runLengthsMod (m : ℕ) (label : Fin n → Bool) (goal : Fin n) (cap : ℕ) : Counted (ResidueLengthTable m n cap) :=
  D.foldLengthsModCounted m label goal (List.finRange n)

theorem runLengthsMod_verified (m : ℕ) (label : Fin n → Bool) (goal : Fin n) (cap : ℕ) :
    (∀ u k, residueLength m (D.runLengthsMod m label goal cap).out u k = (getLength (D.runLengths label goal cap) u k : ZMod m)) ∧
    (D.runLengthsMod m label goal cap).steps = (cap + 1) * (16 * n + 12 * ((List.finRange n).map fun u => (D.successors u).length).sum) := by
  have h := D.foldLengthsModCounted_spec (cap := cap) m label goal (List.finRange n)
  constructor
  · intro u k
    rw [runLengthsMod, h.1, residueLength_cast]
    rfl
  · rw [runLengthsMod, h.2, List.length_finRange]
    congr 1
    omega

end ConvexLean.DagDP.Indexed
