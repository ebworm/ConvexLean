import ConvexLean.DagLongest

/-! Integer registers for longest paths with nonnegative integral weights. -/

namespace ConvexLean.DagDP.Indexed

open Cost (Counted)

variable {n : ℕ} (D : Indexed n)

structure NatCell (n : ℕ) where
  value : ℕ
  next : Option (Fin n)

abbrev NatTable (n : ℕ) := Vector (Option (NatCell n)) n

def NatCell.toReal (c : NatCell n) : LongestCell n :=
  ⟨c.value, c.next⟩

def natCell (t : NatTable n) (u : Fin n) : Option (NatCell n) := t[u]

def natPrefer (a b : Option (NatCell n)) : Option (NatCell n) :=
  match a, b with
  | none, _ => b
  | _, none => a
  | some p, some q => if p.value ≤ q.value then b else a

def natChoice (weight : Fin n → ℕ) (t : NatTable n) (u v : Fin n) :
    Option (NatCell n) :=
  (natCell t v).map fun e => ⟨weight u + e.value, some v⟩

def natSuffix (weight : Fin n → ℕ) (goal : Fin n) (t : NatTable n) (u : Fin n) :
    Option (NatCell n) :=
  if u = goal then some ⟨weight u, none⟩
  else (D.successors u).foldr (fun v best => natPrefer (natChoice weight t u v) best) none

def natFold (weight : Fin n → ℕ) (goal : Fin n) (order : List (Fin n)) :
    Counted (NatTable n) :=
  order.foldr (fun u state =>
    ⟨state.out.set u.val (D.natSuffix weight goal state.out u) u.isLt,
      state.steps + 10 + 12 * (D.successors u).length⟩)
    ⟨Vector.replicate n none, 4 * n⟩

def natTrace (t : NatTable n) : ℕ → Fin n → Counted (List (Fin n))
  | 0, _ => ⟨[], 2⟩
  | fuel + 1, u =>
    match (natCell t u).bind NatCell.next with
    | none => ⟨[], 6⟩
    | some v =>
      let a := natTrace t fuel v
      ⟨v :: a.out, a.steps + 8⟩

def runNatLongest (weight : Fin n → ℕ) (goal u : Fin n) :
    Counted (Option (List (Fin n))) :=
  let t := D.natFold weight goal (List.finRange n)
  match natCell t.out u with
  | none => ⟨none, t.steps + 5⟩
  | some _ =>
    let a := natTrace t.out n u
    ⟨some a.out, t.steps + a.steps + 5⟩

private def castTable (t : NatTable n) : LongestTable n := t.map (Option.map NatCell.toReal)

@[simp] private theorem castTable_cell (t : NatTable n) (u : Fin n) :
    cell (castTable t) u = (natCell t u).map NatCell.toReal := by
  simp [cell, castTable, natCell]

private theorem cast_prefer (a b : Option (NatCell n)) :
    (natPrefer a b).map NatCell.toReal = prefer (a.map NatCell.toReal) (b.map NatCell.toReal) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      by_cases h : a.value ≤ b.value <;> simp [natPrefer, prefer, NatCell.toReal, Nat.cast_le, h]

private theorem cast_choice (weight : Fin n → ℕ) (t : NatTable n) (u v : Fin n) :
    (natChoice weight t u v).map NatCell.toReal =
      edgeChoice (fun w => (weight w : ℝ)) (castTable t) u v := by
  rw [edgeChoice, castTable_cell]
  cases h : natCell t v <;> simp [natChoice, h, NatCell.toReal, Nat.cast_add]

private theorem cast_suffix (weight : Fin n → ℕ) (goal : Fin n) (t : NatTable n) (u : Fin n) :
    (D.natSuffix weight goal t u).map NatCell.toReal =
      D.suffixChoice (fun w => (weight w : ℝ)) goal (castTable t) u := by
  unfold natSuffix suffixChoice
  split
  · rfl
  · generalize D.successors u = successors
    induction successors with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.foldr_cons, List.map_cons, bestCell, cast_prefer, cast_choice, ih]

private theorem cast_fold (weight : Fin n → ℕ) (goal : Fin n) (order : List (Fin n)) :
    castTable (D.natFold weight goal order).out =
        (D.foldLongestCounted (fun w => (weight w : ℝ)) goal order).out ∧
      (D.natFold weight goal order).steps =
        (D.foldLongestCounted (fun w => (weight w : ℝ)) goal order).steps := by
  induction order with
  | nil => simp [natFold, foldLongestCounted, castTable]
  | cons u rest ih =>
    obtain ⟨hOut, hSteps⟩ := ih
    constructor
    · change castTable ((D.natFold weight goal rest).out.set u.val
          (D.natSuffix weight goal (D.natFold weight goal rest).out u) u.isLt) =
        longestUpdate D (fun w => (weight w : ℝ)) goal u
          (D.foldLongestCounted (fun w => (weight w : ℝ)) goal rest).out
      rw [← hOut]
      simp only [castTable, Vector.map_set, longestUpdate, cast_suffix]
    · simp only [natFold, List.foldr_cons, foldLongestCounted] at hSteps ⊢
      rw [hSteps]

private theorem cast_trace (t : NatTable n) (fuel : ℕ) (u : Fin n) :
    natTrace t fuel u = traceCounted (castTable t) fuel u := by
  induction fuel generalizing u with
  | zero => rfl
  | succ fuel ih =>
    have hNext : ((natCell t u).map NatCell.toReal).bind LongestCell.next =
        (natCell t u).bind NatCell.next := by
      cases natCell t u <;> rfl
    cases h : (natCell t u).bind NatCell.next <;>
      simp [natTrace, traceCounted, hNext, h, ih]

theorem runNatLongest_eq (weight : Fin n → ℕ) (goal u : Fin n) :
    D.runNatLongest weight goal u = D.runLongest (fun w => (weight w : ℝ)) goal u := by
  obtain ⟨hOut, hSteps⟩ := D.cast_fold weight goal (List.finRange n)
  simp only [runNatLongest, runLongest, ← hOut, ← hSteps, castTable_cell, ← cast_trace]
  cases natCell (D.natFold weight goal (List.finRange n)).out u <;> rfl

theorem runNatLongest_steps (weight : Fin n → ℕ) (goal u : Fin n) :
    (D.runNatLongest weight goal u).steps ≤ 22 * n + 12 * D.arcCount + 7 := by
  rw [D.runNatLongest_eq]
  exact D.runLongest_steps _ _ _

end ConvexLean.DagDP.Indexed
