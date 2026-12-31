import ConvexLean.DagDP
import ConvexLean.Cost
import Mathlib.Basic.Real.Basic

/-! Weighted longest paths with optional values and successor pointers. -/

namespace ConvexLean.DagDP.Indexed

open PathRepresentation
open Cost (Counted)

variable {n : ℕ} (D : Indexed n)

structure LongestCell (n : ℕ) where
  value : ℝ
  next : Option (Fin n)

abbrev LongestTable (n : ℕ) := Vector (Option (LongestCell n)) n

def cell (t : LongestTable n) (u : Fin n) : Option (LongestCell n) := t[u.val]'u.isLt

noncomputable def prefer (a b : Option (LongestCell n)) : Option (LongestCell n) :=
  match a, b with
  | none, _ => b
  | _, none => a
  | some p, some q => if p.value ≤ q.value then b else a

private theorem prefer_member (a b : Option (LongestCell n)) : prefer a b = a ∨ prefer a b = b := by
  cases a with
  | none => exact Or.inr rfl
  | some a =>
    cases b with
    | none => exact Or.inl rfl
    | some b => by_cases h : a.value ≤ b.value <;> simp [prefer, h]

private theorem prefer_upper {a b c : Option (LongestCell n)} {v : LongestCell n}
    (h : a = some v ∨ b = some v) (hc : prefer a b = c) : ∃ u, c = some u ∧ v.value ≤ u.value := by
  subst c
  rcases h with rfl | rfl
  · cases b with
    | none => exact ⟨v, rfl, le_rfl⟩
    | some u =>
      by_cases he : v.value ≤ u.value
      · exact ⟨u, by simp [prefer, he], he⟩
      · exact ⟨v, by simp [prefer, he], le_rfl⟩
  · cases a with
    | none => exact ⟨v, rfl, le_rfl⟩
    | some u =>
      by_cases he : u.value ≤ v.value
      · exact ⟨v, by simp [prefer, he], le_rfl⟩
      · exact ⟨u, by simp [prefer, he], (lt_of_not_ge he).le⟩

noncomputable def bestCell : List (Option (LongestCell n)) → Option (LongestCell n)
  | [] => none
  | a :: as => prefer a (bestCell as)

private theorem bestCell_mem {xs : List (Option (LongestCell n))} {e : LongestCell n}
    (h : bestCell xs = some e) : some e ∈ xs := by
  induction xs with
  | nil => simp [bestCell] at h
  | cons a as ih =>
    rcases prefer_member a (bestCell as) with he | he
    · exact List.mem_cons.mpr (Or.inl (h.symm.trans he))
    · exact List.mem_cons_of_mem _ (ih (he.symm.trans h))

private theorem bestCell_upper {xs : List (Option (LongestCell n))} {e : LongestCell n} (h : some e ∈ xs) :
    ∃ f, bestCell xs = some f ∧ e.value ≤ f.value := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with he | he
    · exact prefer_upper (Or.inl he.symm) rfl
    · obtain ⟨f, hf, hle⟩ := ih he
      obtain ⟨g, hg, hfg⟩ := prefer_upper (a := a) (Or.inr hf) rfl
      exact ⟨g, hg, hle.trans hfg⟩

def edgeChoice (weight : Fin n → ℝ) (t : LongestTable n) (u v : Fin n) : Option (LongestCell n) :=
  (cell t v).map fun e => ⟨weight u + e.value, some v⟩

noncomputable def suffixChoice (weight : Fin n → ℝ) (goal : Fin n) (t : LongestTable n) (u : Fin n) :
    Option (LongestCell n) :=
  if u = goal then some ⟨weight u, none⟩ else bestCell ((D.successors u).map (edgeChoice weight t u))

noncomputable def longestUpdate (weight : Fin n → ℝ) (goal : Fin n) (u : Fin n) (t : LongestTable n) :
    LongestTable n := t.set u.val (D.suffixChoice weight goal t u) u.isLt

noncomputable def longestFold (weight : Fin n → ℝ) (goal : Fin n) (order : List (Fin n)) : LongestTable n :=
  order.foldr (D.longestUpdate weight goal) (Vector.replicate n none)

noncomputable def longestTable (weight : Fin n → ℝ) (goal : Fin n) : LongestTable n :=
  D.longestFold weight goal (List.finRange n)

private theorem longestUpdate_self (weight : Fin n → ℝ) (goal u : Fin n) (t : LongestTable n) :
    cell (D.longestUpdate weight goal u t) u = D.suffixChoice weight goal t u := by
  simp [cell, longestUpdate]

private theorem longestUpdate_ne {u v : Fin n} (h : u ≠ v) (weight : Fin n → ℝ) (goal : Fin n)
    (t : LongestTable n) : cell (D.longestUpdate weight goal u t) v = cell t v := by
  unfold cell longestUpdate
  exact Vector.getElem_set_ne u.isLt v.isLt (fun he => h (Fin.ext he))

private theorem suffixChoice_congr (weight : Fin n → ℝ) (goal u : Fin n) {t t' : LongestTable n}
    (h : ∀ v ∈ D.successors u, cell t v = cell t' v) :
    D.suffixChoice weight goal t u = D.suffixChoice weight goal t' u := by
  unfold suffixChoice
  split
  · rfl
  · congr 1
    apply List.map_congr_left
    intro v hv
    simp only [edgeChoice, h v hv]

theorem longestFold_fixed (weight : Fin n → ℝ) (goal : Fin n) (order : List (Fin n))
    (hSorted : order.Pairwise (· < ·)) : ∀ u ∈ order,
    cell (D.longestFold weight goal order) u = D.suffixChoice weight goal (D.longestFold weight goal order) u := by
  induction order with
  | nil => simp
  | cons a as ih =>
    have ⟨hLeft, hRest⟩ := List.pairwise_cons.mp hSorted
    intro u hu
    change cell (D.longestUpdate weight goal a (D.longestFold weight goal as)) u = _
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [D.longestUpdate_self]
      apply D.suffixChoice_congr
      intro v hv
      exact (D.longestUpdate_ne (D.advances hv).ne weight goal (D.longestFold weight goal as)).symm
    · rw [D.longestUpdate_ne (hLeft u hu).ne, ih hRest u hu]
      apply D.suffixChoice_congr
      intro v hv
      exact (D.longestUpdate_ne ((hLeft u hu).trans (D.advances hv)).ne weight goal (D.longestFold weight goal as)).symm

theorem longestTable_fixed (weight : Fin n → ℝ) (goal u : Fin n) :
    cell (D.longestTable weight goal) u = D.suffixChoice weight goal (D.longestTable weight goal) u :=
  D.longestFold_fixed weight goal (List.finRange n) (List.pairwise_lt_finRange n) u (List.mem_finRange u)

private theorem longest_goal (weight : Fin n → ℝ) (goal : Fin n) :
    cell (D.longestTable weight goal) goal = some ⟨weight goal, none⟩ := by
  rw [D.longestTable_fixed]
  simp [suffixChoice]

private theorem longest_next (weight : Fin n → ℝ) (goal u : Fin n) (hne : u ≠ goal)
    {e : LongestCell n} (he : cell (D.longestTable weight goal) u = some e) :
    ∃ v c, D.Arc u v ∧ cell (D.longestTable weight goal) v = some c ∧
      e.next = some v ∧ e.value = weight u + c.value := by
  rw [D.longestTable_fixed, suffixChoice, if_neg hne] at he
  obtain ⟨v, hv, hMap⟩ := List.mem_map.mp (bestCell_mem he)
  cases hCell : cell (D.longestTable weight goal) v with
  | none => simp [edgeChoice, hCell] at hMap
  | some c =>
    have hEq : e = ⟨weight u + c.value, some v⟩ := by simpa [edgeChoice, hCell, eq_comm] using hMap
    exact ⟨v, c, hv, hCell, congrArg LongestCell.next hEq, congrArg LongestCell.value hEq⟩

private theorem longest_considers (weight : Fin n → ℝ) (goal u v : Fin n) (hne : u ≠ goal)
    (hArc : D.Arc u v) {c : LongestCell n} (hc : cell (D.longestTable weight goal) v = some c) :
    ∃ e, cell (D.longestTable weight goal) u = some e ∧ weight u + c.value ≤ e.value := by
  rw [D.longestTable_fixed, suffixChoice, if_neg hne]
  apply bestCell_upper (e := ⟨weight u + c.value, some v⟩)
  exact List.mem_map.mpr ⟨v, hArc, by simp [edgeChoice, hc]⟩

private theorem walk_le {u v : Fin n} {xs : List (Fin n)} (h : Walk D.Arc u v xs) : u ≤ v := by
  induction h with
  | nil => exact le_rfl
  | cons ha _ ih => exact (D.advances ha).le.trans ih

theorem longest_upper {goal u : Fin n} {xs : List (Fin n)} (weight : Fin n → ℝ)
    (h : Walk D.Arc u goal xs) : ∃ e, cell (D.longestTable weight goal) u = some e ∧
      ((u :: xs).map weight).sum ≤ e.value := by
  induction h with
  | nil u => exact ⟨_, D.longest_goal weight u, by simp⟩
  | @cons u v goal xs ha ht ih =>
    have hn : u ≠ goal := ((D.advances ha).trans_le (D.walk_le ht)).ne
    obtain ⟨c, hc, hUpper⟩ := ih
    obtain ⟨e, he, hE⟩ := D.longest_considers weight goal u v hn ha hc
    exact ⟨e, he, (add_le_add le_rfl hUpper).trans hE⟩

def trace (t : LongestTable n) : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | fuel + 1, u =>
    match (cell t u).bind LongestCell.next with
    | none => []
    | some v => v :: trace t fuel v

theorem trace_optimal {weight : Fin n → ℝ} {goal u : Fin n} {fuel : ℕ} {e : LongestCell n}
    (hFuel : n - u.val ≤ fuel) (hCell : cell (D.longestTable weight goal) u = some e) :
    let xs := trace (D.longestTable weight goal) fuel u
    Walk D.Arc u goal xs ∧ ((u :: xs).map weight).sum = e.value := by
  induction fuel generalizing u e with
  | zero => have h := u.isLt; omega
  | succ fuel ih =>
    by_cases he : u = goal
    · subst u
      have hE : e = ⟨weight goal, none⟩ := Option.some.inj (hCell.symm.trans (D.longest_goal weight goal))
      subst e
      simp only [trace, hCell, Option.bind_some]
      exact ⟨.nil _, by simp⟩
    · obtain ⟨v, c, ha, hc, hNext, hValue⟩ := D.longest_next weight goal u he hCell
      have hlt := D.advances ha
      change u.val < v.val at hlt
      have hFuel' : n - v.val ≤ fuel := by have := v.isLt; omega
      have hTail := ih hFuel' hc
      simp only [trace, hCell, Option.bind_some, hNext]
      exact ⟨.cons ha hTail.1, by rw [List.map_cons, List.sum_cons, hTail.2, hValue]⟩

/-- A returned path is feasible and has maximum weight, including for signed weights. -/
theorem longest_verified (weight : Fin n → ℝ) (goal u : Fin n) :
    match cell (D.longestTable weight goal) u with
    | none => ¬ ∃ xs, Walk D.Arc u goal xs
    | some e =>
      let xs := trace (D.longestTable weight goal) n u
      Walk D.Arc u goal xs ∧ ((u :: xs).map weight).sum = e.value ∧
        ∀ ys, Walk D.Arc u goal ys → ((u :: ys).map weight).sum ≤ e.value := by
  cases hCell : cell (D.longestTable weight goal) u with
  | none =>
    rintro ⟨xs, hPath⟩
    obtain ⟨e, he, _⟩ := D.longest_upper weight hPath
    simp [hCell] at he
  | some e =>
    have hTrace := D.trace_optimal (fuel := n) (Nat.sub_le _ _) hCell
    refine ⟨hTrace.1, hTrace.2, ?_⟩
    intro ys hy
    obtain ⟨f, hf, hW⟩ := D.longest_upper weight hy
    have hEq := Option.some.inj (hf.symm.trans hCell)
    simpa only [hEq] using hW

def arcCount : ℕ := ((List.finRange n).map fun u => (D.successors u).length).sum

noncomputable def foldLongestCounted (weight : Fin n → ℝ) (goal : Fin n) (order : List (Fin n)) :
    Counted (LongestTable n) :=
  order.foldr (fun u state =>
    ⟨D.longestUpdate weight goal u state.out, state.steps + 10 + 12 * (D.successors u).length⟩)
    ⟨Vector.replicate n none, 4 * n⟩

theorem foldLongestCounted_out (weight : Fin n → ℝ) (goal : Fin n) (order : List (Fin n)) :
    (D.foldLongestCounted weight goal order).out = D.longestFold weight goal order := by
  induction order with
  | nil => rfl
  | cons u us ih =>
    change D.longestUpdate weight goal u (D.foldLongestCounted weight goal us).out = _
    rw [ih]
    rfl

theorem foldLongestCounted_steps (weight : Fin n → ℝ) (goal : Fin n) (order : List (Fin n)) :
    (D.foldLongestCounted weight goal order).steps =
      4 * n + 10 * order.length + 12 * (order.map fun u => (D.successors u).length).sum := by
  induction order with
  | nil => simp [foldLongestCounted]
  | cons u us ih =>
    change (D.foldLongestCounted weight goal us).steps + 10 + 12 * (D.successors u).length = _
    rw [ih, List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

noncomputable def traceCounted (t : LongestTable n) : ℕ → Fin n → Counted (List (Fin n))
  | 0, _ => ⟨[], 2⟩
  | fuel + 1, u =>
    match (cell t u).bind LongestCell.next with
    | none => ⟨[], 6⟩
    | some v =>
      let a := traceCounted t fuel v
      ⟨v :: a.out, a.steps + 8⟩

theorem traceCounted_verified (t : LongestTable n) (fuel : ℕ) (u : Fin n) :
    (traceCounted t fuel u).out = trace t fuel u ∧ (traceCounted t fuel u).steps ≤ 8 * fuel + 2 := by
  induction fuel generalizing u with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ fuel ih =>
    cases h : (cell t u).bind LongestCell.next with
    | none => simp [traceCounted, trace, h, Nat.mul_succ]
    | some v =>
      obtain ⟨ho, hs⟩ := ih v
      constructor
      · simp only [traceCounted, trace, h, ho]
      · simp only [traceCounted, h, Nat.mul_succ]
        omega

noncomputable def runLongest (weight : Fin n → ℝ) (goal u : Fin n) : Counted (Option (List (Fin n))) :=
  let t := D.foldLongestCounted weight goal (List.finRange n)
  match cell t.out u with
  | none => ⟨none, t.steps + 5⟩
  | some _ =>
    let a := traceCounted t.out n u
    ⟨some a.out, t.steps + a.steps + 5⟩

theorem runLongest_steps (weight : Fin n → ℝ) (goal u : Fin n) :
    (D.runLongest weight goal u).steps ≤ 22 * n + 12 * D.arcCount + 7 := by
  have ht := D.foldLongestCounted_steps weight goal (List.finRange n)
  rw [List.length_finRange] at ht
  change (D.foldLongestCounted weight goal (List.finRange n)).steps = 4 * n + 10 * n + 12 * D.arcCount at ht
  dsimp only [runLongest]
  split
  · simp only
    omega
  · have h := (traceCounted_verified (D.foldLongestCounted weight goal (List.finRange n)).out n u).2
    simp only
    omega

theorem runLongest_correct (weight : Fin n → ℝ) (goal u : Fin n) :
    match (D.runLongest weight goal u).out with
    | none => ¬ ∃ xs, Walk D.Arc u goal xs
    | some xs => Walk D.Arc u goal xs ∧
        ∀ ys, Walk D.Arc u goal ys → ((u :: ys).map weight).sum ≤ ((u :: xs).map weight).sum := by
  have h := D.longest_verified weight goal u
  have ht := D.foldLongestCounted_out weight goal (List.finRange n)
  cases he : cell (D.longestTable weight goal) u with
  | none =>
    have he' := (congrArg (fun t => cell t u) ht).trans he
    simpa only [runLongest, he', he] using h
  | some e =>
    rw [he] at h
    obtain ⟨hp, hScore, hMax⟩ := h
    have he' : cell (D.longestFold weight goal (List.finRange n)) u = some e := he
    simp only [runLongest, ht, he', (traceCounted_verified _ _ _).1]
    exact ⟨hp, fun ys hy => (hMax ys hy).trans_eq hScore.symm⟩

end ConvexLean.DagDP.Indexed
