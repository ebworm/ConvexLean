import ConvexLean.PathRepresentation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fintype.Fin
import Init.Data.List.Nat.Pairwise

/-! The specification unfolds successors. The program fills an indexed table
in reverse topological order. -/

namespace ConvexLean.DagDP

variable {n : ℕ}

structure Indexed (n : ℕ) where
  successors : Fin n → List (Fin n)
  advances : ∀ {u v}, v ∈ successors u → u < v
  successors_nodup : ∀ u, (successors u).Nodup

namespace Indexed

variable (D : Indexed n) {R : Type*} [Semiring R]

def value (weight : Fin n → R) (goal u : Fin n) : R :=
  if u = goal then weight u
  else weight u * ((D.successors u).attach.map (fun v => value weight goal v.val)).sum
termination_by n - u.val
decreasing_by
  have h := D.advances v.property
  change u.val < v.val.val at h
  have hv := v.val.isLt
  omega

def update (weight : Fin n → R) (goal u : Fin n) (table : Vector R n) : Vector R n :=
  table.set u.val (if u = goal then weight u
    else weight u * ((D.successors u).attach.map fun v => table[v.val.val]'v.val.isLt).sum) u.isLt

def foldTable (weight : Fin n → R) (goal : Fin n) (order : List (Fin n)) : Vector R n :=
  order.foldr (D.update weight goal) (Vector.replicate n 0)

private theorem eval_update (weight : Fin n → R) (goal u : Fin n) (table : Vector R n)
    (h : ∀ v ∈ D.successors u, table[v.val]'v.isLt = D.value weight goal v) :
    (D.update weight goal u table)[u.val]'u.isLt = D.value weight goal u := by
  rw [update, Vector.getElem_set_self, value]
  by_cases he : u = goal
  · simp [he]
  · simp only [if_neg he]
    apply congrArg (fun xs : List R => weight u * xs.sum)
    apply List.map_congr_left
    intro v _
    exact h v.val v.property

theorem foldTable_spec (weight : Fin n → R) (goal : Fin n) (order : List (Fin n))
    (hOrd : order.Pairwise (· < ·))
    (hClosed : ∀ u ∈ order, ∀ v ∈ D.successors u, v ∈ order) :
    ∀ u ∈ order, (D.foldTable weight goal order)[u.val]'u.isLt = D.value weight goal u := by
  induction order with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hFirst, hRest⟩ := List.pairwise_cons.mp hOrd
    have hTail : ∀ u ∈ rest, ∀ v ∈ D.successors u, v ∈ rest := by
      intro u hu v hv
      rcases List.mem_cons.mp (hClosed u (List.mem_cons_of_mem _ hu) v hv) with h | h
      · subst v
        exact ((not_lt_of_ge (hFirst u hu).le) (D.advances hv)).elim
      · exact h
    intro u hu
    by_cases hua : u = a
    · subst u
      apply D.eval_update weight goal a (D.foldTable weight goal rest)
      intro v hv
      apply ih hRest hTail v
      exact (List.mem_cons.mp (hClosed a (by simp) v hv)).resolve_left (D.advances hv).ne'
    · have huTail := (List.mem_cons.mp hu).resolve_left hua
      change (D.update weight goal a (D.foldTable weight goal rest))[u.val]'u.isLt = _
      have he : a.val ≠ u.val := fun h => hua (Fin.val_inj.mp h.symm)
      rw [update, Vector.getElem_set_ne a.isLt u.isLt he]
      exact ih hRest hTail u huTail

/-- All suffix states in increasing topological order. -/
def run (weight : Fin n → R) (goal : Fin n) : Vector R n :=
  D.foldTable weight goal (List.finRange n)

theorem run_spec (weight : Fin n → R) (goal u : Fin n) :
    (D.run weight goal)[u.val]'u.isLt = D.value weight goal u :=
  D.foldTable_spec weight goal (List.finRange n) (List.pairwise_lt_finRange n)
    (fun _ _ v _ => List.mem_finRange v) u (List.mem_finRange u)

open PathRepresentation

def Arc (a b : Fin n) : Prop := b ∈ D.successors a

/-- Enumerating the paths is a specification, separate from the memoized program. -/
def paths (goal u : Fin n) : List (List (Fin n)) :=
  if u = goal then [[]]
  else (D.successors u).attach.flatMap fun v => (paths goal v.val).map (v.val :: ·)
termination_by n - u.val
decreasing_by
  have h := D.advances v.property
  change u.val < v.val.val at h
  have hv := v.val.isLt
  omega

private theorem walk_end_le {a b : Fin n} {xs : List (Fin n)} (h : Walk D.Arc a b xs) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons he _ ih => exact (D.advances he).le.trans ih

private theorem walk_nil_end {a b : Fin n} (h : Walk D.Arc a b []) : a = b := by
  cases h
  rfl

private theorem walk_cons_head {a b v : Fin n} {vs : List (Fin n)}
    (h : Walk D.Arc a b (v :: vs)) : D.Arc a v ∧ Walk D.Arc v b vs := by
  cases h with
  | cons he ht => exact ⟨he, ht⟩

theorem mem_paths (goal u : Fin n) (xs : List (Fin n)) :
    xs ∈ D.paths goal u ↔ Walk D.Arc u goal xs := by
  rw [paths]
  by_cases hu : u = goal
  · rw [ite_eq_left hu, List.mem_singleton]
    subst u
    constructor
    · rintro rfl
      exact .nil _
    · intro h
      cases h with
      | nil => rfl
      | cons he ht => exact ((not_lt_of_ge (D.walk_end_le ht)) (D.advances he)).elim
  · rw [if_neg hu]
    constructor
    · intro h
      obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨vs, hvs, rfl⟩ := List.mem_map.mp hm
      exact .cons v.property ((mem_paths goal v.val vs).mp hvs)
    · intro h
      cases xs with
      | nil => exact (hu (D.walk_nil_end h)).elim
      | cons v vs =>
        obtain ⟨he, ht⟩ := D.walk_cons_head h
        let w : {w // w ∈ D.successors u} := ⟨v, he⟩
        exact List.mem_flatMap.mpr ⟨w, by simp, List.mem_map.mpr ⟨vs, (mem_paths goal v vs).mpr ht, rfl⟩⟩
termination_by n - u.val
decreasing_by
  all_goals first
  | have ha := D.advances v.property
    change u.val < v.val.val at ha
    have hv := v.val.isLt
    omega
  | have ha := D.advances he
    have hv := v.isLt
    change u.val < v.val at ha
    omega

theorem paths_nodup (goal u : Fin n) : (D.paths goal u).Nodup := by
  rw [paths]
  split
  · simp
  · apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => (paths_nodup goal v.val).map fun _ _ he => (List.cons.inj he).2, ?_⟩
    apply (D.successors_nodup u).attach.imp
    intro v w hne route hv hw
    obtain ⟨vs, _, hv⟩ := List.mem_map.mp hv
    obtain ⟨ws, _, hw⟩ := List.mem_map.mp hw
    exact hne (Subtype.ext (List.cons.inj (hv.trans hw.symm)).1)
termination_by n - u.val
decreasing_by
  have ha := D.advances v.property
  change u.val < v.val.val at ha
  have hv := v.val.isLt
  omega

private theorem sum_flatmap_map {α β : Type*} (xs : List α) (f : α → List β) (g : β → R) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [List.sum_append, ih]

private theorem sum_scale {α : Type*} (xs : List α) (c : R) (f : α → R) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

/-- The computed value is the sum of the products of node weights on all paths. -/
theorem value_eq_path_sum (weight : Fin n → R) (goal u : Fin n) :
    D.value weight goal u = ((D.paths goal u).map fun xs => ((u :: xs).map weight).prod).sum := by
  rw [value, paths]
  by_cases h : u = goal
  · simp [h]
  · simp only [if_neg h]
    rw [sum_flatmap_map, ← sum_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    rw [value_eq_path_sum weight goal v.val, ← sum_scale]
    simp [List.map_map, Function.comp_def]
termination_by n - u.val
decreasing_by
  have ha := D.advances v.property
  change u.val < v.val.val at ha
  have hv := v.val.isLt
  omega

theorem count_spec (goal u : Fin n) :
    (D.run (fun _ => (1 : ℕ)) goal)[u.val]'u.isLt = (D.paths goal u).length := by
  rw [D.run_spec, D.value_eq_path_sum]
  have hp (xs : List (Fin n)) : (xs.map (fun _ => (1 : ℕ))).prod = 1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp [hp, List.map_const, List.sum_replicate_nat]

end Indexed
end ConvexLean.DagDP
