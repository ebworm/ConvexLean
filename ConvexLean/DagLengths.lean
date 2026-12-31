import ConvexLean.DagDP
import ConvexLean.Cost

/-! Count paths by the number of labeled nodes on them. -/

namespace ConvexLean.DagDP.Indexed

open Cost (Counted)

variable {n : ℕ} (D : Indexed n)

def labelCount (label : Fin n → Bool) (xs : List (Fin n)) : ℕ := (xs.filter label).length

private theorem labelCount_cons (label : Fin n → Bool) (u : Fin n) (xs : List (Fin n)) :
    labelCount label (u :: xs) = (if label u then 1 else 0) + labelCount label xs := by
  cases h : label u <;> simp [labelCount, List.filter_cons, h, Nat.add_comm]

def lengthValue (label : Fin n → Bool) (goal u : Fin n) (k : ℕ) : ℕ :=
  if u = goal then if k = (if label u then 1 else 0) then 1 else 0
  else if k = 0 ∧ label u then 0
  else ((D.successors u).attach.map fun v => lengthValue label goal v.val (k - (if label u then 1 else 0))).sum
termination_by n - u.val
decreasing_by
  have h := D.advances v.property
  change u.val < v.val.val at h
  have hv := v.val.isLt
  omega

abbrev LengthTable (n cap : ℕ) := Vector (Vector ℕ (cap + 1)) n

def getLength {cap : ℕ} (t : LengthTable n cap) (u : Fin n) (k : Fin (cap + 1)) : ℕ :=
  (t[u.val]'u.isLt)[k.val]'k.isLt

def shifted {cap : ℕ} (label : Fin n → Bool) (u : Fin n) (k : Fin (cap + 1)) : Fin (cap + 1) :=
  ⟨k.val - (if label u then 1 else 0), (Nat.sub_le _ _).trans_lt k.isLt⟩

def lengthRow {cap : ℕ} (label : Fin n → Bool) (goal u : Fin n) (t : LengthTable n cap) : Vector ℕ (cap + 1) :=
  Vector.ofFn fun k =>
    if u = goal then if k.val = (if label u then 1 else 0) then 1 else 0
    else if k.val = 0 ∧ label u then 0
    else ((D.successors u).attach.map fun v => getLength t v.val (shifted label u k)).sum

def lengthUpdate {cap : ℕ} (label : Fin n → Bool) (goal u : Fin n) (t : LengthTable n cap) : LengthTable n cap :=
  t.set u.val (D.lengthRow label goal u t) u.isLt

def lengthFold {cap : ℕ} (label : Fin n → Bool) (goal : Fin n) (order : List (Fin n)) : LengthTable n cap :=
  order.foldr (D.lengthUpdate label goal) (Vector.replicate n (Vector.replicate (cap + 1) 0))

private theorem getLength_update_self {cap : ℕ} (label : Fin n → Bool) (goal u : Fin n)
    (t : LengthTable n cap) (k : Fin (cap + 1)) :
    getLength (D.lengthUpdate label goal u t) u k = (D.lengthRow label goal u t)[k.val]'k.isLt := by
  simp [getLength, lengthUpdate]

private theorem getLength_update_ne {cap : ℕ} (label : Fin n → Bool) (goal u v : Fin n) (huv : u ≠ v)
    (t : LengthTable n cap) (k : Fin (cap + 1)) : getLength (D.lengthUpdate label goal u t) v k = getLength t v k := by
  unfold getLength lengthUpdate
  rw [Vector.getElem_set_ne u.isLt v.isLt (fun he => huv (Fin.ext he))]

theorem lengthFold_spec {cap : ℕ} (label : Fin n → Bool) (goal : Fin n) (order : List (Fin n))
    (hSorted : order.Pairwise (· < ·)) (hClosed : ∀ u ∈ order, ∀ v ∈ D.successors u, v ∈ order) :
    ∀ u ∈ order, ∀ k : Fin (cap + 1),
      getLength (D.lengthFold label goal order) u k = D.lengthValue label goal u k.val := by
  induction order with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hSorted
    have hRest : ∀ u ∈ as, ∀ v ∈ D.successors u, v ∈ as := by
      intro u hu v hv
      exact (List.mem_cons.mp (hClosed u (List.mem_cons_of_mem _ hu) v hv)).resolve_left
        (fun he => (not_lt_of_ge (hFirst u hu).le) (he ▸ D.advances hv))
    intro u hu k
    change getLength (D.lengthUpdate label goal a (D.lengthFold label goal as)) u k = _
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [D.getLength_update_self, lengthRow, Vector.getElem_ofFn, lengthValue]
      by_cases hGoal : u = goal
      · simp [hGoal]
      · simp only [if_neg hGoal]
        by_cases hZero : k.val = 0 ∧ label u
        · simp [hZero]
        · simp only [if_neg hZero]
          apply congrArg List.sum
          apply List.map_congr_left
          intro v _
          exact ih hTail hRest v.val ((List.mem_cons.mp (hClosed u (by simp) v.val v.property)).resolve_left
            (D.advances v.property).ne') (shifted label u k)
    · rw [D.getLength_update_ne label goal a u (hFirst u hu).ne]
      exact ih hTail hRest u hu k

def runLengths (label : Fin n → Bool) (goal : Fin n) (cap : ℕ) : LengthTable n cap :=
  D.lengthFold label goal (List.finRange n)

private theorem countP_flatmap {α β : Type*} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).countP p = (xs.map fun x => (f x).countP p).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.countP_append, ih]

theorem lengthValue_spec (label : Fin n → Bool) (goal u : Fin n) (k : ℕ) :
    D.lengthValue label goal u k = (D.paths goal u).countP (fun xs => decide (labelCount label (u :: xs) = k)) := by
  rw [lengthValue, paths]
  by_cases h : u = goal
  · simp only [if_pos h]
    have hLen : labelCount label [u] = (if label u then 1 else 0) := by
      cases hl : label u <;> simp [labelCount, hl]
    by_cases hk : k = (if label u then 1 else 0)
    · simp [hLen, hk]
    · have hk' := Ne.symm hk
      simp [hLen, hk, hk']
  · simp only [if_neg h]
    rw [countP_flatmap]
    by_cases hz : k = 0 ∧ label u
    · obtain ⟨rfl, hl⟩ := hz
      simp [hl, List.countP_map, labelCount_cons]
    · rw [if_neg hz]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      rw [lengthValue_spec label goal v.val, List.countP_map]
      congr 1
      funext xs
      simp only [Function.comp_apply, labelCount_cons label u]
      congr 1
      cases hLabel : label u <;> simp [hLabel] at hz ⊢
      omega
termination_by n - u.val
decreasing_by
  have h := D.advances v.property
  change u.val < v.val.val at h
  have hv := v.val.isLt
  omega

theorem runLengths_spec (label : Fin n → Bool) (goal u : Fin n) {cap : ℕ} (k : Fin (cap + 1)) :
    getLength (D.runLengths label goal cap) u k =
      (D.paths goal u).countP (fun xs => decide (labelCount label (u :: xs) = k.val)) := by
  rw [runLengths, D.lengthFold_spec label goal (List.finRange n) (List.pairwise_lt_finRange n)
    (fun _ _ v _ => List.mem_finRange v) u (List.mem_finRange u), D.lengthValue_spec]

def foldLengthsCounted {cap : ℕ} (label : Fin n → Bool) (goal : Fin n) (order : List (Fin n)) :
    Counted (LengthTable n cap) :=
  order.foldr (fun u state =>
    ⟨D.lengthUpdate label goal u state.out, state.steps + (cap + 1) * (12 + 8 * (D.successors u).length)⟩)
    ⟨Vector.replicate n (Vector.replicate (cap + 1) 0), 4 * (cap + 1) * n⟩

theorem foldLengthsCounted_out {cap : ℕ} (label : Fin n → Bool) (goal : Fin n) (order : List (Fin n)) :
    ((D.foldLengthsCounted label goal order : Counted (LengthTable n cap))).out = D.lengthFold label goal order := by
  induction order with
  | nil => rfl
  | cons u us ih =>
    change D.lengthUpdate label goal u (D.foldLengthsCounted label goal us).out = _
    rw [ih]
    rfl

theorem foldLengthsCounted_steps {cap : ℕ} (label : Fin n → Bool) (goal : Fin n) (order : List (Fin n)) :
    ((D.foldLengthsCounted label goal order : Counted (LengthTable n cap))).steps =
      (cap + 1) * (4 * n + 12 * order.length + 8 * (order.map fun u => (D.successors u).length).sum) := by
  induction order with
  | nil => simp [foldLengthsCounted]; ac_rfl
  | cons u us ih =>
    change (D.foldLengthsCounted label goal us : Counted (LengthTable n cap)).steps + _ = _
    rw [ih, List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.mul_add 8, ← Nat.mul_add]
    congr 1
    omega

def runLengthsCounted (label : Fin n → Bool) (goal : Fin n) (cap : ℕ) : Counted (LengthTable n cap) :=
  D.foldLengthsCounted label goal (List.finRange n)

theorem runLengthsCounted_verified (label : Fin n → Bool) (goal : Fin n) (cap : ℕ) :
    (∀ u (k : Fin (cap + 1)), getLength (D.runLengthsCounted label goal cap).out u k =
      (D.paths goal u).countP (fun xs => decide (labelCount label (u :: xs) = k.val))) ∧
    (D.runLengthsCounted label goal cap).steps =
      (cap + 1) * (16 * n + 8 * ((List.finRange n).map fun u => (D.successors u).length).sum) := by
  constructor
  · intro u k
    rw [runLengthsCounted, D.foldLengthsCounted_out]
    exact D.runLengths_spec label goal u k
  · rw [runLengthsCounted, D.foldLengthsCounted_steps, List.length_finRange]
    congr 1
    omega

end ConvexLean.DagDP.Indexed
