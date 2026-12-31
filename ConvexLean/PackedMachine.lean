import ConvexLean.PackedMaximum
import Init.Data.Vector.Lemmas

/-! Array realization of the packed scan. A direction block is stored in
reverse execution order so that no source is written before it is read
in that block. This has the same effect as frozen source reads. -/

noncomputable section

namespace ConvexLean.PackedCounts

open Cost (Counted)
open Scan (Edge)

variable {n : Nat}

def realSet (table : Vector ℝ n) (v : Fin n) (x : ℝ) : Vector ℝ n :=
  table.set v.val x v.isLt

theorem realSet_get (table : Vector ℝ n) (v u : Fin n) (x : ℝ) :
    (realSet table v x).get u = if u = v then x else table.get u := by
  change (table.set v.val x v.isLt)[u.val]'u.isLt = if u = v then x else table[u.val]'u.isLt
  by_cases hu : u = v
  · subst u
    simp
  · have hne : v.val ≠ u.val := fun h => hu (Fin.ext h.symm)
    simp [Vector.getElem_set_ne _ _ hne, hu]

def arrayRelax (base : ℝ) (table : Vector ℝ n) (e : Edge (Fin n)) : Vector ℝ n :=
  realSet table e.2 (table.get e.2 + base * table.get e.1)

theorem arrayRelax_get (base : ℝ) (table : Vector ℝ n) (e : Edge (Fin n)) (v : Fin n) :
    (arrayRelax base table e).get v = packedRelax base table.get table.get e v := by
  simp only [arrayRelax, realSet_get, packedRelax]
  split
  · rename_i h
    rw [h]
  · rfl

def arrayBlock (base : ℝ) (table : Vector ℝ n) : List (Edge (Fin n)) → Counted (Vector ℝ n)
  | [] => ⟨table, 4⟩
  | e :: es =>
    let earlier := arrayBlock base table es
    ⟨arrayRelax base earlier.out e, earlier.steps + 32⟩

private theorem packedBlock_untouched (base : ℝ) (table : Fin n → ℝ)
    (es : List (Edge (Fin n))) (v : Fin n) (h : ∀ e ∈ es, v ≠ e.2) :
    packedBlock base table es v = table v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    simp only [packedBlock, packedRelax, ite_eq_right he]
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf))

theorem arrayBlock_out (base : ℝ) (table : Vector ℝ n) (es : List (Edge (Fin n)))
    (h : Scan.Safe es) (v : Fin n) :
    (arrayBlock base table es).out.get v = packedBlock base table.get es v := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hs, ht⟩ := List.pairwise_cons.mp h
    have he := packedBlock_untouched base table.get es e.1 hs
    simp only [arrayBlock, arrayRelax_get, packedBlock, packedRelax]
    rw [ih ht v, ih ht e.1, he]

theorem arrayBlock_steps (base : ℝ) (table : Vector ℝ n) (es : List (Edge (Fin n))) :
    (arrayBlock base table es).steps = 32 * es.length + 4 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [arrayBlock, ih, List.length_cons, Nat.mul_succ]

def powerList (radix current : ℝ) : Nat → Counted (List ℝ)
  | 0 => ⟨[], 4⟩
  | size + 1 =>
    let next := powerList radix (current * radix) size
    ⟨current :: next.out, next.steps + 12⟩

theorem powerList_get (radix current : ℝ) (size i : Nat) (hi : i < size) :
    (powerList radix current size).out[i]? = some (current * radix ^ i) := by
  induction size generalizing current i with
  | zero => omega
  | succ size ih =>
    cases i with
    | zero => simp [powerList]
    | succ i =>
      simp only [powerList, List.getElem?_cons_succ]
      rw [ih (current * radix) i (by omega), pow_succ]
      congr 1
      rw [mul_right_comm, mul_assoc]

theorem powerList_length (radix current : ℝ) (size : Nat) :
    (powerList radix current size).out.length = size := by
  induction size generalizing current with
  | zero => rfl
  | succ size ih => simp [powerList, ih]

theorem powerList_steps (radix current : ℝ) (size : Nat) :
    (powerList radix current size).steps = 12 * size + 4 := by
  induction size generalizing current with
  | zero => rfl
  | succ size ih => simp [powerList, ih, Nat.mul_succ]

def radixPowers (radix : ℝ) (marks : Nat) : Counted (Array ℝ) :=
  let entries := powerList radix 1 marks
  ⟨entries.out.toArray, entries.steps + 8 * marks + 8⟩

theorem radixPowers_get (radix : ℝ) (marks i : Nat) (hi : i < marks) :
    (radixPowers radix marks).out[i]? = some (radix ^ i) := by
  simpa [radixPowers] using powerList_get radix 1 marks i hi

theorem radixPowers_steps (radix : ℝ) (marks : Nat) :
    (radixPowers radix marks).steps ≤ 20 * marks + 12 := by
  simp only [radixPowers, powerList_steps]
  omega

structure ArrayState (n : Nat) where
  table : Vector ℝ n
  total : ℝ

def ArrayState.logical (s : ArrayState n) : RealState (Fin n) := ⟨s.table.get, s.total⟩

def arrayInitial (n : Nat) : ArrayState n := ⟨Vector.replicate n 0, 0⟩

def arrayStep (base : ℝ) (powers : Array ℝ) (marks : Nat) (event : Event (Fin n))
    (state : ArrayState n) : Counted (ArrayState n) :=
  match event with
  | .inject mark p =>
    ⟨{ state with table := realSet state.table p (state.table.get p + powers[mark]?.getD 0) }, 24⟩
  | .edges _ block =>
    let result := arrayBlock base state.table block
    ⟨{ state with table := result.out }, result.steps + 12⟩
  | .read mark v =>
    ⟨{ state with total := state.total + powers[marks - 1 - mark]?.getD 0 * state.table.get v }, 24⟩

def ArrayEventValid (marks : Nat) : Event (Fin n) → Prop
  | .inject i _ | .read i _ => i < marks
  | .edges _ block => Scan.Safe block

theorem arrayStep_out (base radix : ℝ) (marks : Nat) (event : Event (Fin n))
    (state : ArrayState n) (h : ArrayEventValid marks event) :
    (arrayStep base (radixPowers radix marks).out marks event state).out.logical =
      realStep base radix marks event state.logical := by
  cases event with
  | inject i p =>
    simp only [arrayStep, ArrayState.logical, realStep]
    congr 1
    funext v
    rw [realSet_get, radixPowers_get radix marks i h]
    by_cases hv : v = p <;> simp [hv]
  | edges copy block =>
    simp only [arrayStep, ArrayState.logical, realStep]
    congr 1
    funext v
    exact arrayBlock_out base state.table block h v
  | read i v =>
    have hi : marks - 1 - i < marks := by change i < marks at h; omega
    simp [arrayStep, ArrayState.logical, realStep, radixPowers_get radix marks _ hi]

def arrayFold (base : ℝ) (powers : Array ℝ) (marks : Nat) :
    List (Event (Fin n)) → ArrayState n → Counted (ArrayState n)
  | [], state => ⟨state, 4⟩
  | event :: events, state =>
    let one := arrayStep base powers marks event state
    let rest := arrayFold base powers marks events one.out
    ⟨rest.out, one.steps + rest.steps + 8⟩

theorem arrayFold_out (base radix : ℝ) (marks : Nat) (events : List (Event (Fin n))) (state : ArrayState n)
    (h : ∀ e ∈ events, ArrayEventValid marks e) :
    (arrayFold base (radixPowers radix marks).out marks events state).out.logical =
      events.foldl (fun s e => realStep base radix marks e s) state.logical := by
  induction events generalizing state with
  | nil => rfl
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    have ht : ∀ f ∈ es, ArrayEventValid marks f := fun f hf => h f (List.mem_cons_of_mem _ hf)
    simp only [arrayFold, List.foldl_cons, ih _ ht, arrayStep_out _ _ _ _ _ he]

theorem arrayFold_steps (base : ℝ) (powers : Array ℝ) (marks : Nat)
    (events : List (Event (Fin n))) (state : ArrayState n) :
    (arrayFold base powers marks events state).steps ≤ 32 * (taggedEdges events).length + 32 * events.length + 4 := by
  induction events generalizing state with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have hrest := ih (arrayStep base powers marks e state).out
    cases e <;> simp only [arrayFold, arrayStep, arrayBlock_steps, List.length_cons, List.length_append,
      List.length_map, taggedEdges_inject_cons, taggedEdges_read_cons, taggedEdges_edge_cons] at * <;> omega

def arraySweep (base radix : ℝ) (marks : Nat) (events : List (Event (Fin n))) : Counted ℝ :=
  let powers := radixPowers radix marks
  let run := arrayFold base powers.out marks events (arrayInitial n)
  ⟨run.out.total, 4 * n + 16 + powers.steps + run.steps⟩

theorem arraySweep_out (base radix : ℝ) (marks : Nat) (events : List (Event (Fin n)))
    (h : ∀ e ∈ events, ArrayEventValid marks e) :
    (arraySweep base radix marks events).out =
      (events.foldl (fun s e => realStep base radix marks e s) (zeroReal (Fin n))).total := by
  have he := arrayFold_out base radix marks events (arrayInitial n) h
  have hiz : (arrayInitial n).logical = zeroReal (Fin n) := by
    simp only [arrayInitial, ArrayState.logical, zeroReal]
    congr 1
    funext v
    change (Vector.replicate n (0 : ℝ))[v.val]'v.isLt = 0
    simp
  rw [hiz] at he
  exact congrArg RealState.total he

theorem arraySweep_steps (base radix : ℝ) (marks : Nat) (events : List (Event (Fin n))) :
    (arraySweep base radix marks events).steps ≤
      4 * n + 20 * marks + 32 * (taggedEdges events).length + 32 * events.length + 32 := by
  have hp := radixPowers_steps radix marks
  have hs := arrayFold_steps base (radixPowers radix marks).out marks events (arrayInitial n)
  simp only [arraySweep]
  omega

end ConvexLean.PackedCounts
