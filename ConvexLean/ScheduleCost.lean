import ConvexLean.Cost
import ConvexLean.Directions

/-! Counted construction of the shared schedule. The two vertex loops emit
the directed edges into one list. A single sort and one grouping pass prepare
that list for every start.
-/

namespace ConvexLean.ScheduleCost

open Cost (Counted)
open Scan (Edge)

variable {n : Nat}

private def emitRow (u : Fin n) (suffix : List (Edge (Fin n))) :
    List (Fin n) → Counted (List (Edge (Fin n)))
  | [] => ⟨suffix, 4⟩
  | v :: vs =>
    let rest := emitRow u suffix vs
    if v = u then ⟨rest.out, rest.steps + 12⟩
    else ⟨(u, v) :: rest.out, rest.steps + 16⟩

@[simp] private theorem emitRow_out (u : Fin n) (suffix : List (Edge (Fin n))) (vs : List (Fin n)) :
    (emitRow u suffix vs).out = ((vs.filter (· != u)).map ((u, ·))) ++ suffix := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v = u <;> simp [emitRow, hv, ih]

private theorem emitRow_steps (u : Fin n) (suffix : List (Edge (Fin n))) (vs : List (Fin n)) :
    (emitRow u suffix vs).steps ≤ 16 * vs.length + 4 := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    by_cases hv : v = u
    · simp only [emitRow, ite_eq_left hv, List.length_cons]
      omega
    · simp only [emitRow, ite_eq_right hv, List.length_cons]
      omega

private def emitEdges (vs : List (Fin n)) : List (Fin n) → Counted (List (Edge (Fin n)))
  | [] => ⟨[], 4⟩
  | u :: us =>
    let rest := emitEdges vs us
    let row := emitRow u rest.out vs
    ⟨row.out, rest.steps + row.steps + 16⟩

@[simp] private theorem emitEdges_out (vs us : List (Fin n)) :
    (emitEdges vs us).out = us.flatMap fun u => ((vs.filter (· != u)).map ((u, ·))) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [emitEdges, ih]

private theorem emitEdges_steps (vs us : List (Fin n)) :
    (emitEdges vs us).steps ≤ (16 * vs.length + 20) * us.length + 4 := by
  induction us with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    have hr := emitRow_steps u (emitEdges vs us).out vs
    simp only [emitEdges, List.length_cons, Nat.mul_succ]
    omega

private theorem emit_allEdges (n : Nat) :
    (emitEdges (List.finRange n) (List.finRange n)).out = Directions.allEdges n := by
  rw [emitEdges_out, Directions.allEdges]
  apply congrArg (fun f => (List.finRange n).flatMap f)
  funext u
  rw [Directions.edgesFrom, (List.nodup_finRange n).erase_eq_filter]

section Grouping

variable {A K : Type} [LinearOrder K]

private def groupRun (key : A → K) (cmp : Nat) : List A → Counted (List (List A))
  | [] => ⟨[], 4⟩
  | a :: as =>
    let rest := groupRun key cmp as
    ⟨Directions.pushGroup key a rest.out, rest.steps + cmp + 24⟩

@[simp] private theorem groupRun_out (key : A → K) (cmp : Nat) (as : List A) :
    (groupRun key cmp as).out = Directions.groupByKey key as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [groupRun, Directions.groupByKey, ih]

private theorem groupRun_steps (key : A → K) (cmp : Nat) (as : List A) :
    (groupRun key cmp as).steps ≤ (cmp + 24) * as.length + 4 := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [groupRun, List.length_cons, Nat.mul_succ]
    omega

end Grouping

structure Prepared (n : Nat) where
  starts : List (Fin n)
  capacity : Nat
  blocks : List (List (Edge (Fin n)))

/-- Charge edge comparisons at 128 steps and direction equality at 64 in
    the real RAM. Both recompute the keys from at most four coordinate pairs.
    The remaining setup charge covers the finite range and the pool size. -/
noncomputable def prepare (P : Input n) : Counted (Prepared n) :=
  let starts := List.finRange n
  let emitted := emitEdges starts starts
  let sorted := Cost.sort (Directions.edgeLEBool P) 128 emitted.out
  let grouped := groupRun (Directions.direction P) 64 sorted.out
  ⟨⟨starts, n * (n - 1) + 1, grouped.out⟩, 16 * n + 32 + emitted.steps + sorted.steps + grouped.steps⟩

theorem prepare_out (P : Input n) :
    (prepare P).out = ⟨List.finRange n, n * (n - 1) + 1, Directions.schedule P⟩ := by
  simp only [prepare, emit_allEdges, groupRun_out, Directions.schedule, Directions.groupsOf, Directions.sortedEdges,
    Cost.sort_out]

theorem prepare_steps (P : Input n) : (prepare P).steps ≤ 640 * (n + 1) ^ 3 := by
  let starts := List.finRange n
  let emitted := emitEdges starts starts
  let sorted := Cost.sort (Directions.edgeLEBool P) 128 emitted.out
  have hemit : emitted.steps ≤ (16 * n + 20) * n + 4 := by
    simpa only [emitted, starts, List.length_finRange] using emitEdges_steps starts starts
  have hedge : emitted.out.length ≤ n * n := by
    simp only [emitted, starts, emit_allEdges, Directions.length_allEdges]
    exact Nat.mul_le_mul_left n (by omega)
  have hsort : sorted.steps ≤ 448 * (n + 1) ^ 3 :=
    Cost.sort_steps_cubic _ _ n _ hedge
  have hlen : sorted.out.length ≤ n * n := by
    simpa only [sorted, Cost.sort_out, List.length_mergeSort] using hedge
  have hgroup := groupRun_steps (Directions.direction P) 64 sorted.out
  have hrest : 16 * n + 32 + emitted.steps + (groupRun (Directions.direction P) 64 sorted.out).steps
      ≤ 192 * (n + 1) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add] at hemit ⊢
    rw [Nat.mul_assoc 16 n n] at hemit
    omega
  have hpow : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by
    rw [show (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) from rfl]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hrest' := Nat.le_trans hrest (Nat.mul_le_mul_left 192 hpow)
  change 16 * n + 32 + emitted.steps + sorted.steps + (groupRun (Directions.direction P) 64 sorted.out).steps
    ≤ 640 * (n + 1) ^ 3
  omega

/-- Logarithmic preparation bound for algorithms that share this edge order
    over several sweeps. -/
theorem prepare_steps_square_log (P : Input n) (b : Nat) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    (prepare P).steps ≤ 1100 * ((n + 1) ^ 2 * b) := by
  let starts := List.finRange n
  let emitted := emitEdges starts starts
  let sorted := Cost.sort (Directions.edgeLEBool P) 128 emitted.out
  let m := emitted.out.length
  have hemit : emitted.steps ≤ (16 * n + 20) * n + 4 := by
    simpa only [emitted, starts, List.length_finRange] using emitEdges_steps starts starts
  have hm : m ≤ n * n := by
    simp only [m, emitted, starts, emit_allEdges, Directions.length_allEdges]
    exact Nat.mul_le_mul_left n (by omega)
  have hn : n ≤ 2 ^ b := by omega
  have hmlog : m.log2 + 2 ≤ 4 * b := by
    by_cases hz : m = 0
    · simp [hz]; omega
    · have hp : m ≤ 2 ^ (b * 2) := by
        rw [Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
        exact hm.trans (Nat.mul_le_mul hn hn)
      have ht : m < 2 ^ (b * 2 + 1) := hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hh := (Nat.log2_lt hz).mpr ht
      omega
  have hk : max 1 m ≤ (n + 1) ^ 2 := by
    apply Nat.max_le.mpr
    exact ⟨Nat.pow_pos (by omega), hm.trans (by
      rw [Nat.pow_succ, Nat.pow_one]
      exact Nat.mul_le_mul (by omega) (by omega))⟩
  have hsort : sorted.steps ≤ 896 * ((n + 1) ^ 2 * b) := by
    have h := Cost.sort_steps_log (Directions.edgeLEBool P) 128 emitted.out
    change sorted.steps ≤ (224 * (m.log2 + 2)) * max 1 m at h
    apply h.trans
    calc
      _ ≤ (224 * (4 * b)) * (n + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 224 hmlog) hk
      _ = _ := by ring
  have hlen : sorted.out.length ≤ n * n := by
    simpa only [sorted, Cost.sort_out, List.length_mergeSort] using hm
  have hgroup := groupRun_steps (Directions.direction P) 64 sorted.out
  have hrest : 16 * n + 32 + emitted.steps + (groupRun (Directions.direction P) 64 sorted.out).steps
      ≤ 192 * (n + 1) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add] at hemit ⊢
    rw [Nat.mul_assoc 16 n n] at hemit
    omega
  have hrest' := hrest.trans (Nat.mul_le_mul_left 192 (Nat.le_mul_of_pos_right _ hb))
  change 16 * n + 32 + emitted.steps + sorted.steps + (groupRun (Directions.direction P) 64 sorted.out).steps
    ≤ 1100 * ((n + 1) ^ 2 * b)
  omega

private def groupWith (same : Edge (Fin n) → Edge (Fin n) → Bool) (fee : Nat) :
    List (Edge (Fin n)) → Counted (List (List (Edge (Fin n))))
  | [] => ⟨[], 4⟩
  | a :: as =>
    let rest := groupWith same fee as
    let out := match rest.out with
      | (b :: more) :: bs => if same a b then (a :: b :: more) :: bs else [a] :: (b :: more) :: bs
      | bs => [a] :: bs
    ⟨out, rest.steps + fee + 24⟩

private theorem groupWith_out (P : Input n) (same : Edge (Fin n) → Edge (Fin n) → Bool) (fee : Nat)
    (h : ∀ a b, same a b = true ↔ Directions.direction P a = Directions.direction P b)
    (es : List (Edge (Fin n))) :
    (groupWith same fee es).out = Directions.groupByKey (Directions.direction P) es := by
  induction es with
  | nil => rfl
  | cons a as ih =>
    simp only [groupWith, Directions.groupByKey, ih]
    cases Directions.groupByKey (Directions.direction P) as with
    | nil => rfl
    | cons b bs =>
      cases b with
      | nil => rfl
      | cons b more => simp only [Directions.pushGroup, h]

private theorem groupWith_steps (same : Edge (Fin n) → Edge (Fin n) → Bool) (fee : Nat)
    (es : List (Edge (Fin n))) : (groupWith same fee es).steps = (fee + 24) * es.length + 4 := by
  induction es with
  | nil => rfl
  | cons a as ih =>
    simp only [groupWith, ih, List.length_cons, Nat.mul_succ]
    omega

/-- Build the direction schedule with supplied comparison and direction equality. -/
def prepareWith (le same : Edge (Fin n) → Edge (Fin n) → Bool) (leFee sameFee : Nat) : Counted (Prepared n) :=
  let starts := List.finRange n
  let emitted := emitEdges starts starts
  let sorted := Cost.sort le leFee emitted.out
  let grouped := groupWith same sameFee sorted.out
  ⟨⟨starts, n * (n - 1) + 1, grouped.out⟩, 16 * n + 32 + emitted.steps + sorted.steps + grouped.steps⟩

theorem prepareWith_out (P : Input n) (le same : Edge (Fin n) → Edge (Fin n) → Bool) (leFee sameFee : Nat)
    (hLe : ∀ a b, le a b = Directions.edgeLEBool P a b)
    (hSame : ∀ a b, same a b = true ↔ Directions.direction P a = Directions.direction P b) :
    (prepareWith le same leFee sameFee).out = (prepare P).out := by
  have hOrder : le = Directions.edgeLEBool P := funext fun a => funext fun b => hLe a b
  simp only [prepareWith, prepare, groupWith_out P same sameFee hSame, groupRun_out, Cost.sort_out, hOrder]

theorem prepareWith_steps (le same : Edge (Fin n) → Edge (Fin n) → Bool) (leFee sameFee b : Nat)
    (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    (prepareWith le same leFee sameFee).steps ≤ (4 * leFee + sameFee + 472) * ((n + 1)^2 * b) := by
  let starts := List.finRange n
  let emitted := emitEdges starts starts
  let sorted := Cost.sort le leFee emitted.out
  let m := emitted.out.length
  let cap := (n + 1)^2 * b
  have hemit : emitted.steps ≤ (16 * n + 20) * n + 4 := by
    simpa only [emitted, starts, List.length_finRange] using emitEdges_steps starts starts
  have hm : m ≤ n * n := by
    simp only [m, emitted, starts, emit_allEdges, Directions.length_allEdges]
    exact Nat.mul_le_mul_left n (by omega)
  have hn : n ≤ 2 ^ b := by omega
  have hmlog : m.log2 + 2 ≤ 4 * b := by
    by_cases hz : m = 0
    · simp [hz]; omega
    · have hp : m ≤ 2 ^ (b * 2) := by
        rw [Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
        exact hm.trans (Nat.mul_le_mul hn hn)
      have ht : m < 2 ^ (b * 2 + 1) := hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hh := (Nat.log2_lt hz).mpr ht
      omega
  have hSquare : n * n ≤ (n + 1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  have hk : max 1 m ≤ (n + 1)^2 := Nat.max_le.mpr ⟨Nat.pow_pos (by omega), hm.trans hSquare⟩
  have hCap : (n + 1)^2 ≤ cap := Nat.le_mul_of_pos_right _ hb
  have hsort : sorted.steps ≤ (4 * leFee + 384) * cap := by
    have h := Cost.sort_steps_log le leFee emitted.out
    refine h.trans ?_
    calc
      _ ≤ ((leFee + 96) * (4 * b)) * (n + 1)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hmlog) hk
      _ = _ := by dsimp only [cap]; ring
  have hlen : sorted.out.length ≤ cap := by
    simpa only [sorted, Cost.sort_out, List.length_mergeSort] using (hm.trans hSquare).trans hCap
  have hgroup := Nat.mul_le_mul_left (sameFee + 24) hlen
  have hrest : 16 * n + 36 + emitted.steps ≤ 64 * cap := by
    refine (show 16 * n + 36 + emitted.steps ≤ 64 * (n + 1)^2 from ?_).trans (Nat.mul_le_mul_left _ hCap)
    calc
      _ ≤ 16 * n + 36 + ((16 * n + 20) * n + 4) := Nat.add_le_add_left hemit _
      _ ≤ _ := by nlinarith
  change 16 * n + 32 + emitted.steps + sorted.steps + (groupWith same sameFee sorted.out).steps ≤
    (4 * leFee + sameFee + 472) * cap
  rw [groupWith_steps]
  simp only [Nat.add_mul] at hsort hgroup ⊢
  omega

end ConvexLean.ScheduleCost
