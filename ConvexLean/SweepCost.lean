import ConvexLean.Cost
import ConvexLean.Witness

/-! Counted scans of one shared schedule. The machine uses a mutable slot
array and an append-only record pool. Their Lean counterparts are value
arrays with the same reads and writes. Reserving the entire pool is charged
once per start. A relocation is unnecessary within the stated capacity. -/

namespace ConvexLean.SweepCost

open Cost (Counted)
open Scan (Edge)
open Witness (State Slot Record)

variable {n : Nat}

/-- Number of edge visits in one scan of the shared schedule. -/
def edgeCount (bs : List (List (Edge (Fin n)))) : Nat :=
  (bs.map List.length).sum

theorem edgeCount_eq_flatten_length (bs : List (List (Edge (Fin n)))) :
    edgeCount bs = bs.flatten.length := by
  rw [List.length_flatten]
  rfl

theorem length_le_edgeCount (bs : List (List (Edge (Fin n)))) (hne : [] ∉ bs) :
    bs.length ≤ edgeCount bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have htail : [] ∉ bs := fun h => hne (List.mem_cons_of_mem _ h)
    have hb : 1 ≤ b.length := by
      cases b with
      | nil => exact False.elim (hne (List.mem_cons_self ..))
      | cons e es => simp
    have hrest := ih htail
    change bs.length + 1 ≤ b.length + edgeCount bs
    omega

private def relaxRun (g : Nat) (e : Edge (Fin n)) (s : State n) : Counted (State n) :=
  match s.get e.1 with
  | none => ⟨s, 12⟩
  | some src =>
    match s.get e.2 with
    | none => ⟨Witness.append s g e src, 48⟩
    | some dst =>
      if src.length + 1 ≤ dst.length then ⟨s, 24⟩ else ⟨Witness.append s g e src, 48⟩

@[simp] private theorem relaxRun_out (g : Nat) (e : Edge (Fin n)) (s : State n) :
    (relaxRun g e s).out = Witness.relax g e s := by
  cases hs : s.get e.1 with
  | none => simp [relaxRun, Witness.relax, hs]
  | some src =>
    cases hd : s.get e.2 with
    | none => simp [relaxRun, Witness.relax, hs, hd]
    | some dst =>
      by_cases h : src.length + 1 ≤ dst.length <;> simp [relaxRun, Witness.relax, hs, hd, h]

private theorem relaxRun_steps (g : Nat) (e : Edge (Fin n)) (s : State n) :
    (relaxRun g e s).steps ≤ 48 := by
  unfold relaxRun
  split
  · change 12 ≤ 48
    decide
  · split
    · exact Nat.le_refl _
    · split
      · change 24 ≤ 48
        decide
      · exact Nat.le_refl _

private def blockRun (g : Nat) (s : State n) : List (Edge (Fin n)) → Counted (State n)
  | [] => ⟨s, 4⟩
  | e :: es =>
    let suffix := blockRun g s es
    let step := relaxRun g e suffix.out
    ⟨step.out, suffix.steps + step.steps + 8⟩

@[simp] private theorem blockRun_out (g : Nat) (s : State n) (es : List (Edge (Fin n))) :
    (blockRun g s es).out = Witness.block g s es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (relaxRun g e (blockRun g s es).out).out = Witness.relax g e (Witness.block g s es)
    rw [relaxRun_out, ih]

private theorem blockRun_steps (g : Nat) (s : State n) (es : List (Edge (Fin n))) :
    (blockRun g s es).steps ≤ 56 * es.length + 4 := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have h := relaxRun_steps g e (blockRun g s es).out
    simp only [blockRun, List.length_cons]
    omega

private def sweepRun (g : Nat) (s : State n) :
    List (List (Edge (Fin n))) → Counted (State n)
  | [] => ⟨s, 4⟩
  | b :: bs =>
    let block := blockRun (g + 1) s b
    let rest := sweepRun (g + 1) block.out bs
    ⟨rest.out, block.steps + rest.steps + 12⟩

@[simp] private theorem sweepRun_out (g : Nat) (s : State n) (bs : List (List (Edge (Fin n)))) :
    (sweepRun g s bs).out = (Witness.sweep (g, s) bs).2 := by
  induction bs generalizing g s with
  | nil => rfl
  | cons b bs ih =>
    simp only [sweepRun, blockRun_out, ih]
    rfl

private theorem sweepRun_steps (g : Nat) (s : State n) (bs : List (List (Edge (Fin n)))) :
    (sweepRun g s bs).steps ≤ 56 * edgeCount bs + 16 * bs.length + 4 := by
  induction bs generalizing g s with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have hb := blockRun_steps (g + 1) s b
    have hs := ih (g + 1) (blockRun (g + 1) s b).out
    change (sweepRun g s (b :: bs)).steps ≤ 56 * (b.length + edgeCount bs) + 16 * (bs.length + 1) + 4
    simp only [sweepRun]
    omega

/-- Scan from one start with a preallocated record pool. The initial charge
    pays to reserve the pool and initialize the vertex table. -/
def run (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n)))) : Counted (State n) :=
  let result := sweepRun 0 (Witness.initial p capacity) bs
  ⟨result.out, 4 * n + 8 * capacity + 16 + result.steps⟩

theorem run_out (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n)))) :
    (run p capacity bs).out = Witness.run p capacity bs := by
  simp [run, Witness.run]

theorem run_steps (p : Fin n) (bs : List (List (Edge (Fin n)))) :
    (run p (edgeCount bs + 1) bs).steps ≤
      4 * n + 64 * edgeCount bs + 16 * bs.length + 28 := by
  have h := sweepRun_steps 0 (Witness.initial p (edgeCount bs + 1)) bs
  simp only [run]
  omega

/-- The state supplied to each potential append within a block has a free
    slot in the reserved pool. -/
def blockFits (capacity group : Nat) (s : State n) : List (Edge (Fin n)) → Prop
  | [] => s.pool.size ≤ capacity
  | _ :: es => blockFits capacity group s es ∧ (Witness.block group s es).pool.size < capacity

private theorem blockFits_of_room (capacity group : Nat) (s : State n)
    (es : List (Edge (Fin n))) (hroom : s.pool.size + es.length ≤ capacity) :
    blockFits capacity group s es := by
  induction es with
  | nil => simpa [blockFits] using hroom
  | cons e es ih =>
    have hpool := Witness.pool_block_le group s es
    simp only [List.length_cons] at hroom
    exact ⟨ih (by omega), by omega⟩

def scheduleFits (capacity group : Nat) (s : State n) : List (List (Edge (Fin n))) → Prop
  | [] => s.pool.size ≤ capacity
  | b :: bs =>
    blockFits capacity (group + 1) s b ∧
      scheduleFits capacity (group + 1) (Witness.block (group + 1) s b) bs

private theorem scheduleFits_of_room (capacity group : Nat) (s : State n)
    (bs : List (List (Edge (Fin n)))) (hroom : s.pool.size + edgeCount bs ≤ capacity) :
    scheduleFits capacity group s bs := by
  induction bs generalizing group s with
  | nil => simpa [scheduleFits, edgeCount] using hroom
  | cons b bs ih =>
    have hp := Witness.pool_block_le (group + 1) s b
    change s.pool.size + (b.length + edgeCount bs) ≤ capacity at hroom
    exact ⟨blockFits_of_room capacity (group + 1) s b (by omega), ih _ _ (by omega)⟩

theorem run_reserved_pool_fits (p : Fin n) (bs : List (List (Edge (Fin n)))) :
    scheduleFits (edgeCount bs + 1) 0 (Witness.initial p (edgeCount bs + 1)) bs := by
  apply scheduleFits_of_room
  simp [Witness.initial, Nat.add_comm]

private def recoverRun (pool : Array (Record n)) :
    Nat → Nat → List (Edge (Fin n)) → Counted (Option (List (Edge (Fin n))))
  | 0, _, _ => ⟨none, 4⟩
  | fuel + 1, id, acc =>
    match pool[id]? with
    | none => ⟨none, 12⟩
    | some record =>
      match record.parent with
      | none => ⟨some acc, 16⟩
      | some (prev, u) =>
        let rest := recoverRun pool fuel prev ((u, record.vertex) :: acc)
        ⟨rest.out, rest.steps + 24⟩

@[simp] private theorem recoverRun_out (pool : Array (Record n)) (fuel id : Nat)
    (acc : List (Edge (Fin n))) :
    (recoverRun pool fuel id acc).out = Witness.recover pool fuel id acc := by
  induction fuel generalizing id acc with
  | zero => rfl
  | succ fuel ih =>
    cases h : pool[id]? with
    | none => simp [recoverRun, Witness.recover, h]
    | some record =>
      cases hp : record.parent with
      | none => simp [recoverRun, Witness.recover, h, hp]
      | some parent => cases parent; simp [recoverRun, Witness.recover, h, hp, ih]

private theorem recoverRun_steps (pool : Array (Record n)) (fuel id : Nat)
    (acc : List (Edge (Fin n))) : (recoverRun pool fuel id acc).steps ≤ 24 * fuel + 4 := by
  induction fuel generalizing id acc with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    cases h : pool[id]? with
    | none => simp only [recoverRun, h]; omega
    | some record =>
      cases hp : record.parent with
      | none => simp only [recoverRun, h, hp]; omega
      | some parent =>
        obtain ⟨prev, u⟩ := parent
        have hi := ih prev ((u, record.vertex) :: acc)
        simp only [recoverRun, h, hp]
        omega

/-- Recover the witness at one vertex, charging each follow of a parent
    pointer and the edge cell it emits. -/
def pathRun (s : State n) (v : Fin n) : Counted (Option (List (Edge (Fin n)))) :=
  match s.get v with
  | none => ⟨none, 8⟩
  | some slot =>
    let path := recoverRun s.pool (slot.length + 1) slot.id []
    ⟨path.out, path.steps + 12⟩

theorem pathRun_out (s : State n) (v : Fin n) : (pathRun s v).out = s.path v := by
  cases hs : s.get v <;> simp [pathRun, Witness.State.path, hs]

theorem pathRun_steps (s : State n) (v : Fin n) (budget : Nat)
    (h : ∀ slot, s.get v = some slot → slot.length ≤ budget) :
    (pathRun s v).steps ≤ 24 * (budget + 1) + 16 := by
  cases hs : s.get v with
  | none => simp only [pathRun, hs]; omega
  | some slot =>
    have hlen := h slot hs
    have hstep := recoverRun_steps s.pool (slot.length + 1) slot.id []
    simp only [pathRun, hs]
    omega

structure Selection (n : Nat) where
  start : Fin n
  length : Nat
  path : Option (List (Edge (Fin n)))

/-- A score of two denotes that no return with at least three edges has been
    selected. A successful update always stores a strictly larger score. -/
def selectionScore (best : Option (Selection n)) : Nat :=
  match best with
  | none => 2
  | some chosen => max 2 chosen.length

def returnScore (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n)))) : Nat :=
  ((Witness.run p capacity bs).get p).elim 0 Slot.length

private def selectRun (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n))))
    (best : Option (Selection n)) : Counted (Option (Selection n)) :=
  let current := run p capacity bs
  match current.out.get p with
  | none => ⟨best, current.steps + 12⟩
  | some slot =>
    if selectionScore best < slot.length then
      let path := recoverRun current.out.pool (min (slot.length + 1) capacity) slot.id []
      ⟨some ⟨p, slot.length, path.out⟩, current.steps + path.steps + 24⟩
    else
      ⟨best, current.steps + 16⟩

private theorem selectionScore_ge_two (best : Option (Selection n)) : 2 ≤ selectionScore best := by
  cases best with
  | none => exact Nat.le_refl _
  | some chosen => exact Nat.le_max_left _ _

private theorem selectRun_score (p : Fin n) (capacity : Nat) (bs : List (List (Edge (Fin n))))
    (best : Option (Selection n)) :
    selectionScore (selectRun p capacity bs best).out =
      max (selectionScore best) (returnScore p capacity bs) := by
  cases hs : (Witness.run p capacity bs).get p with
  | none => simp [selectRun, run_out, returnScore, hs]
  | some slot =>
    by_cases h : selectionScore best < slot.length
    · have h2 := selectionScore_ge_two best
      simp only [selectRun, run_out, returnScore, hs, ite_eq_left h, Option.elim]
      change max 2 slot.length = max (selectionScore best) slot.length
      rw [Nat.max_eq_right (show 2 ≤ slot.length by omega), Nat.max_eq_right (Nat.le_of_lt h)]
    · simp [selectRun, run_out, returnScore, hs, h, Nat.max_eq_left (Nat.le_of_not_gt h)]

/-- Process the starts using one schedule, saving a path only when the
    selected score improves. Use a pool capacity of at least `edgeCount bs + 1`
    so that relaxations do not require a relocation. -/
def scanStarts (capacity : Nat) (bs : List (List (Edge (Fin n)))) :
    List (Fin n) → Option (Selection n) → Counted (Option (Selection n))
  | [], best => ⟨best, 4⟩
  | p :: ps, best =>
    let step := selectRun p capacity bs best
    let rest := scanStarts capacity bs ps step.out
    ⟨rest.out, step.steps + rest.steps + 8⟩

theorem scanStarts_score (capacity : Nat) (bs : List (List (Edge (Fin n)))) (starts : List (Fin n))
    (best : Option (Selection n)) :
    selectionScore (scanStarts capacity bs starts best).out =
      starts.foldl (fun score p => max score (returnScore p capacity bs)) (selectionScore best) := by
  induction starts generalizing best with
  | nil => rfl
  | cons p ps ih =>
    change selectionScore (scanStarts capacity bs ps (selectRun p capacity bs best).out).out =
      ps.foldl _ (max (selectionScore best) (returnScore p capacity bs))
    rw [ih, selectRun_score]

private theorem seed_le_fold (value : Fin n → Nat) (starts : List (Fin n)) (seed : Nat) :
    seed ≤ starts.foldl (fun score p => max score (value p)) seed := by
  induction starts generalizing seed with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.le_trans (Nat.le_max_left seed (value p)) (ih (max seed (value p)))

theorem returnScore_le_scanStarts (capacity : Nat) (bs : List (List (Edge (Fin n))))
    (starts : List (Fin n)) (best : Option (Selection n)) (p : Fin n) (hp : p ∈ starts) :
    returnScore p capacity bs ≤ selectionScore (scanStarts capacity bs starts best).out := by
  rw [scanStarts_score]
  generalize selectionScore best = seed
  induction starts generalizing seed with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with he | hq
    · subst q
      exact Nat.le_trans (Nat.le_max_right seed (returnScore p capacity bs))
        (seed_le_fold (fun v => returnScore v capacity bs) qs _)
    · exact ih hq _

/-- A saved selection contains a return score and the corresponding recovered
    path from one of the independent scans. -/
def Selection.fromRun (chosen : Selection n) (capacity : Nat)
    (bs : List (List (Edge (Fin n)))) : Prop :=
  2 < chosen.length ∧
    chosen.length = returnScore chosen.start capacity bs ∧
    chosen.path = (Witness.run chosen.start capacity bs).path chosen.start

private theorem selectRun_fromRun (p : Fin n) (bs : List (List (Edge (Fin n))))
    (hSafe : ∀ b ∈ bs, Scan.Safe b) (best : Option (Selection n)) (chosen : Selection n)
    (h : (selectRun p (edgeCount bs + 1) bs best).out = some chosen) :
    best = some chosen ∨ chosen.start = p ∧ chosen.fromRun (edgeCount bs + 1) bs := by
  let capacity := edgeCount bs + 1
  change (selectRun p capacity bs best).out = some chosen at h
  cases hs : (Witness.run p capacity bs).get p with
  | none =>
    left
    simpa only [selectRun, run_out, hs] using h
  | some slot =>
    by_cases hi : selectionScore best < slot.length
    · have hlen : slot.length ≤ edgeCount bs :=
        Witness.run_slot_length_le p capacity bs hSafe p slot hs
      have hfuel : min (slot.length + 1) capacity = slot.length + 1 :=
        Nat.min_eq_left (Nat.add_le_add_right hlen 1)
      simp only [selectRun, run_out, hs, ite_eq_left hi, hfuel, recoverRun_out,
        Option.some.injEq] at h
      subst chosen
      right
      refine ⟨rfl, ?_, ?_, ?_⟩
      · exact Nat.lt_of_le_of_lt (selectionScore_ge_two best) hi
      · change slot.length = returnScore p capacity bs
        simp [returnScore, hs]
      · change _ = (Witness.run p capacity bs).path p
        simp [Witness.State.path, hs]
    · left
      simpa only [selectRun, run_out, hs, ite_eq_right hi] using h

theorem scanStarts_fromRun (bs : List (List (Edge (Fin n)))) (hSafe : ∀ b ∈ bs, Scan.Safe b)
    (starts : List (Fin n)) (best : Option (Selection n)) (chosen : Selection n)
    (h : (scanStarts (edgeCount bs + 1) bs starts best).out = some chosen) :
    best = some chosen ∨ chosen.start ∈ starts ∧ chosen.fromRun (edgeCount bs + 1) bs := by
  induction starts generalizing best with
  | nil => exact Or.inl h
  | cons p ps ih =>
    change (scanStarts (edgeCount bs + 1) bs ps (selectRun p (edgeCount bs + 1) bs best).out).out =
      some chosen at h
    rcases ih _ h with hstep | ⟨hmem, hrun⟩
    · rcases selectRun_fromRun p bs hSafe best chosen hstep with hbest | ⟨hp, hrun⟩
      · exact Or.inl hbest
      · exact Or.inr ⟨List.mem_cons.mpr (Or.inl hp), hrun⟩
    · exact Or.inr ⟨List.mem_cons.mpr (Or.inr hmem), hrun⟩

private theorem selectRun_steps (p : Fin n) (bs : List (List (Edge (Fin n))))
    (best : Option (Selection n)) :
    (selectRun p (edgeCount bs + 1) bs best).steps ≤
      4 * n + 88 * edgeCount bs + 16 * bs.length + 80 := by
  let capacity := edgeCount bs + 1
  have hrun := run_steps p bs
  change (run p capacity bs).steps ≤ _ at hrun
  change (selectRun p capacity bs best).steps ≤ _
  cases hs : (run p capacity bs).out.get p with
  | none =>
    simp only [selectRun, hs]
    omega
  | some slot =>
    by_cases h : selectionScore best < slot.length
    · have hr := recoverRun_steps (run p capacity bs).out.pool (min (slot.length + 1) capacity) slot.id []
      have hfuel : min (slot.length + 1) capacity ≤ edgeCount bs + 1 := Nat.min_le_right ..
      simp only [selectRun, hs, ite_eq_left h]
      omega
    · simp only [selectRun, hs, ite_eq_right h]
      omega

theorem scanStarts_steps (bs : List (List (Edge (Fin n)))) (starts : List (Fin n))
    (best : Option (Selection n)) :
    (scanStarts (edgeCount bs + 1) bs starts best).steps ≤
      (4 * n + 88 * edgeCount bs + 16 * bs.length + 88) * starts.length + 4 := by
  induction starts generalizing best with
  | nil => simp [scanStarts]
  | cons p ps ih =>
    have hstep := selectRun_steps p bs best
    have hrest := ih (selectRun p (edgeCount bs + 1) bs best).out
    simp only [scanStarts, List.length_cons, Nat.mul_succ]
    omega

theorem scanStarts_steps_cubic (bs : List (List (Edge (Fin n)))) (starts : List (Fin n))
    (best : Option (Selection n)) (hstart : starts.length ≤ n)
    (hedges : edgeCount bs ≤ n * n) (hblocks : bs.length ≤ edgeCount bs) :
    (scanStarts (edgeCount bs + 1) bs starts best).steps ≤ 228 * (n + 1) ^ 3 := by
  have hcoeff : 4 * n + 88 * edgeCount bs + 16 * bs.length + 88 ≤ 224 * (n + 1) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
    omega
  have hn : starts.length ≤ n + 1 := by omega
  have hpos : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (by omega)
  calc
    _ ≤ (4 * n + 88 * edgeCount bs + 16 * bs.length + 88) * starts.length + 4 :=
      scanStarts_steps bs starts best
    _ ≤ (224 * (n + 1) ^ 2) * (n + 1) + 4 :=
      Nat.add_le_add_right (Nat.mul_le_mul hcoeff hn) 4
    _ = 224 * (n + 1) ^ 3 + 4 := by
      rw [Nat.mul_assoc, ← Nat.pow_succ]
    _ ≤ 228 * (n + 1) ^ 3 := by omega

end ConvexLean.SweepCost
