import ConvexLean.PackedDiagonal
import ConvexLean.PackedTransitions

/-! A simulation of a supplied two-copy event list by packed real registers.
The event schedule and walk-count bounds are premises at this layer. -/

noncomputable section

namespace ConvexLean.PackedCounts

variable {V : Type} [DecidableEq V]

inductive Event (V : Type)
  | inject (mark : Nat) (v : V)
  | edges (copy : Bool) (block : List (Scan.Edge V))
  | read (mark : Nat) (v : V)

structure CountState (V : Type) where
  table : CountTable V
  returned : Counts

structure RealState (V : Type) where
  table : V → ℝ
  total : ℝ

def injectCount (src : CountTable V) (mark : Nat) (p : V) : CountTable V :=
  fun v => if v = p then
    fun i length => src v i length + if i = mark ∧ length = 0 then 1 else 0
  else src v

theorem encode_inject (base marks top mark : Nat) (src : CountTable V) (p v : V)
    (hm : mark < marks) :
    encodeTable base marks top (injectCount src mark p) v =
      if v = p then encodeTable base marks top src v + (base ^ (top + 1)) ^ mark
      else encodeTable base marks top src v := by
  by_cases hv : v = p
  · simp only [encodeTable, injectCount, ite_eq_left hv, pack_add]
    congr 1
    have he (i : Nat) :
        pack base (fun length => if i = mark ∧ length = 0 then 1 else 0) (top + 1) =
          if i = mark then 1 else 0 := by
      by_cases hi : i = mark
      · simpa [hi] using pack_single base (top + 1) 0 1 (by omega)
      · simp [hi, pack_eq_sum]
    simp_rw [he]
    exact pack_single _ _ _ _ hm |>.trans (Nat.mul_one _)
  · simp [encodeTable, injectCount, hv]

def coefficientStep (event : Event V) (state : CountState V) : CountState V :=
  match event with
  | .inject mark v => { state with table := injectCount state.table mark v }
  | .edges _ block => { state with table := countBlock state.table block }
  | .read mark v => { state with returned := readColumn mark state.returned (state.table v) }

def realStep (base radix : ℝ) (marks : Nat) (event : Event V) (state : RealState V) : RealState V :=
  match event with
  | .inject mark p =>
    { state with table := fun v => if v = p then state.table v + radix ^ mark else state.table v }
  | .edges _ block => { state with table := packedBlock base state.table block }
  | .read mark v => { state with total := state.total + radix ^ (marks - 1 - mark) * state.table v }

def encodeState (base marks top : Nat) (state : CountState V) : RealState V :=
  ⟨fun v => encodeTable base marks top state.table v,
    packedAccumulator base marks (top + 1) state.returned⟩

def Ready (marks top : Nat) (event : Event V) (state : CountState V) : Prop :=
  match event with
  | .inject mark _ | .read mark _ => mark < marks
  | .edges _ _ => ∀ v i, i < marks → state.table v i top = 0

theorem realStep_spec (base marks top : Nat) (event : Event V) (state : CountState V)
    (h : Ready marks top event state) :
    realStep base (base ^ (top + 1)) marks event (encodeState base marks top state) =
      encodeState base marks top (coefficientStep event state) := by
  cases event with
  | inject mark p =>
    simp only [realStep, coefficientStep, encodeState]
    congr 1
    funext v
    change (if v = p then (encodeTable base marks top state.table v : ℝ) +
        ((base : ℝ) ^ (top + 1)) ^ mark else (encodeTable base marks top state.table v : ℝ)) = _
    rw [encode_inject base marks top mark state.table p v h]
    by_cases hv : v = p <;> simp [hv]
  | edges copy block =>
    simp only [realStep, coefficientStep, encodeState]
    congr 1
    funext v
    exact field_block_spec base marks top state.table block h v
  | read mark v =>
    simp only [realStep, coefficientStep, encodeState]
    congr 1
    rw [packedAccumulator_read base marks (top + 1) mark state.returned (state.table v) h]
    push_cast <;> rfl

def ReadyRun (marks top : Nat) : List (Event V) → CountState V → Prop
  | [], _ => True
  | e :: es, state => Ready marks top e state ∧ ReadyRun marks top es (coefficientStep e state)

theorem readyRun_of_prefix (marks top : Nat) (events : List (Event V)) (state : CountState V)
    (h : ∀ pre e post, events = pre ++ e :: post → Ready marks top e
      (pre.foldl (fun s f => coefficientStep f s) state)) :
    ReadyRun marks top events state := by
  induction events generalizing state with
  | nil => trivial
  | cons e es ih =>
    refine ⟨h [] e es rfl, ih (coefficientStep e state) ?_⟩
    intro pre f post he
    exact h (e :: pre) f post (congrArg (List.cons e) he)

theorem realRun_spec (base marks top : Nat) (events : List (Event V)) (state : CountState V)
    (h : ReadyRun marks top events state) :
    events.foldl (fun s e => realStep base (base ^ (top + 1)) marks e s)
        (encodeState base marks top state) =
      encodeState base marks top (events.foldl (fun s e => coefficientStep e s) state) := by
  induction events generalizing state with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [realStep_spec base marks top e state h.1]
    exact ih _ h.2

def zeroCount (V : Type) : CountState V := ⟨fun _ _ _ => 0, fun _ _ _ => 0⟩

def zeroReal (V : Type) : RealState V := ⟨fun _ => 0, 0⟩

theorem encode_zeroCount (base marks top : Nat) :
    encodeState base marks top (zeroCount V) = zeroReal V := by
  simp [encodeState, zeroCount, zeroReal, encodeTable, packedAccumulator, blockCount, pack_eq_sum]

def coefficientRun (events : List (Event V)) : CountState V :=
  events.foldl (fun s e => coefficientStep e s) (zeroCount V)

/-- Run supplied events and isolate the diagonal using only field operations
    on packed registers. The size of one base digit is `bits` bits. -/
def realBatchDecode (bits marks top : Nat) (events : List (Event V)) : ℝ :=
  let base : ℝ := 2 ^ bits
  let radix := base ^ (top + 1)
  let state := events.foldl (fun s e => realStep base radix marks e s) (zeroReal V)
  fieldMiddle (bits * (top + 1) * (2 * marks - 1)) state.total
    (radix ^ marks) (radix ^ (marks - 1))

theorem realBatchDecode_spec (bits marks top : Nat) (events : List (Event V))
    (hm : 0 < marks) (hready : ReadyRun marks top events (zeroCount V))
    (hfit : DigitsFit (2 ^ bits) marks (top + 1) (coefficientRun events).returned) :
    realBatchDecode bits marks top events =
      (pack (2 ^ bits) (diagonalCount marks (coefficientRun events).returned) (top + 1) : Nat) := by
  have hsim := realRun_spec (2 ^ bits) marks top events (zeroCount V) hready
  rw [encode_zeroCount] at hsim
  push_cast at hsim
  dsimp only [realBatchDecode]
  rw [hsim]
  have he := fieldMiddle_diagonal bits marks (top + 1) (coefficientRun events).returned hm hfit
  push_cast at he
  exact he

theorem realBatchDecode_threshold (bits marks top length : Nat) (events : List (Event V))
    (hm : 0 < marks) (hl : length ≤ top + 1)
    (hready : ReadyRun marks top events (zeroCount V))
    (hfit : DigitsFit (2 ^ bits) marks (top + 1) (coefficientRun events).returned) :
    ((2 : ℝ) ^ bits) ^ length ≤ realBatchDecode bits marks top events ↔
      ∃ k, length ≤ k ∧ k < top + 1 ∧ 0 < diagonalCount marks (coefficientRun events).returned k := by
  rw [realBatchDecode_spec bits marks top events hm hready hfit]
  have hdiag (i : Nat) (hi : i < top + 1) :
      diagonalCount marks (coefficientRun events).returned i < 2 ^ bits := by
    rw [← blockCount_center]
    exact hfit (marks - 1) (by omega) i hi
  norm_cast
  exact pack_threshold_iff (2 ^ bits) (top + 1) length
    (diagonalCount marks (coefficientRun events).returned) (Nat.pow_pos (by decide)) hdiag hl

end ConvexLean.PackedCounts
