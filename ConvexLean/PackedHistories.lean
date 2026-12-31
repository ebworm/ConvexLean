import ConvexLean.MarkedBatch
import ConvexLean.HistoryBound

/-! Enumeration semantics for the coefficient recurrence. These proof
objects record each walk and its angular-copy tags. -/

namespace ConvexLean.PackedCounts

open Scan (Edge Path Selected)

variable {V : Type} [DecidableEq V]

abbrev History (V : Type) := List (Bool × Edge V)
abbrev HistoryTable (V : Type) := V → Nat → Nat → List (History V)

structure HistoryState (V : Type) where
  table : HistoryTable V
  returned : Nat → Nat → Nat → List (History V)

def historyLengths (table : HistoryTable V) : CountTable V :=
  fun v i length => (table v i length).length

def HistoryState.counts (s : HistoryState V) : CountState V :=
  ⟨historyLengths s.table, fun i j length => (s.returned i j length).length⟩

def historyExtension (copy : Bool) (src : HistoryTable V) (e : Edge V)
    (v : V) (i length : Nat) : List (History V) :=
  if v = e.2 ∧ length ≠ 0 then (src e.1 i (length - 1)).map (fun h => h ++ [(copy, e)])
  else []

def historyRelax (copy : Bool) (src dst : HistoryTable V) (e : Edge V) : HistoryTable V :=
  fun v i length => dst v i length ++ historyExtension copy src e v i length

def historyBlock (copy : Bool) (src : HistoryTable V) : List (Edge V) → HistoryTable V
  | [] => src
  | e :: es => historyRelax copy src (historyBlock copy src es) e

def historyInject (src : HistoryTable V) (mark : Nat) (p : V) : HistoryTable V :=
  fun v i length => src v i length ++ (if v = p ∧ i = mark ∧ length = 0 then [[]] else [])

def historyRead (mark : Nat) (old : Nat → Nat → Nat → List (History V))
    (column : Nat → Nat → List (History V)) : Nat → Nat → Nat → List (History V) :=
  fun i k length => old i k length ++ if k = mark then column i length else []

def historyStep (event : Event V) (s : HistoryState V) : HistoryState V :=
  match event with
  | .inject i v => { s with table := historyInject s.table i v }
  | .edges copy es => { s with table := historyBlock copy s.table es }
  | .read j v => { s with returned := historyRead j s.returned (s.table v) }

def zeroHistory (V : Type) : HistoryState V := ⟨fun _ _ _ => [], fun _ _ _ => []⟩

def historyRun (events : List (Event V)) : HistoryState V :=
  events.foldl (fun s e => historyStep e s) (zeroHistory V)

theorem historyLengths_relax (copy : Bool) (src dst : HistoryTable V) (e : Edge V) :
    historyLengths (historyRelax copy src dst e) =
      countRelax (historyLengths src) (historyLengths dst) e := by
  funext v i length
  by_cases hv : v = e.2 <;> by_cases hlen : length = 0 <;>
    simp [historyLengths, historyRelax, historyExtension, countRelax, hv, hlen]

theorem historyLengths_block (copy : Bool) (src : HistoryTable V) (es : List (Edge V)) :
    historyLengths (historyBlock copy src es) = countBlock (historyLengths src) es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [historyBlock, historyLengths_relax, ih, countBlock]

theorem historyStep_counts (event : Event V) (s : HistoryState V) :
    (historyStep event s).counts = coefficientStep event s.counts := by
  cases event with
  | inject mark p =>
    simp only [historyStep, coefficientStep, HistoryState.counts]
    congr 1
    funext v i length
    by_cases hv : v = p <;> by_cases hi : i = mark <;> by_cases hl : length = 0 <;>
      simp [historyLengths, historyInject, injectCount, hv, hi, hl]
  | edges copy es =>
    simp only [historyStep, coefficientStep, HistoryState.counts, historyLengths_block]
  | read mark v =>
    simp only [historyStep, coefficientStep, HistoryState.counts]
    congr 1
    funext i k length
    by_cases h : k = mark <;> simp [historyRead, readColumn, historyLengths, h]

private theorem historyFold_counts (events : List (Event V)) (s : HistoryState V) :
    (events.foldl (fun s e => historyStep e s) s).counts =
      events.foldl (fun s e => coefficientStep e s) s.counts := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih, historyStep_counts]

theorem historyRun_counts (events : List (Event V)) :
    (historyRun events).counts = coefficientRun events :=
  historyFold_counts events (zeroHistory V)

theorem mem_historyExtension (copy : Bool) (src : HistoryTable V) (e : Edge V)
    (v : V) (i length : Nat) (trace : History V) :
    trace ∈ historyExtension copy src e v i length ↔
      v = e.2 ∧ length ≠ 0 ∧ ∃ prev ∈ src e.1 i (length - 1), prev ++ [(copy, e)] = trace := by
  by_cases hv : v = e.2 <;> by_cases hl : length = 0 <;> simp [historyExtension, hv, hl]

theorem historyBlock_out (copy : Bool) (src : HistoryTable V) (es : List (Edge V))
    (v : V) (i length : Nat) :
    historyBlock copy src es v i length =
      src v i length ++ es.reverse.flatMap (fun e => historyExtension copy src e v i length) := by
  induction es with
  | nil => simp [historyBlock]
  | cons e es ih =>
    simp [historyBlock, historyRelax, ih, List.flatMap_append, List.append_assoc]

end ConvexLean.PackedCounts
