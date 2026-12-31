import ConvexLean.OrdinaryAgendaProbe
import ConvexLean.OrdinaryPairTable
import ConvexLean.PoolIntervals

/-! Emit and order window events using the original vertex indices of each
    endpoint slope. The gap fraction is interpreted as a real mark at the handoff. -/
namespace ConvexLean.OrdinaryWordAgenda

noncomputable section

open Cost (Counted)
open GeometricWordSize
open ChainReplacement (Edge)
open ShortWordBridge (PreparedRank originEdge)
open StartWindows (Mark RoundChoice WindowSelector)
open IntervalEndpoints (IndexedInterval Endpoint endpointKey)
open IntervalPass (Change Checkpoint)
open Prod.Lex

variable {m n : ℕ}

structure Event (m n : ℕ) where
  point : Fin n
  edge : Endpoints n
  change : Change m

def Event.decode (d : Coordinates n) (tag : Bool) (e : Event m n) : Endpoint m n :=
  ⟨e.point, OrdinaryPairTable.decode d tag e.edge, e.change⟩

private def events {Q : Input n} (R : RankInput.Ranked Q) : List (IndexedInterval m n) → Counted (List (Event m n))
  | [] => ⟨[], 4⟩
  | i :: rest =>
    let tail := events R rest
    ⟨⟨i.point, (R.origin i.low.1, R.origin i.low.2), .opening i.occurrence⟩ ::
      ⟨i.point, (R.origin i.high.1, R.origin i.high.2), .closing i.occurrence⟩ :: tail.out, tail.steps + 16⟩

private theorem events_ref {P : Input n} (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag : Bool) (is : List (IndexedInterval m n)) :
    let Q := StartWindows.inRun R.input tag
    let ref := IntervalEndpoints.endpoints (is.map (IndexedInterval.decode Q))
    (events R is).out.map (Event.decode d tag) = ref.out ∧ (events R is).steps = ref.steps := by
  have hs (e : Edge n) : OrdinaryPairTable.decode d tag (R.origin e.1, R.origin e.2) =
      Directions.edgeSlope (StartWindows.inRun R.input tag) e := ShortWordBridge.baseSlope_ranked P R d hd tag e
  induction is with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as ih =>
    simp only [events, Event.decode, List.map_cons, IntervalEndpoints.endpoints, IntervalEndpoints.Interval.opening,
      IntervalEndpoints.Interval.closing, IndexedInterval.decode, ih.1, ih.2, hs, true_and]

private def before (d : Coordinates n) (tag : Bool) (a b : Event m n) : Counted Bool :=
  let gt := compareRun d (.markedSlope tag none b.edge) (.markedSlope tag none a.edge)
  ⟨decide (a.point < b.point) || (a.point == b.point && !gt.out), gt.steps + 16⟩

private theorem before_steps (d : Coordinates n) (tag : Bool) (a b : Event m n) : (before d tag a b).steps ≤ 1179656 :=
  Nat.add_le_add_right (compareRun_steps d (.markedSlope tag none b.edge) (.markedSlope tag none a.edge)) 16

private theorem before_ref (d : Coordinates n) (tag : Bool) (a b : Event m n) :
    (before d tag a b).out = decide (endpointKey (a.decode d tag) ≤ endpointKey (b.decode d tag)) := by
  let gt := (compareRun d (.markedSlope tag none b.edge) (.markedSlope tag none a.edge)).out
  have h : gt = true ↔ OrdinaryPairTable.decode d tag b.edge < OrdinaryPairTable.decode d tag a.edge :=
    compareRun_spec d _ _
  have hGT : (!gt) = true ↔ OrdinaryPairTable.decode d tag a.edge ≤ OrdinaryPairTable.decode d tag b.edge := by
    rw [← not_lt, ← h]
    cases gt <;> decide
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change (decide (a.point < b.point) || (a.point == b.point && !gt)) = true ↔
    toLex (a.point, OrdinaryPairTable.decode d tag a.edge) ≤ toLex (b.point, OrdinaryPairTable.decode d tag b.edge)
  rw [Prod.Lex.toLex_le_toLex]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hGT]

private def same (d : Coordinates n) (tag : Bool) (a b : Event m n) : Counted Bool :=
  let lt := compareRun d (.markedSlope tag none a.edge) (.markedSlope tag none b.edge)
  let gt := compareRun d (.markedSlope tag none b.edge) (.markedSlope tag none a.edge)
  ⟨a.point == b.point && (!lt.out && !gt.out), lt.steps + gt.steps + 16⟩

private theorem same_steps (d : Coordinates n) (tag : Bool) (a b : Event m n) : (same d tag a b).steps ≤ 2359296 := by
  have hL := compareRun_steps d (.markedSlope tag none a.edge) (.markedSlope tag none b.edge)
  have hR := compareRun_steps d (.markedSlope tag none b.edge) (.markedSlope tag none a.edge)
  simp only [same]
  omega

private theorem same_ref (d : Coordinates n) (tag : Bool) (a b : Event m n) :
    (same d tag a b).out = true ↔ endpointKey (a.decode d tag) = endpointKey (b.decode d tag) := by
  let lt := (compareRun d (.markedSlope tag none a.edge) (.markedSlope tag none b.edge)).out
  let gt := (compareRun d (.markedSlope tag none b.edge) (.markedSlope tag none a.edge)).out
  have hL : lt = true ↔ OrdinaryPairTable.decode d tag a.edge < OrdinaryPairTable.decode d tag b.edge :=
    compareRun_spec d _ _
  have hR : gt = true ↔ OrdinaryPairTable.decode d tag b.edge < OrdinaryPairTable.decode d tag a.edge :=
    compareRun_spec d _ _
  change (a.point == b.point && (!lt && !gt)) = true ↔ _
  have hEq : OrdinaryPairTable.decode d tag a.edge = OrdinaryPairTable.decode d tag b.edge ↔
      ¬ (lt = true) ∧ ¬ (gt = true) := by
    rw [hL, hR]
    exact ⟨fun he => ⟨by simp [he], by simp [he]⟩,
      fun h => le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1)⟩
  simp only [endpointKey, Event.decode, toLex_inj, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq, hEq]
  cases lt <;> cases gt <;> simp

private def groups (d : Coordinates n) (tag : Bool) (es : List (Event m n)) : Counted (List (List (Event m n))) :=
  StartWindows.sortedGroupsWith (fun a b => (before d tag a b).out) (fun a b => (same d tag a b).out)
    1179656 2359296 es

private theorem groups_ref (d : Coordinates n) (tag : Bool) (es : List (Event m n)) :
    let ref := StartWindows.sortedGroups endpointKey 24 (es.map (Event.decode d tag))
    (groups d tag es).out.map (List.map (Event.decode d tag)) = ref.out ∧
      (groups d tag es).steps ≤ 100000 * ref.steps :=
  StartWindows.sortedGroupsWith_ref (Event.decode d tag) endpointKey _ _ (before_ref d tag) (same_ref d tag)
    1179656 2359296 24 100000 (by decide) (by decide) (by decide) es

private def changes : List (Event m n) → Counted (List (Change m))
  | [] => ⟨[], 4⟩
  | e :: es => let tail := changes es; ⟨e.change :: tail.out, tail.steps + 12⟩

private theorem changes_spec (es : List (Event m n)) :
    (changes es).out = es.map Event.change ∧ (changes es).steps = 12 * es.length + 4 := by
  induction es with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih => simp only [changes, ih.1, ih.2, List.map_cons, List.length_cons, Nat.mul_succ, true_and]

private def checkpoint (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n))
    (es : List (Event m n)) : Counted (Checkpoint m (Mark n)) :=
  let edits := changes es
  match es with
  | [] => ⟨⟨edits.out, none⟩, edits.steps + 8⟩
  | e :: _ =>
    let next := OrdinaryAgendaProbe.gap d tag e.edge table
    ⟨⟨edits.out, next.out.map fun z => Mark.mk e.point z.value⟩, edits.steps + next.steps + 20⟩

private theorem checkpoint_eq {A : Type} {a b : Checkpoint m A}
    (hEdits : a.changes = b.changes) (hMark : a.mark = b.mark) : a = b := by
  cases a
  cases b
  cases hEdits
  cases hMark
  rfl

private theorem checkpoint_ref (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n))
    (es : List (Event m n)) :
    let ref := IntervalEndpoints.atGroup (table.map (OrdinaryPairTable.decode d tag)) (es.map (Event.decode d tag))
    (checkpoint d tag table es).out = ref.out ∧ (checkpoint d tag table es).steps ≤ 100000 * ref.steps := by
  cases es with
  | nil => exact ⟨rfl, by change 12 ≤ 100000 * 12; decide⟩
  | cons e es =>
    let sorted := table.map (OrdinaryPairTable.decode d tag)
    let realE := e.decode d tag
    let realEs := es.map (Event.decode d tag)
    let next := OrdinaryAgendaProbe.gap d tag e.edge table
    let ref := IntervalEndpoints.atGroup sorted (realE :: realEs)
    have h := changes_spec (e :: es)
    have hEdits := IntervalEndpoints.atGroup_changes sorted (realE :: realEs)
    have hMark := IntervalEndpoints.atGroup_mark sorted realE realEs
    have hRef := IntervalEndpoints.atGroup_steps_cons sorted realE realEs
    have hSize : (realE :: realEs).length = (e :: es).length := by simp [realEs]
    rw [hSize] at hRef
    obtain ⟨hOut, hSteps⟩ := OrdinaryAgendaProbe.gap_ref d tag e.edge table
    change next.out.map WordArithmetic.Fraction.value = (StartWindows.firstGap sorted realE.slope).out at hOut
    change (checkpoint d tag table (e :: es)).out = ref.out ∧ (checkpoint d tag table (e :: es)).steps ≤ 100000 * ref.steps
    constructor
    · apply checkpoint_eq
      · change (changes (e :: es)).out = ref.out.changes
        rw [h.1, hEdits]
        simp only [realE, realEs, Event.decode, List.map_cons, List.map_map, Function.comp_def]
      · change next.out.map (fun z => Mark.mk e.point z.value) = ref.out.mark
        rw [hMark, ← hOut]
        simp only [realE, Event.decode, Option.map_map, Function.comp_def]
    · change (changes (e :: es)).steps + next.steps + 20 ≤ 100000 * ref.steps
      change next.steps + 8 ≤ 100000 * (StartWindows.firstGap sorted realE.slope).steps at hSteps
      rw [h.2, show ref.steps = _ from hRef]
      simp only [Nat.mul_add]
      omega

private def checkpoints (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n)) :
    List (List (Event m n)) → Counted (List (Checkpoint m (Mark n)))
  | [] => ⟨[], 4⟩
  | es :: rest =>
    let current := checkpoint d tag table es
    let tail := checkpoints d tag table rest
    ⟨current.out :: tail.out, current.steps + tail.steps + 8⟩

private theorem checkpoints_ref (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n))
    (xs : List (List (Event m n))) :
    let ref := IntervalEndpoints.agendaFromGroups (table.map (OrdinaryPairTable.decode d tag))
      (xs.map (List.map (Event.decode d tag)))
    (checkpoints d tag table xs).out = ref.out ∧ (checkpoints d tag table xs).steps ≤ 100000 * ref.steps := by
  induction xs with
  | nil => exact ⟨rfl, by change 4 ≤ 100000 * 4; decide⟩
  | cons es rest ih =>
    obtain ⟨hOut, hSteps⟩ := checkpoint_ref d tag table es
    change _ ∧ _ at ih
    simp only [checkpoints, List.map_cons, IntervalEndpoints.agendaFromGroups, hOut, ih.1, true_and, Nat.mul_add]
    omega

def window (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag : Bool)
    (table : Array (Endpoints n)) : WindowSelector n :=
  fun _ _ pool =>
    let intervals := IntervalEndpoints.indexedPool pool
    let es := events R intervals.out
    let gs := groups d tag es.out
    let agenda := checkpoints d tag table gs.out
    let selected := IntervalPass.selectIntervals agenda.out
    ⟨selected.out, intervals.steps + es.steps + gs.steps + agenda.steps + selected.steps + 20⟩

theorem window_ref (P : Input n) (d : Coordinates n) (hd : d.Realizes P) (R : PreparedRank P)
    (tag : Bool) (table : Array (Endpoints n)) (width threshold : ℕ) (pool : List (RoundChoice n)) :
    let ref := IntervalEndpoints.fastWindowSelector (StartWindows.inRun R.input tag)
      (table.map (OrdinaryPairTable.decode d tag)) width threshold pool
    let alt := window d R tag table width threshold pool
    alt.out = ref.out ∧ alt.steps ≤ 100000 * ref.steps := by
  let Q := StartWindows.inRun R.input tag
  let sorted := table.map (OrdinaryPairTable.decode d tag)
  let ints := IntervalEndpoints.indexedPool pool
  let refInts := IntervalEndpoints.poolIntervals Q pool
  let es := events R ints.out
  let refEs := IntervalEndpoints.endpoints refInts.out
  let gs := groups d tag es.out
  let refGs := StartWindows.sortedGroups endpointKey 24 refEs.out
  let agenda := checkpoints d tag table gs.out
  let refAgenda := IntervalEndpoints.agendaFromGroups sorted refGs.out
  obtain ⟨hInts, hIntsSteps⟩ := IntervalEndpoints.indexedPool_ref Q pool
  obtain ⟨hEs, hEsSteps⟩ := events_ref d hd R tag ints.out
  have hIntsOut : ints.out.map (IndexedInterval.decode Q) = refInts.out := hInts
  have hIntsCost : ints.steps = refInts.steps := hIntsSteps
  have hEsOut : es.out.map (Event.decode d tag) = refEs.out := by
    change es.out.map (Event.decode d tag) = _ at hEs
    rw [hEs, hIntsOut]
  have hEsCost : es.steps = refEs.steps := by
    change es.steps = _ at hEsSteps
    rw [hEsSteps, hIntsOut]
  obtain ⟨hGs, hGsSteps⟩ := groups_ref d tag es.out
  have hGsOut : gs.out.map (List.map (Event.decode d tag)) = refGs.out := by
    change gs.out.map (List.map (Event.decode d tag)) = _ at hGs
    rw [hGs, hEsOut]
  have hGsCost : gs.steps ≤ 100000 * refGs.steps := by
    change gs.steps ≤ _ at hGsSteps
    simpa only [hEsOut, refGs] using hGsSteps
  obtain ⟨hAgenda, hAgendaSteps⟩ := checkpoints_ref d tag table gs.out
  have hAgendaOut : agenda.out = refAgenda.out := by
    change agenda.out = _ at hAgenda
    rw [hAgenda, hGsOut]
  have hAgendaCost : agenda.steps ≤ 100000 * refAgenda.steps := by
    change agenda.steps ≤ _ at hAgendaSteps
    simpa only [hGsOut, refAgenda] using hAgendaSteps
  change (IntervalPass.selectIntervals agenda.out).out = (IntervalPass.selectIntervals refAgenda.out).out ∧
    ints.steps + es.steps + gs.steps + agenda.steps + (IntervalPass.selectIntervals agenda.out).steps + 20 ≤
      100000 * (refInts.steps + (refEs.steps + refGs.steps + refAgenda.steps + 12 +
        (IntervalPass.selectIntervals refAgenda.out).steps + 12) + 8)
  rw [hAgendaOut, hIntsCost, hEsCost]
  simp only [true_and, Nat.mul_add]
  omega

end
end ConvexLean.OrdinaryWordAgenda

namespace ConvexLean.OrdinaryWordAgenda

open Cost (Counted)
open GeometricWordSize
open StartWindows (Mark RoundChoice)
open IntervalPass (Checkpoint)

variable {m n : ℕ}

structure CutMark (n : ℕ) where
  point : Fin n
  left : Endpoints n
  right : Endpoints n
  deriving DecidableEq

noncomputable def CutMark.decode (d : Coordinates n) (tag : Bool) (m : CutMark n) : Mark n :=
  ⟨m.point, ((midpointExpr tag m.left m.right).run d.fraction).out.value⟩

theorem CutMark.spells (d : Coordinates n) (tag : Bool) (m : CutMark n) :
    ShortWordBridge.CutSpells d tag (some (m.left,m.right)) (ShortMark.finite (m.decode d tag)) := by
  change some ((midpointExpr tag m.left m.right).run d.fraction).out.value =
    some ((midpointExpr tag m.left m.right).value d)
  rw [WordArithmetic.Expr.run_out] <;> rfl

private def cutCheckpoint (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n))
    (es : List (Event m n)) : Counted (Checkpoint m (CutMark n)) :=
  let edits := changes es
  match es with
  | [] => ⟨⟨edits.out, none⟩, edits.steps + 8⟩
  | e :: _ =>
    let cut := OrdinaryAgendaProbe.firstCut d tag e.edge table
    ⟨⟨edits.out, cut.out.map (fun (left, right) => CutMark.mk e.point left right)⟩, edits.steps + cut.steps + 12⟩

private theorem cutCheckpoint_ref (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n))
    (es : List (Event m n)) :
    (cutCheckpoint d tag table es).out.map (CutMark.decode d tag) = (checkpoint d tag table es).out ∧
      (cutCheckpoint d tag table es).steps ≤ (checkpoint d tag table es).steps := by
  cases es with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons e es =>
    cases he : (OrdinaryAgendaProbe.firstCut d tag e.edge table).out with
    | none => simp only [cutCheckpoint, checkpoint, OrdinaryAgendaProbe.gap, Checkpoint.map, he, Option.map_none, true_and]; omega
    | some cut =>
      obtain ⟨left, right⟩ := cut
      simp only [cutCheckpoint, checkpoint, OrdinaryAgendaProbe.gap, Checkpoint.map, he, Option.map_some, CutMark.decode, true_and]
      omega

private def cutCheckpoints (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n)) :
    List (List (Event m n)) → Counted (List (Checkpoint m (CutMark n)))
  | [] => ⟨[], 4⟩
  | es :: rest =>
    let current := cutCheckpoint d tag table es
    let tail := cutCheckpoints d tag table rest
    ⟨current.out :: tail.out, current.steps + tail.steps + 8⟩

private theorem cutCheckpoints_ref (d : Coordinates n) (tag : Bool) (table : Array (Endpoints n))
    (xs : List (List (Event m n))) :
    (cutCheckpoints d tag table xs).out.map (Checkpoint.map (CutMark.decode d tag)) = (checkpoints d tag table xs).out ∧
      (cutCheckpoints d tag table xs).steps ≤ (checkpoints d tag table xs).steps := by
  induction xs with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons es rest ih =>
    obtain ⟨hOut, hSteps⟩ := cutCheckpoint_ref d tag table es
    simp only [cutCheckpoints, checkpoints, List.map_cons, hOut, ih.1, true_and]
    omega

/-- Keep the two endpoint pairs through selection so that subsequent code can use the original cut. -/
def windowCuts (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag : Bool)
    (table : Array (Endpoints n)) (pool : List (RoundChoice n)) : Counted (List (CutMark n)) :=
  let intervals := IntervalEndpoints.indexedPool pool
  let es := events R intervals.out
  let gs := groups d tag es.out
  let agenda := cutCheckpoints d tag table gs.out
  let selected := IntervalPass.selectIntervals agenda.out
  ⟨selected.out, intervals.steps + es.steps + gs.steps + agenda.steps + selected.steps + 20⟩

theorem windowCuts_ref (d : Coordinates n) {Q : Input n} (R : RankInput.Ranked Q) (tag : Bool)
    (table : Array (Endpoints n)) (w t : ℕ) (pool : List (RoundChoice n)) :
    (windowCuts d R tag table pool).out.map (CutMark.decode d tag) = (window d R tag table w t pool).out ∧
      (windowCuts d R tag table pool).steps ≤ (window d R tag table w t pool).steps := by
  let intervals := IntervalEndpoints.indexedPool pool
  let es := events R intervals.out
  let gs := groups d tag es.out
  let alt := cutCheckpoints d tag table gs.out
  let ref := checkpoints d tag table gs.out
  let fixed := intervals.steps + es.steps + gs.steps
  have h := cutCheckpoints_ref d tag table gs.out
  have hOut : alt.out.map (Checkpoint.map (CutMark.decode d tag)) = ref.out := h.1
  have hSteps : alt.steps ≤ ref.steps := h.2
  have hSelected := IntervalPass.selectIntervals_map (CutMark.decode d tag) alt.out
  rw [hOut] at hSelected
  have hSelectedOut : (IntervalPass.selectIntervals alt.out).out.map (CutMark.decode d tag) =
      (IntervalPass.selectIntervals ref.out).out := (congrArg Counted.out hSelected).symm
  have hSelectedSteps : (IntervalPass.selectIntervals alt.out).steps = (IntervalPass.selectIntervals ref.out).steps :=
    (congrArg Counted.steps hSelected).symm
  change (IntervalPass.selectIntervals alt.out).out.map (CutMark.decode d tag) = (IntervalPass.selectIntervals ref.out).out ∧
    fixed + alt.steps + (IntervalPass.selectIntervals alt.out).steps + 20 ≤
      fixed + ref.steps + (IntervalPass.selectIntervals ref.out).steps + 20
  exact ⟨hSelectedOut, by rw [hSelectedSteps]; omega⟩

end ConvexLean.OrdinaryWordAgenda
