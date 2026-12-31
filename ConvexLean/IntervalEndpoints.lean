import ConvexLean.IntervalPass
import ConvexLean.StartPass

/-! Sort internal turn intervals by vertex and endpoint slope, group equal
    endpoints, and attach the next global slope gap. The event schedule is
    shared by all decreasing-threshold rounds. -/
noncomputable section
namespace ConvexLean.IntervalEndpoints

open Cost (Counted)
open IntervalActive (Id)
open IntervalPass (Change Checkpoint)
open StartWindows (Mark firstGap sortedGroups)

variable {m n : Nat}

structure Interval (m n : Nat) where
  occurrence : Id m
  point : Fin n
  low : ℝ
  high : ℝ

structure Endpoint (m n : Nat) where
  point : Fin n
  slope : ℝ
  change : Change m

def Interval.opening (a : Interval m n) : Endpoint m n := ⟨a.point, a.low, .opening a.occurrence⟩

def Interval.closing (a : Interval m n) : Endpoint m n := ⟨a.point, a.high, .closing a.occurrence⟩

def endpointKey (e : Endpoint m n) : Fin n ×ₗ ℝ := toLex (e.point, e.slope)

def endpoints : List (Interval m n) → Counted (List (Endpoint m n))
  | [] => ⟨[], 4⟩
  | a :: as =>
    let rest := endpoints as
    ⟨a.opening :: a.closing :: rest.out, rest.steps + 16⟩

theorem endpoints_out (xs : List (Interval m n)) :
    (endpoints xs).out = xs.flatMap fun a => [a.opening, a.closing] := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [endpoints, ih]

theorem endpoints_len (xs : List (Interval m n)) : (endpoints xs).out.length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [endpoints, ih, List.length_cons, Nat.mul_succ]

theorem endpoints_steps (xs : List (Interval m n)) : (endpoints xs).steps = 16 * xs.length + 4 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [endpoints, ih, List.length_cons, Nat.mul_succ]

private def groupChanges : List (Endpoint m n) → Counted (List (Change m))
  | [] => ⟨[], 4⟩
  | endpt :: es =>
    let rest := groupChanges es
    ⟨endpt.change :: rest.out, rest.steps + 12⟩

private theorem groupChanges_out (events : List (Endpoint m n)) :
    (groupChanges events).out = events.map Endpoint.change := by
  induction events with
  | nil => rfl
  | cons e es ih => simp [groupChanges, ih]

private theorem groupChanges_steps (events : List (Endpoint m n)) :
    (groupChanges events).steps = 12 * events.length + 4 := by
  induction events with
  | nil => rfl
  | cons e es ih => simp only [groupChanges, ih, List.length_cons, Nat.mul_succ]

def atGroup (sorted : Array ℝ) (events : List (Endpoint m n)) : Counted (Checkpoint m (Mark n)) :=
  let changes := groupChanges events
  match events with
  | [] => ⟨⟨changes.out, none⟩, changes.steps + 8⟩
  | e :: _ =>
    let gap := firstGap sorted e.slope
    ⟨⟨changes.out, gap.out.map (Mark.mk e.point)⟩, changes.steps + gap.steps + 12⟩

theorem atGroup_changes (sorted : Array ℝ) (events : List (Endpoint m n)) :
    (atGroup sorted events).out.changes = events.map Endpoint.change := by
  cases events <;> simp only [atGroup, groupChanges_out]

theorem atGroup_mark (sorted : Array ℝ) (e : Endpoint m n) (rest : List (Endpoint m n)) :
    (atGroup sorted (e :: rest)).out.mark = (firstGap sorted e.slope).out.map (Mark.mk e.point) := rfl

private theorem atGroup_steps (sorted : Array ℝ) (events : List (Endpoint m n)) :
    (atGroup sorted events).steps ≤ 12 * events.length + 24 * (sorted.size.log2 + 1) + 32 := by
  cases events with
  | nil => simp [atGroup, groupChanges]
  | cons e es =>
    have h := StartWindows.firstGap_steps sorted e.slope
    simp only [atGroup, groupChanges_steps]
    omega

def agendaFromGroups (sorted : Array ℝ) : List (List (Endpoint m n)) → Counted (List (Checkpoint m (Mark n)))
  | [] => ⟨[], 4⟩
  | group :: rest =>
    let head := atGroup sorted group
    let tail := agendaFromGroups sorted rest
    ⟨head.out :: tail.out, head.steps + tail.steps + 8⟩

theorem agendaFromGroups_out (sorted : Array ℝ) (groups : List (List (Endpoint m n))) :
    (agendaFromGroups sorted groups).out = groups.map (fun g => (atGroup sorted g).out) := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp [agendaFromGroups, ih]

theorem agendaFromGroups_steps (sorted : Array ℝ) (groups : List (List (Endpoint m n))) :
    (agendaFromGroups sorted groups).steps ≤
      12 * groups.flatten.length + (24 * (sorted.size.log2 + 1) + 40) * groups.length + 4 := by
  induction groups with
  | nil => simp [agendaFromGroups]
  | cons g gs ih =>
    have h := atGroup_steps sorted g
    rw [List.flatten_cons, List.length_append, List.length_cons]
    change (atGroup sorted g).steps + (agendaFromGroups sorted gs).steps + 8 ≤ _
    calc
      _ ≤ (12 * g.length + 24 * (sorted.size.log2 + 1) + 32) +
          (12 * gs.flatten.length + (24 * (sorted.size.log2 + 1) + 40) * gs.length + 4) + 8 :=
        Nat.add_le_add_right (Nat.add_le_add h ih) 8
      _ = _ := by ring

theorem agendaFromGroups_count (sorted : Array ℝ) (groups : List (List (Endpoint m n))) :
    IntervalPass.eventCount (agendaFromGroups sorted groups).out = groups.flatten.length := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp [agendaFromGroups, IntervalPass.eventCount, atGroup_changes, ih]

def buildAgenda (sorted : Array ℝ) (intervals : List (Interval m n)) : Counted (List (Checkpoint m (Mark n))) :=
  let es := endpoints intervals
  let gs := sortedGroups endpointKey 24 es.out
  let plan := agendaFromGroups sorted gs.out
  ⟨plan.out, es.steps + gs.steps + plan.steps + 12⟩

theorem buildAgenda_cost (sorted : Array ℝ) (intervals : List (Interval m n)) :
    let E := 2 * intervals.length
    let result := buildAgenda sorted intervals
    IntervalPass.eventCount result.out = E ∧ result.out.length ≤ E ∧
      result.steps ≤ (120 * (E.log2 + 2)) * max 1 E + (24 * (sorted.size.log2 + 1) + 108) * E + 32 := by
  let es := endpoints intervals
  let gs := sortedGroups endpointKey 24 es.out
  let plan := agendaFromGroups sorted gs.out
  let E := 2 * intervals.length
  obtain ⟨hPerm, hGrouped⟩ := StartWindows.sortedGroups_spec endpointKey 24 es.out
  have hFlat : gs.out.flatten.length = E := hPerm.length_eq.trans (endpoints_len intervals)
  have hGroups := (StartWindows.groupCount_le gs.out hGrouped.nonempty).trans hFlat.le
  refine ⟨(agendaFromGroups_count sorted gs.out).trans hFlat, ?_, ?_⟩
  · change plan.out.length ≤ E
    simpa only [plan, agendaFromGroups_out, List.length_map] using hGroups
  · have hSort := StartWindows.sortedGroups_steps endpointKey 24 es.out
    have hStep := agendaFromGroups_steps sorted gs.out
    have hPre := endpoints_steps intervals
    have hMul := Nat.mul_le_mul_left (24 * (sorted.size.log2 + 1) + 40) hGroups
    change es.steps = 16 * intervals.length + 4 at hPre
    rw [hFlat] at hStep
    change gs.steps ≤ _ at hSort
    rw [show es.out.length = E from endpoints_len intervals] at hSort
    change es.steps + gs.steps + plan.steps + 12 ≤
      (120 * (E.log2 + 2)) * max 1 E + (24 * (sorted.size.log2 + 1) + 108) * E + 32
    change plan.steps ≤ _ at hStep
    have hBudget : 16 * intervals.length + 48 * E + 12 * E + (24 * (sorted.size.log2 + 1) + 40) * E =
        (24 * (sorted.size.log2 + 1) + 108) * E := by dsimp [E]; ring
    have hSort' : gs.steps ≤ (120 * (E.log2 + 2)) * max 1 E + 48 * E + 12 := hSort
    have hAgenda : plan.steps ≤ 12 * E + (24 * (sorted.size.log2 + 1) + 40) * E + 4 := by omega
    calc
      _ ≤ (16 * intervals.length + 4) + ((120 * (E.log2 + 2)) * max 1 E + 48 * E + 12) +
          (12 * E + (24 * (sorted.size.log2 + 1) + 40) * E + 4) + 12 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hPre.le hSort') hAgenda) _
      _ = _ := by rw [← hBudget]; ring

end ConvexLean.IntervalEndpoints

namespace ConvexLean.IntervalEndpoints

open StartWindows (firstGap)

variable {m n : Nat}

theorem atGroup_steps_cons (sorted : Array ℝ) (e : Endpoint m n) (es : List (Endpoint m n)) :
    (atGroup sorted (e :: es)).steps = 12 * (e :: es).length + 4 + (firstGap sorted e.slope).steps + 12 := by
  simp only [atGroup, groupChanges_steps]

end ConvexLean.IntervalEndpoints
