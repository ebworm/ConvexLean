import ConvexLean.PackedMachine
import ConvexLean.SweepCost

/-! Count the merge of a supplied shared angular schedule with the sorted
cuts of one batch. Geometry and the edge sort are shared across tests. -/

noncomputable section

namespace ConvexLean.PackedCounts

open Scan (Edge)
open Cost (Counted)

variable {n r : Nat}

def mergeLayoutRun (P : Input n) (marks : Fin r → Mark n)
    (blocks : List (List (Edge (Fin n)))) (pending : List (Fin r)) : Counted (List (TurnItem n r)) :=
  match blocks, pending with
  | [], pending => ⟨pending.map TurnItem.cut, 16 * pending.length + 8⟩
  | blocks, [] => ⟨blocks.map TurnItem.edges, 16 * blocks.length + 8⟩
  | [] :: bs, i :: is =>
    let rest := mergeLayoutRun P marks bs (i :: is)
    ⟨TurnItem.edges [] :: rest.out, rest.steps + 16⟩
  | (e :: es) :: bs, i :: is =>
    if cutBefore P (marks i).slope e then
      let rest := mergeLayoutRun P marks ((e :: es) :: bs) is
      ⟨TurnItem.cut i :: rest.out, rest.steps + 64⟩
    else
      let rest := mergeLayoutRun P marks bs (i :: is)
      ⟨TurnItem.edges (e :: es) :: rest.out, rest.steps + 64⟩
termination_by blocks.length + pending.length
decreasing_by all_goals simp_wf <;> omega

theorem mergeLayoutRun_out (P : Input n) (marks : Fin r → Mark n)
    (blocks : List (List (Edge (Fin n)))) (pending : List (Fin r)) :
    (mergeLayoutRun P marks blocks pending).out = mergeLayout P marks blocks pending := by
  fun_induction mergeLayoutRun P marks blocks pending <;>
    simp_all (config := { zetaDelta := true }) [mergeLayout]

theorem mergeLayoutRun_steps (P : Input n) (marks : Fin r → Mark n)
    (blocks : List (List (Edge (Fin n)))) (pending : List (Fin r)) :
    (mergeLayoutRun P marks blocks pending).steps ≤ 64 * (blocks.length + pending.length) + 8 := by
  fun_induction mergeLayoutRun P marks blocks pending <;>
    simp (config := { zetaDelta := true }) only [List.length_nil, List.length_cons] at * <;> omega

theorem turnItem_projections_length (items : List (TurnItem n r)) :
    items.length = (items.filterMap TurnItem.edges?).length + (items.filterMap TurnItem.cut?).length := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases item <;> simp only [List.length_cons, List.filterMap_cons, TurnItem.edges?, TurnItem.cut?] at * <;> omega

theorem mergeLayout_length (P : Input n) (marks : Fin r → Mark n)
    (blocks : List (List (Edge (Fin n)))) (pending : List (Fin r)) :
    (mergeLayout P marks blocks pending).length = blocks.length + pending.length := by
  have projections := mergeLayout_projections P marks blocks pending
  simpa only [projections.1, projections.2] using
    turnItem_projections_length (mergeLayout P marks blocks pending)

def batchEventsRun (P : Input n) (blocks : List (List (Edge (Fin n)))) (marks : Fin r → Mark n) :
    Counted (List (Event (Fin n))) :=
  let sorted := Cost.sort (fun i j => cutLE (marks i).slope (marks j).slope) 16 (List.finRange r)
  let layout := mergeLayoutRun P marks blocks sorted.out
  ⟨layout.out.map (TurnItem.toEvent marks false) ++ layout.out.map (TurnItem.toEvent marks true),
    16 * r + 16 + sorted.steps + layout.steps + 24 * layout.out.length⟩

theorem batchEventsRun_out (P : Input n) (marks : Fin r → Mark n) :
    (batchEventsRun P (Directions.schedule P) marks).out = twoCopyEvents P marks := by
  simp only [batchEventsRun, Cost.sort_out, mergeLayoutRun_out, twoCopyEvents, turnLayout, orderedMarks]

theorem batchEventsRun_steps (P : Input n) (blocks : List (List (Edge (Fin n)))) (marks : Fin r → Mark n) :
    (batchEventsRun P blocks marks).steps ≤
      88 * blocks.length + 104 * r + (112 * (r.log2 + 2)) * max 1 r + 24 := by
  let compare := fun i j => cutLE (marks i).slope (marks j).slope
  let sorted := Cost.sort compare 16 (List.finRange r)
  have hs : sorted.steps ≤ (112 * (r.log2 + 2)) * max 1 r := by
    simpa only [List.length_finRange] using Cost.sort_steps_log compare 16 (List.finRange r)
  have hLen : sorted.out.length = r := by simp [sorted, Cost.sort_out]
  have hmerge := mergeLayoutRun_steps P marks blocks sorted.out
  rw [hLen] at hmerge
  have hl : (mergeLayoutRun P marks blocks sorted.out).out.length = blocks.length + r := by
    rw [mergeLayoutRun_out, mergeLayout_length, hLen]
  change 16 * r + 16 + sorted.steps + (mergeLayoutRun P marks blocks sorted.out).steps +
    24 * (mergeLayoutRun P marks blocks sorted.out).out.length ≤ _
  rw [hl]
  omega

end ConvexLean.PackedCounts
