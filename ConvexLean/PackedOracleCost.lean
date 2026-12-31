import ConvexLean.PackedScheduleCost
import ConvexLean.PackedDivisionCost

/-! One counted exact-real test with a shared edge schedule. This accounts
for cut sorting and merging, the packed index table, both scans and decoding.
-/

noncomputable section

namespace ConvexLean.PackedCounts

open Cost (Counted)
open Scan (Edge)

variable {n r : Nat}

private theorem emitted_block_mem (P : Input n) (marks : Fin r → Mark n) (source copy : Bool)
    (block : List (Edge (Fin n)))
    (h : Event.edges copy block ∈ (turnLayout P marks).map (TurnItem.toEvent marks source)) :
    block ∈ Directions.schedule P := by
  obtain ⟨item, hi, he⟩ := List.mem_map.mp h
  cases item with
  | cut i => cases source <;> simp [TurnItem.toEvent] at he
  | edges bs =>
    have heq : bs = block := (Event.edges.inj he).2
    subst bs
    have hm : block ∈ (turnLayout P marks).filterMap TurnItem.edges? :=
      List.mem_filterMap.mpr ⟨TurnItem.edges block, hi, rfl⟩
    change block ∈ (mergeLayout P marks (Directions.schedule P) (orderedMarks marks)).filterMap
        TurnItem.edges? at hm
    rwa [(mergeLayout_projections P marks (Directions.schedule P) (orderedMarks marks)).1] at hm

theorem twoCopyEvents_array_valid (P : Input n) (marks : Fin r → Mark n)
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    ∀ event ∈ twoCopyEvents P marks, ArrayEventValid r event := by
  intro event h
  cases event with
  | inject i p => exact (twoCopyEvents_markPoint P marks p h).1
  | read j v => exact (twoCopyEvents_markPoint P marks v h).1
  | edges copy block =>
    apply Directions.schedule_safe hx
    exact (List.mem_append.mp h).elim (emitted_block_mem P marks false copy block)
      (emitted_block_mem P marks true copy block)

theorem twoCopyEvents_length (P : Input n) (marks : Fin r → Mark n) :
    (twoCopyEvents P marks).length = 2 * ((Directions.schedule P).length + r) := by
  simp [twoCopyEvents, turnLayout, mergeLayout_length, orderedMarks]
  omega

theorem twoCopyEvents_edgeMass (P : Input n) (marks : Fin r → Mark n) :
    (taggedEdges (twoCopyEvents P marks)).length = 2 * (n * (n - 1)) := by
  simp only [taggedEdges_twoCopyEvents, List.length_append, List.length_map, Directions.schedule_flatten_length]
  omega

/-- Evaluate one test on a previously sorted edge schedule. In the cost
    theorem this schedule is shared by the initial test and bisection tests. -/
def measuredBatchWord (P : Input n) (blocks : List (List (Edge (Fin n)))) (marks : Fin r → Mark n)
    (U b : Nat) : Counted ℝ :=
  let digitBits := 16 * (U + 1) * b
  let width := 4 * U + 1
  let base := fieldPower 2 digitBits
  let radix := fieldPower base.out width
  let high := fieldPower radix.out r
  let low := fieldPower radix.out (r - 1)
  let layout := batchEventsRun P blocks marks
  let swept := arraySweep base.out radix.out r layout.out
  let word := fieldMiddleRun (digitBits * width * (2 * r - 1)) swept.out high.out low.out
  ⟨word.out, base.steps + radix.steps + high.steps + low.steps + layout.steps + swept.steps + word.steps⟩

theorem measuredBatchWord_out (P : Input n) (marks : Fin r → Mark n) (U b : Nat)
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    (measuredBatchWord P (Directions.schedule P) marks U b).out = markedBatchWord P marks U b := by
  simp only [measuredBatchWord, fieldPower_out, batchEventsRun_out, fieldMiddleRun_out,
    arraySweep_out _ _ _ _ (twoCopyEvents_array_valid P marks hx), markedBatchWord, realBatchDecode]

theorem measuredBatchWord_steps (P : Input n) (marks : Fin r → Mark n) (U b : Nat) :
    let bits := 16 * (U + 1) * b
    let width := 4 * U + 1
    (measuredBatchWord P (Directions.schedule P) marks U b).steps ≤
      216 * (n * (n - 1)) + 204 * r + 4 * n + 8 * bits + 8 * width +
        (112 * (r.log2 + 2)) * max 1 r + 64 * (bits * width * (2 * r - 1)) + 120 := by
  let bits := 16 * (U + 1) * b
  let width := 4 * U + 1
  let base := fieldPower 2 bits
  let radix := fieldPower base.out width
  let high := fieldPower radix.out r
  let low := fieldPower radix.out (r - 1)
  let layout := batchEventsRun P (Directions.schedule P) marks
  let swept := arraySweep base.out radix.out r layout.out
  let word := fieldMiddleRun (bits * width * (2 * r - 1)) swept.out high.out low.out
  have hgroups := SweepCost.length_le_edgeCount (Directions.schedule P) (Directions.schedule_grouped P).nonempty
  rw [SweepCost.edgeCount_eq_flatten_length, Directions.schedule_flatten_length] at hgroups
  have hbase : base.steps = 8 * bits + 4 := fieldPower_steps 2 bits
  have hradix : radix.steps = 8 * width + 4 := fieldPower_steps base.out width
  have hhigh : high.steps = 8 * r + 4 := fieldPower_steps radix.out r
  have hlow : low.steps = 8 * (r - 1) + 4 := fieldPower_steps radix.out (r - 1)
  have hlayout := batchEventsRun_steps P (Directions.schedule P) marks
  change layout.steps ≤ _ at hlayout
  have hswept := arraySweep_steps base.out radix.out r layout.out
  change swept.steps ≤ _ at hswept
  simp only [layout, batchEventsRun_out, twoCopyEvents_length, twoCopyEvents_edgeMass] at hswept
  have hdecode : word.steps ≤ 64 * (bits * width * (2 * r - 1)) + 48 :=
    fieldMiddleRun_steps _ _ _ _
  change base.steps + radix.steps + high.steps + low.steps + layout.steps + swept.steps + word.steps ≤
    216 * (n * (n - 1)) + 204 * r + 4 * n + 8 * bits + 8 * width +
      (112 * (r.log2 + 2)) * max 1 r + 64 * (bits * width * (2 * r - 1)) + 120
  omega

theorem marks_log_size (n marks b : Nat) (hr : marks ≤ n ^ 3) (hb : 0 < b)
    (hlog : 2 * n ≤ 2 ^ b) : marks.log2 + 2 ≤ 5 * b := by
  by_cases hz : marks = 0
  · subst marks
    simp
    omega
  · have hn : n ≤ 2 ^ b := by omega
    have hp : marks ≤ 2 ^ (b * 3) := by
      rw [Nat.pow_mul]
      exact hr.trans (Nat.pow_le_pow_left hn _)
    have ht : marks < 2 ^ (b * 3 + 1) :=
      hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hl := (Nat.log2_lt hz).mpr ht
    omega

/-- With the edge order already prepared, a nonempty test uses linear work
in the edge count and in the number of packed bits. -/
theorem measuredBatchWord_linear (P : Input n) (marks : Fin r → Mark n) (U b : Nat)
    (hr0 : 0 < r) (hr : r ≤ n ^ 3) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    (measuredBatchWord P (Directions.schedule P) marks U b).steps ≤
      216 * (n * (n - 1)) + 4 * n + 120 + 10000 * (((U + 1) ^ 2 * b) * r) := by
  let u := U + 1
  let budget := u ^ 2 * b
  let bits := 16 * u * b
  let width := 4 * U + 1
  have hu : 0 < u := by omega
  have hbudget : 0 < budget := Nat.mul_pos (Nat.pow_pos hu) hb
  have hbu : u * b ≤ budget := by
    change u * b ≤ u ^ 2 * b
    rw [show u ^ 2 = u * u by simp [pow_succ]]
    exact Nat.mul_le_mul_right b (Nat.le_mul_of_pos_right u hu)
  have hub : u ≤ u * b := Nat.le_mul_of_pos_right u hb
  have hbb : b ≤ u * b := Nat.le_mul_of_pos_left b hu
  have hq : budget ≤ budget * r := Nat.le_mul_of_pos_right budget hr0
  have hdigit : 8 * bits ≤ 128 * (budget * r) := by
    have hh := Nat.mul_le_mul_left 128 (hbu.trans hq)
    simpa only [bits, ← Nat.mul_assoc] using hh
  have hw : width ≤ 4 * u := by dsimp [width, u]; omega
  have hwCost : 8 * width ≤ 32 * (budget * r) := by
    have hh := Nat.mul_le_mul_left 8 (hw.trans (Nat.mul_le_mul_left 4 (hub.trans (hbu.trans hq))))
    simpa only [← Nat.mul_assoc] using hh
  have hmark : 204 * r ≤ 204 * (budget * r) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left r hbudget)
  have hsort : (112 * (r.log2 + 2)) * max 1 r ≤ 560 * (budget * r) := by
    rw [Nat.max_eq_right hr0]
    have hl := (marks_log_size n r b hr hb hlog).trans (Nat.mul_le_mul_left 5 (hbb.trans hbu))
    have hh := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 112 hl)
    simpa only [← Nat.mul_assoc] using hh
  have hfuel : bits * width * (2 * r - 1) ≤ 128 * (budget * r) := by
    calc
      _ ≤ bits * (4 * u) * (2 * r) := Nat.mul_le_mul (Nat.mul_le_mul_left bits hw) (Nat.sub_le _ _)
      _ = _ := by
        simp [budget, bits, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hdecode : 64 * (bits * width * (2 * r - 1)) ≤ 8192 * (budget * r) := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 64 hfuel
  have ht := measuredBatchWord_steps P marks U b
  change (measuredBatchWord P (Directions.schedule P) marks U b).steps ≤
    216 * (n * (n - 1)) + 204 * r + 4 * n + 8 * bits + 8 * width +
      (112 * (r.log2 + 2)) * max 1 r + 64 * (bits * width * (2 * r - 1)) + 120 at ht
  change _ ≤ 216 * (n * (n - 1)) + 4 * n + 120 + 10000 * (budget * r)
  omega

end ConvexLean.PackedCounts
