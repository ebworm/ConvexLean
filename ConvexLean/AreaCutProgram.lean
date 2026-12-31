import ConvexLean.AreaBestArray
import ConvexLean.AreaLifetimes

/-! Chronological cut operations feed the charged lifetime pass and the
scored bucket replay. Reachable writes retain their original identifiers. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open Cost (Counted)

variable {keys : Nat}

theorem compileLives_query_time (stop base : Nat) (es : List (AreaEvent keys))
    (q : TaggedQuery) (hq : q ∈ (compileLives stop base es).out.queries) :
    base ≤ q.query.time ∧ q.query.time < base + es.length := by
  induction es generalizing base with
  | nil => simp [compileLives] at hq
  | cons e es ih =>
    cases e with
    | write x s =>
      have h := ih (base + 1) hq
      simp only [List.length_cons]; omega
    | discard =>
      have h := ih (base + 1) hq
      simp only [List.length_cons]; omega
    | query id lo hi p =>
      simp only [compileLives, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp only [List.length_cons]; omega
      · have h := ih (base + 1) hq
        simp only [List.length_cons]; omega

def standardCut (H : Nat) : Cut := ⟨⟨0, H⟩, ⟨0, H⟩⟩

def evaluateCut (B : SupportBatch) (H : Nat) (es : List (AreaEvent keys)) (m : Nat) :
    Counted (Vector (Option Write) m) :=
  let live := compileLives es.length 0 es
  let answer := cutWinners B (standardCut H) live.out.writes live.out.queries m
  ⟨answer.out, live.steps + answer.steps + 8⟩

private theorem replayOverhead (events keys W live : Nat) (hE : events ≤ W) (hK : keys ≤ W)
    (hW : 0 < W) (hBuild : live ≤ 32 * events + 4 * keys + 4) : live + 8 ≤ 100 * W := by
  omega

theorem evaluateCut_correct (B : SupportBatch) (H : Nat) (es : List (AreaEvent keys)) (m : Nat)
    (hEvent : es.length ≤ 2 ^ H) (hKeys : keys ≤ 2 ^ H)
    (hUnique : ∀ q ∈ (compileLives es.length 0 es).out.queries,
      ∀ r ∈ (compileLives es.length 0 es).out.queries, q.id = r.id → q = r)
    (q : TaggedQuery) (hq : q ∈ (compileLives es.length 0 es).out.queries) (hId : q.id < m) :
    Best q.query.point (fun w => w ∈ (compileLives es.length 0 es).out.writes ∧ w.fits q.query)
      (evaluateCut B H es m).out[q.id] := by
  apply cutWinners_correct B (standardCut H) _ _ m _ _ hUnique q hq hId
  · intro v hv
    obtain ⟨hlo, hhi⟩ := compileLives_query_time es.length 0 es v hv
    have ht : v.query.time < es.length := by simpa only [Nat.zero_add] using hhi
    simpa only [standardCut, AreaBlocks.Block.Holds, AreaBlocks.Block.endAt, Nat.zero_add] using
      (And.intro hlo (ht.trans_le hEvent))
  · intro w hw
    obtain ⟨_, _, x, _, _, _, rfl⟩ := (compileLives_write_origin es.length 0 es w).mp hw
    simpa only [standardCut, AreaBlocks.Block.Holds, AreaBlocks.Block.endAt, Nat.zero_add] using
      (And.intro (Nat.zero_le x.val) (x.isLt.trans_le hKeys))

theorem evaluateCut_steps (B : SupportBatch) (H : Nat) (es : List (AreaEvent keys)) (m : Nat)
    (hEvent : es.length ≤ 2 ^ H) (hKeys : keys ≤ 2 ^ H) :
    (evaluateCut B H es m).steps ≤ (8 * B.factor + 2200) * ((2 ^ H + 1) * (H + 1) ^ 3) + 4 * m := by
  let live := compileLives es.length 0 es
  let W := (2 ^ H + 1) * (H + 1) ^ 3
  have hCount : live.out.writes.length + live.out.queries.length ≤ es.length := compileLives_length _ _ _
  have hW : 2 ^ H + 1 ≤ W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hRun := cutWinners_steps_span B (standardCut H) live.out.writes live.out.queries H m
    (le_rfl : H ≤ H) (le_rfl : H ≤ H) (hCount.trans hEvent)
  have hBound : (cutWinners B (standardCut H) live.out.writes live.out.queries m).steps ≤
      (8 * B.factor + 2100) * W + 4 * m := hRun.trans (Nat.add_le_add_right
        (by
          simp only [W, Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hCount.trans hEvent)))) _)
  have hBuild : live.steps ≤ 32 * es.length + 4 * keys + 4 := compileLives_steps _ _ _
  have hIndex : 2 ^ H ≤ W := (Nat.le_succ _).trans hW
  have hExtra := replayOverhead es.length keys W live.steps (hEvent.trans hIndex) (hKeys.trans hIndex)
    ((Nat.succ_pos _).trans_le hW) hBuild
  change live.steps + (cutWinners B (standardCut H) live.out.writes live.out.queries m).steps + 8 ≤
    (8 * B.factor + 2200) * W + 4 * m
  calc
    _ = (live.steps + 8) + (cutWinners B (standardCut H) live.out.writes live.out.queries m).steps := by ac_rfl
    _ ≤ 100 * W + ((8 * B.factor + 2100) * W + 4 * m) := Nat.add_le_add hExtra hBound
    _ = _ := by ring

end ConvexLean.AreaBuckets
