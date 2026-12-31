import ConvexLean.AreaUpperWinners

/-! Replay an actual cut using only bucket inputs certified by the original coordinates. -/
namespace ConvexLean.AreaBuckets

open Cost (Counted)
open CutSchedule.OfflineTimeTree (Runtime)

noncomputable section

structure ReplayUpperGeometry (keys : Nat) (point : Nat → Point) : Prop where
  distinctX : ∀ u v, u < keys → v < keys → (point u).1 = (point v).1 → u = v
  noncollinear : ∀ a b d, a < keys → b < keys → d < keys →
      a ≠ b → a ≠ d → b ≠ d → orient (point a) (point b) (point d) ≠ 0

def replayUpperAreaCut (builder : UpperHullBuilder) (H keys m : ℕ) (score : Nat → Option ℝ)
    (point right : Nat → Point) (anchor : Point) (r : Runtime)
    (geometry : ReplayWriteGeometry (replayAreaWrites keys score point right anchor r) point) :
    Counted (Vector (Option Write) m) :=
  let events := replayEvents keys score (fun x => point x - anchor) right r
  let live := compileLives r.records.length 0 events.out
  let c := standardCut H
  let answer := cutUpperWinners builder c live.out.writes live.out.queries m
    (c.replay_upperGroupSites_ofWrites keys score point right anchor r geometry)
  ⟨answer.out, events.steps + live.steps + answer.steps + 16⟩

theorem replayUpperAreaCut_correct (builder : UpperHullBuilder) (H keys m : ℕ) (score : Nat → Option ℝ)
    (point right : Nat → Point) (anchor : Point) (r : Runtime)
    (geometry : ReplayWriteGeometry (replayAreaWrites keys score point right anchor r) point)
    (hRecords : r.records.length ≤ 2 ^ H) (hKeys : keys ≤ 2 ^ H)
    (hIds : (r.records.filterMap Prod.snd).Nodup) :
    let events := (replayEvents keys score (fun x => point x - anchor) right r).out
    let live := (compileLives r.records.length 0 events).out
    ∀ q ∈ live.queries, ∀ hId : q.id < m,
      Best q.query.point (fun w => w ∈ live.writes ∧ w.fits q.query)
        (replayUpperAreaCut builder H keys m score point right anchor r geometry).out[q.id] := by
  intro events live q hq hId
  let c := standardCut H
  have hGood := c.replay_upperGroupSites_ofWrites keys score point right anchor r geometry
  have hLen : events.length = r.records.length := replayEvents_length _ _ _ _ _
  have hQueries (v : TaggedQuery) (hv : v ∈ live.queries) : c.time.Holds v.query.time := by
    have hTime := (compileLives_query_time r.records.length 0 events v hv).2
    rw [Nat.zero_add, hLen] at hTime
    simpa only [c, standardCut, AreaBlocks.Block.Holds, AreaBlocks.Block.endAt, Nat.zero_add] using
      (And.intro (Nat.zero_le v.query.time) (hTime.trans_le hRecords))
  have hWrites (w : Write) (hw : w ∈ live.writes) : c.key.Holds w.key := by
    simpa only [c, standardCut, AreaBlocks.Block.Holds, AreaBlocks.Block.endAt, Nat.zero_add] using
      (And.intro (Nat.zero_le w.key) ((compileLives_key_bound _ _ _ w hw).trans_le hKeys))
  have hUnique (u : TaggedQuery) (hu : u ∈ live.queries) (v : TaggedQuery) (hv : v ∈ live.queries)
      (he : u.id = v.id) : u = v := replayEvents_unique keys score (fun x => point x - anchor) right r hIds _ u v hu hv he
  exact cutUpperWinners_correct builder c live.writes live.queries m hGood hQueries hWrites hUnique q hq hId

theorem replayUpperAreaCut_steps (builder : UpperHullBuilder) (H keys m : ℕ) (score : Nat → Option ℝ)
    (point right : Nat → Point) (anchor : Point) (r : Runtime)
    (geometry : ReplayWriteGeometry (replayAreaWrites keys score point right anchor r) point)
    (hRecords : r.records.length ≤ 2 ^ H) (hKeys : keys ≤ 2 ^ H) :
    (replayUpperAreaCut builder H keys m score point right anchor r geometry).steps ≤
      (8 * (builder.factor + 500070) + 2300) * ((2 ^ H + 1) * (H + 1) ^ 3) + 4 * m := by
  let events := replayEvents keys score (fun x => point x - anchor) right r
  let live := compileLives r.records.length 0 events.out
  let c := standardCut H
  let input := live.out.writes.length + live.out.queries.length
  let W := (2 ^ H + 1) * (H + 1) ^ 3
  let factor := 8 * (builder.factor + 500070) + 2100
  have hGood := c.replay_upperGroupSites_ofWrites keys score point right anchor r geometry
  have hLen : events.out.length = r.records.length := replayEvents_length _ _ _ _ _
  have hCount : input ≤ r.records.length := (compileLives_length _ _ _).trans_eq hLen
  have hWork := cutUpperWinners_steps_span builder c live.out.writes live.out.queries hGood H m le_rfl le_rfl
    (hCount.trans hRecords)
  change (cutUpperWinners builder c live.out.writes live.out.queries m hGood).steps ≤
    factor * ((input + 1) * (H + 1) ^ 3) + 4 * m at hWork
  have hScale : (input + 1) * (H + 1) ^ 3 ≤ W :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (hCount.trans hRecords))
  have hAnswer := hWork.trans (Nat.add_le_add_right (Nat.mul_le_mul_left factor hScale) _)
  have hLive : live.steps ≤ 32 * events.out.length + 4 * keys + 4 := compileLives_steps _ _ _
  have hEvents : events.steps = 20 * r.records.length + 4 := rfl
  have hW : 2 ^ H + 1 ≤ W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  change events.steps + live.steps + (cutUpperWinners builder c live.out.writes live.out.queries m hGood).steps + 16 ≤
    (factor + 200) * W + 4 * m
  rw [hLen] at hLive
  rw [Nat.add_mul]
  omega

theorem ReplayUpperGeometry.onWrites {keys : Nat} {point : Nat → Point} (geometry : ReplayUpperGeometry keys point)
    (score : Nat → Option ℝ) (right : Nat → Point) (anchor : Point) (r : Runtime) :
    ReplayWriteGeometry (replayAreaWrites keys score point right anchor r) point := by
  have hKeys : ∀ w ∈ replayAreaWrites keys score point right anchor r, w.key < keys := compileLives_key_bound _ _ _
  exact ⟨fun u hu v hv => geometry.distinctX _ _ (hKeys u hu) (hKeys v hv),
    fun u hu a ha b hb => geometry.noncollinear _ _ _ (hKeys u hu) (hKeys a ha) (hKeys b hb)⟩

end
end ConvexLean.AreaBuckets
