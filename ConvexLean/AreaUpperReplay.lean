import ConvexLean.AreaUpperCut
import ConvexLean.AreaWriteRouting

/-! General position is inherited by the exact bucket records of a chronological replay. -/
namespace ConvexLean.AreaBuckets

open CutSchedule.OfflineTimeTree (Runtime)

structure ReplayWriteGeometry (ws : List Write) (point : Nat → Point) : Prop where
  distinctX : ∀ u ∈ ws, ∀ v ∈ ws, (point u.key).1 = (point v.key).1 → u.key = v.key
  noncollinear : ∀ u ∈ ws, ∀ a ∈ ws, ∀ b ∈ ws,
    u.key ≠ a.key → u.key ≠ b.key → a.key ≠ b.key → orient (point u.key) (point a.key) (point b.key) ≠ 0

abbrev replayAreaWrites (keys : Nat) (score : Nat → Option ℝ) (point right : Nat → Point)
    (anchor : Point) (r : Runtime) : List Write :=
  (compileLives r.records.length 0 (replayEvents keys score (fun x => point x - anchor) right r).out).out.writes

theorem Cut.replay_upperGroupSites_ofWrites (c : Cut) (keys : Nat) (score : Nat → Option ℝ)
    (point right : Nat → Point) (anchor : Point) (r : Runtime)
    (geometry : ReplayWriteGeometry (replayAreaWrites keys score point right anchor r) point) :
    let events := (replayEvents keys score (fun x => point x - anchor) right r).out
    let live := (compileLives r.records.length 0 events).out
    ∀ g ∈ (sortGroups (records c live.writes live.queries)).out, upperGroupSites g := by
  intro events live g hg
  have hCount : events.length = r.records.length := replayEvents_length _ _ _ _ _
  have hDisjoint : DisjointWrites live.writes := compileLives_disjoint _ _ _ (by simp [hCount])
  have hLift (w : Write) (hw : w ∈ live.writes) : ∃ d, w.lift = AreaEnvelope.write (point w.key - anchor) d := by
    obtain ⟨d, _, he⟩ := replayWrite_lift keys score (fun x => point x - anchor) right r hw
    exact ⟨d, he⟩
  exact c.sorted_group_upperBucketSites_ofWrites hDisjoint point anchor hLift geometry.distinctX
    geometry.noncollinear live.queries g hg

theorem Cut.replay_upperGroupSites (c : Cut) (keys : Nat) (score : Nat → Option ℝ)
    (point right : Nat → Point) (anchor : Point) (r : Runtime)
    (hX : ∀ u v, u < keys → v < keys → (point u).1 = (point v).1 → u = v)
    (hTurn : ∀ a b d, a < keys → b < keys → d < keys →
      a ≠ b → a ≠ d → b ≠ d → orient (point a) (point b) (point d) ≠ 0) :
    let events := (replayEvents keys score (fun x => point x - anchor) right r).out
    let live := (compileLives r.records.length 0 events).out
    ∀ g ∈ (sortGroups (records c live.writes live.queries)).out, upperGroupSites g := by
  have hKeys : ∀ w ∈ replayAreaWrites keys score point right anchor r, w.key < keys := compileLives_key_bound _ _ _
  exact c.replay_upperGroupSites_ofWrites keys score point right anchor r
    ⟨fun u hu v hv => hX _ _ (hKeys u hu) (hKeys v hv),
      fun u hu a ha b hb => hTurn _ _ _ (hKeys u hu) (hKeys a ha) (hKeys b hb)⟩

end ConvexLean.AreaBuckets
