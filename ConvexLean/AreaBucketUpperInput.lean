import ConvexLean.AreaBucketSiteKeys
import ConvexLean.AreaUpperHullOutput

/-! Rotate lifted bucket sites so that their inherited distinct coordinate is horizontal. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope

noncomputable section

def rotateBucketPoint (q : Point) : Point := (q.2, -q.1)

def unrotateBucketPoint (q : Point) : Point := (-q.2, q.1)

def rotateBucketWrite (w : Write) : Write := { w with lift := (rotateBucketPoint w.lift.1, w.lift.2) }

def unrotateBucketWrite (w : Write) : Write := { w with lift := (unrotateBucketPoint w.lift.1, w.lift.2) }

@[simp] theorem unrotateBucketPoint_rotate (q : Point) : unrotateBucketPoint (rotateBucketPoint q) = q := by
  rcases q with ⟨x, y⟩
  simp [unrotateBucketPoint, rotateBucketPoint]

@[simp] theorem unrotateBucketWrite_rotate (w : Write) : unrotateBucketWrite (rotateBucketWrite w) = w := by
  cases w
  simp only [rotateBucketWrite, unrotateBucketWrite, unrotateBucketPoint_rotate, Prod.mk.eta]

theorem rotateBucketPoint_orient (u v w : Point) :
    orient (rotateBucketPoint u) (rotateBucketPoint v) (rotateBucketPoint w) = orient u v w := by
  unfold orient rotateBucketPoint
  ring

theorem rotateBucketWrite_value (w : Write) (q : Point) :
    value (rotateBucketPoint q) (rotateBucketWrite w).lift = value q w.lift := by
  unfold value rotateBucketWrite rotateBucketPoint
  dsimp only
  ring

structure UpperBucketSites (ws : List Write) : Prop where
  distinctX : Set.InjOn (fun z : Lift => z.1.1) (liftedSites ws)
  noncollinear : ∀ u ∈ liftedSites ws, ∀ a ∈ liftedSites ws, ∀ b ∈ liftedSites ws,
    a ≠ u → b ≠ u → a ≠ b → orient u.1 a.1 b.1 ≠ 0

theorem UpperBucketSites.distinctSlope {ws : List Write} (good : UpperBucketSites ws) :
    Set.InjOn Prod.fst (liftedSites ws) := by
  intro u hu v hv eq
  exact good.distinctX hu hv (congrArg Prod.fst eq)

theorem Cut.sorted_group_upperBucketSites_ofWrites (c : Cut) {ws : List Write} (hDisjoint : DisjointWrites ws)
    (point : Nat → Point) (anchor : Point)
    (hLift : ∀ w ∈ ws, ∃ score, w.lift = AreaEnvelope.write (point w.key - anchor) score)
    (hX : ∀ u ∈ ws, ∀ v ∈ ws, (point u.key).1 = (point v.key).1 → u.key = v.key)
    (hTurn : ∀ u ∈ ws, ∀ a ∈ ws, ∀ b ∈ ws,
      u.key ≠ a.key → u.key ≠ b.key → a.key ≠ b.key → orient (point u.key) (point a.key) (point b.key) ≠ 0)
    (qs : List TaggedQuery) (g : List Item)
    (hg : g ∈ (sortGroups ((recordsFrom (emitTaggedWrite c) ws).out ++
      (recordsFrom (emitTaggedQuery c) qs).out)).out) :
    UpperBucketSites ((splitItems g).out.1.map rotateBucketWrite) := by
  have hCoordinate := c.sorted_group_coordinate_injective hDisjoint point anchor hLift hX qs g hg
  constructor
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hEq
    obtain ⟨u, huo, rfl⟩ := List.mem_map.mp hu
    obtain ⟨v, hvo, rfl⟩ := List.mem_map.mp hv
    have hz := hCoordinate ⟨u, huo, rfl⟩ ⟨v, hvo, rfl⟩ hEq
    exact congrArg (fun p : Lift => (rotateBucketPoint p.1, p.2)) hz
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hau hbu hab
    obtain ⟨u, huOriginal, rfl⟩ := List.mem_map.mp hu
    obtain ⟨a, haOriginal, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, hbOriginal, rfl⟩ := List.mem_map.mp hb
    change orient (rotateBucketPoint u.lift.1) (rotateBucketPoint a.lift.1) (rotateBucketPoint b.lift.1) ≠ 0
    rw [rotateBucketPoint_orient]
    obtain ⟨k, hGroup⟩ := c.sorted_group_writes ws qs g hg
    have hu := hGroup u huOriginal
    have ha := hGroup a haOriginal
    have hb := hGroup b hbOriginal
    have hU := (List.mem_filter.mp hu).1
    have hA := (List.mem_filter.mp ha).1
    have hB := (List.mem_filter.mp hb).1
    obtain ⟨du, hLiftU⟩ := hLift u hU
    obtain ⟨da, hLiftA⟩ := hLift a hA
    obtain ⟨db, hLiftB⟩ := hLift b hB
    rw [hLiftU, hLiftA, hLiftB, AreaEnvelope.write_projected_orientation]
    exact hTurn u hU a hA b hB
      (fun h => hau (congrArg (Write.lift ∘ rotateBucketWrite) (c.distinct_keys_in_bucket hDisjoint k hu ha h).symm))
      (fun h => hbu (congrArg (Write.lift ∘ rotateBucketWrite) (c.distinct_keys_in_bucket hDisjoint k hu hb h).symm))
      (fun h => hab (congrArg (Write.lift ∘ rotateBucketWrite) (c.distinct_keys_in_bucket hDisjoint k ha hb h)))

theorem Cut.sorted_group_upperBucketSites (c : Cut) {ws : List Write} (hDisjoint : DisjointWrites ws)
    (point : Nat → Point) (anchor : Point)
    (hLift : ∀ w ∈ ws, ∃ score, w.lift = AreaEnvelope.write (point w.key - anchor) score)
    (hX : ∀ u ∈ ws, ∀ v ∈ ws, (point u.key).1 = (point v.key).1 → u.key = v.key)
    {keys : Nat} (hKey : ∀ w ∈ ws, w.key < keys)
    (hTurn : ∀ a b d, a < keys → b < keys → d < keys →
      a ≠ b → a ≠ d → b ≠ d → orient (point a) (point b) (point d) ≠ 0)
    (qs : List TaggedQuery) (g : List Item)
    (hg : g ∈ (sortGroups ((recordsFrom (emitTaggedWrite c) ws).out ++
      (recordsFrom (emitTaggedQuery c) qs).out)).out) :
    UpperBucketSites ((splitItems g).out.1.map rotateBucketWrite) :=
  c.sorted_group_upperBucketSites_ofWrites hDisjoint point anchor hLift hX
    (fun u hu a ha b hb => hTurn u.key a.key b.key (hKey u hu) (hKey a ha) (hKey b hb)) qs g hg

end
end ConvexLean.AreaBuckets
