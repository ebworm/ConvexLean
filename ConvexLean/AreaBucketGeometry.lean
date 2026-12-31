import ConvexLean.AreaLifetimes
import ConvexLean.AreaPlane
import ConvexLean.AreaBatchSemantics

/-! The chronological replay gives one live write per key in each bucket.
The projected lifts inherit the orientation of their distinct input keys. -/

noncomputable section

namespace ConvexLean.AreaBuckets

private theorem nextTime_le_stop {keys : Nat} (stop base : Nat) (x : Fin keys)
    (es : List (AreaEvent keys)) (hRoom : base + es.length ≤ stop) :
    nextTime stop x base es ≤ stop := by
  induction es generalizing base with
  | nil => exact le_rfl
  | cons e es ih =>
    have hTail := ih (base + 1) (by simp only [List.length_cons] at hRoom; omega)
    cases e with
    | write y state =>
      by_cases he : y = x
      · simp only [nextTime, if_pos he]
        omega
      · simpa only [nextTime, if_neg he] using hTail
    | query id lo hi point => exact hTail
    | discard => exact hTail

theorem compileLives_disjoint {keys : Nat} (stop base : Nat) (es : List (AreaEvent keys))
    (hRoom : base + es.length ≤ stop) : DisjointWrites (compileLives stop base es).out.writes := by
  have ordered (w v : Write) (hw : w ∈ (compileLives stop base es).out.writes)
      (hv : v ∈ (compileLives stop base es).out.writes) (hNe : w ≠ v) (hKey : w.key = v.key)
      (hOrder : w.start ≤ v.start) (t : Nat) (ht : v.start ≤ t) (hEnd : t < w.stop) : False := by
    obtain ⟨pre, tail, x, id, lift, he, rfl⟩ := (compileLives_write_origin stop base es w).mp hw
    obtain ⟨pre', tail', y, id', lift', he', rfl⟩ := (compileLives_write_origin stop base es v).mp hv
    have hxy : x = y := Fin.ext hKey
    subst y
    have hDrop : es.drop pre.length = .write x (some (id, lift)) :: tail := by
      rw [he]
      simp
    have hDrop' : es.drop pre'.length = .write x (some (id', lift')) :: tail' := by
      rw [he']
      simp
    have hEarlier : pre.length < pre'.length := by
      by_contra! hSame
      change base + pre.length ≤ base + pre'.length at hOrder
      have hLen : pre.length = pre'.length := by omega
      rw [hLen, hDrop'] at hDrop
      obtain ⟨hEvent, hTail⟩ := List.cons.inj hDrop
      obtain ⟨_, hPayload⟩ := AreaEvent.write.inj hEvent
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hPayload)
      subst tail'
      apply hNe
      simp only [hLen]
    have hRoomTail : base + pre.length + 1 + tail.length ≤ stop := by
      rw [he, List.length_append, List.length_cons] at hRoom
      omega
    have htStop : t < stop := hEnd.trans_le (nextTime_le_stop stop _ x tail hRoomTail)
    have hBefore := (nextTime_gt stop _ t x tail htStop).mp hEnd
    have hTail : es.drop (pre.length + 1) = tail := by
      rw [← List.drop_drop, hDrop]
      rfl
    have hAt' : es[pre'.length]? = some (.write x (some (id', lift'))) := by
      rw [he']
      simp
    have hAt : tail[pre'.length - (pre.length + 1)]? = some (.write x (some (id', lift'))) := by
      rw [← hTail, List.getElem?_drop, Nat.add_sub_of_le (Nat.succ_le_of_lt hEarlier)]
      exact hAt'
    have hBad := hBefore _ _ _ hAt rfl
    change base + pre'.length ≤ t at ht
    omega
  intro w hw v hv hNe hKey t hStart hStop hStart' hStop'
  rcases le_total w.start v.start with h | h
  · exact ordered w v hw hv hNe hKey h t hStart' hStop
  · exact ordered v w hv hw hNe.symm hKey.symm h t hStart hStop'

theorem compileLives_key_bound {keys : Nat} (stop base : Nat) (es : List (AreaEvent keys))
    (w : Write) (hw : w ∈ (compileLives stop base es).out.writes) : w.key < keys := by
  obtain ⟨_, _, x, _, _, _, rfl⟩ := (compileLives_write_origin stop base es w).mp hw
  exact x.isLt

theorem Cut.bucket_projected_orientation (c : Cut) {ws : List Write} (hDisjoint : DisjointWrites ws)
    (point : Nat → Point) (anchor : Point)
    (hLift : ∀ w ∈ ws, ∃ score, w.lift = AreaEnvelope.write (point w.key - anchor) score)
    {keys : Nat} (hKey : ∀ w ∈ ws, w.key < keys)
    (hTurn : ∀ a b d, a < keys → b < keys → d < keys →
      a ≠ b → a ≠ d → b ≠ d → orient (point a) (point b) (point d) ≠ 0)
    (k : AreaBlocks.Key) {u v w : Write} (hu : u ∈ c.writesAt ws k) (hv : v ∈ c.writesAt ws k)
    (hw : w ∈ c.writesAt ws k) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    orient u.lift.1 v.lift.1 w.lift.1 ≠ 0 := by
  have hu' := (List.mem_filter.mp hu).1
  have hv' := (List.mem_filter.mp hv).1
  have hw' := (List.mem_filter.mp hw).1
  obtain ⟨a, ha⟩ := hLift u hu'
  obtain ⟨b, hb⟩ := hLift v hv'
  obtain ⟨d, hd⟩ := hLift w hw'
  rw [ha, hb, hd, AreaEnvelope.write_projected_orientation]
  exact hTurn u.key v.key w.key (hKey u hu') (hKey v hv') (hKey w hw')
    (fun h => huv (c.distinct_keys_in_bucket hDisjoint k hu hv h))
    (fun h => huw (c.distinct_keys_in_bucket hDisjoint k hu hw h))
    (fun h => hvw (c.distinct_keys_in_bucket hDisjoint k hv hw h))

theorem Cut.sorted_group_projected_orientation (c : Cut) {ws : List Write} (hDisjoint : DisjointWrites ws)
    (point : Nat → Point) (anchor : Point)
    (hLift : ∀ w ∈ ws, ∃ score, w.lift = AreaEnvelope.write (point w.key - anchor) score)
    {keys : Nat} (hKey : ∀ w ∈ ws, w.key < keys)
    (hTurn : ∀ a b d, a < keys → b < keys → d < keys →
      a ≠ b → a ≠ d → b ≠ d → orient (point a) (point b) (point d) ≠ 0)
    (qs : List TaggedQuery) (g : List Item)
    (hg : g ∈ (sortGroups ((recordsFrom (emitTaggedWrite c) ws).out ++
      (recordsFrom (emitTaggedQuery c) qs).out)).out)
    {u v w : Write} (hu : u ∈ (splitItems g).out.1) (hv : v ∈ (splitItems g).out.1)
    (hw : w ∈ (splitItems g).out.1) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    orient u.lift.1 v.lift.1 w.lift.1 ≠ 0 := by
  obtain ⟨k, hGroup⟩ := c.sorted_group_writes ws qs g hg
  exact c.bucket_projected_orientation hDisjoint point anchor hLift hKey hTurn k
    (hGroup u hu) (hGroup v hv) (hGroup w hw) huv huw hvw

end ConvexLean.AreaBuckets
