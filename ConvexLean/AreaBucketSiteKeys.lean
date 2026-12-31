import ConvexLean.AreaBucketGeometry
import ConvexLean.AreaBatchSemantics
import ConvexLean.AreaLocationBackend

/-! The actual sorted groups inherit an injective projected coordinate
from the input ranks of their writes. -/

noncomputable section

namespace ConvexLean.AreaBuckets

theorem Cut.sorted_group_coordinate_injective (c : Cut) {ws : List Write} (hDisjoint : DisjointWrites ws)
    (point : Nat → Point) (anchor : Point)
    (hLift : ∀ w ∈ ws, ∃ score, w.lift = AreaEnvelope.write (point w.key - anchor) score)
    (hX : ∀ u ∈ ws, ∀ v ∈ ws, (point u.key).1 = (point v.key).1 → u.key = v.key)
    (qs : List TaggedQuery) (g : List Item)
    (hg : g ∈ (sortGroups ((recordsFrom (emitTaggedWrite c) ws).out ++
      (recordsFrom (emitTaggedQuery c) qs).out)).out) :
    Set.InjOn (fun z : AreaEnvelope.Lift => z.1.2) (liftedSites (splitItems g).out.1) := by
  obtain ⟨k, hGroup⟩ := c.sorted_group_writes ws qs g hg
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hXCoord
  have huIn := hGroup u hu
  have hvIn := hGroup v hv
  have huOrig := (List.mem_filter.mp huIn).1
  have hvOrig := (List.mem_filter.mp hvIn).1
  obtain ⟨a, hA⟩ := hLift u huOrig
  obtain ⟨b, hB⟩ := hLift v hvOrig
  rw [hA, hB] at hXCoord
  change (point u.key).1 - anchor.1 = (point v.key).1 - anchor.1 at hXCoord
  have hKey := hX u huOrig v hvOrig (by linarith only [hXCoord])
  exact congrArg Write.lift (c.distinct_keys_in_bucket hDisjoint k huIn hvIn hKey)

theorem compileLives_writes_nodup {keys : Nat} (stop base : Nat) (es : List (AreaEvent keys)) :
    (compileLives stop base es).out.writes.Nodup := by
  induction es generalizing base with
  | nil => simp [compileLives]
  | cons e tail ih =>
    cases e with
    | discard => exact ih (base + 1)
    | query id lo hi q => exact ih (base + 1)
    | write x payload =>
      cases payload with
      | none => exact ih (base + 1)
      | some z =>
        obtain ⟨id, lift⟩ := z
        simp only [compileLives, timeWrite, List.singleton_append, List.nodup_cons]
        refine ⟨?_, ih (base + 1)⟩
        intro hMem
        obtain ⟨before, after, y, tag, point, _, he⟩ :=
          (compileLives_write_origin stop (base + 1) tail _).mp hMem
        have hStart := congrArg Write.start he
        change base = base + 1 + before.length at hStart
        omega

end ConvexLean.AreaBuckets
