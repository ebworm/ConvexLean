import ConvexLean.AreaBatch

/-! The sorted batch code returns only eligible writes. Every eligible
write is dominated by an answer in the query's shared bucket. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open AreaBlocks (Key)
open AreaEnvelope (value)

theorem splitItems_write {g : List Item} {w : Write} :
    w ∈ (splitItems g).out.1 ↔ ∃ k, (⟨k, .inl w⟩ : Item) ∈ g := by
  induction g with
  | nil => simp [splitItems]
  | cons a as ih =>
    rcases a with ⟨key, id⟩
    cases id <;> simp [splitItems, ih, exists_or]

theorem splitItems_query {g : List Item} {q : TaggedQuery} :
    q ∈ (splitItems g).out.2 ↔ ∃ k, (⟨k, .inr q⟩ : Item) ∈ g := by
  induction g with
  | nil => simp [splitItems]
  | cons a as ih =>
    rcases a with ⟨key, id⟩
    cases id <;> simp [splitItems, ih, exists_or]

abbrev records (c : Cut) (ws : List Write) (qs : List TaggedQuery) : List Item :=
  (recordsFrom (emitTaggedWrite c) ws).out ++ (recordsFrom (emitTaggedQuery c) qs).out

theorem mem_write_record (c : Cut) (ws : List Write) (qs : List TaggedQuery) (k : Key) (w : Write) :
    (⟨k, .inl w⟩ : Item) ∈ records c ws qs ↔ w ∈ c.writesAt ws k := by
  simp [records, recordsFrom_out, emitTaggedWrite, emitTaggedQuery, AreaBlocks.runWriteKeys_out, Cut.writesAt]
  intro _
  exact ⟨fun ⟨a, b, h, he⟩ => he ▸ h, fun h => ⟨k.1, k.2, h, rfl⟩⟩

theorem mem_query_record (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (k : Key) (q : TaggedQuery) : (⟨k, .inr q⟩ : Item) ∈ records c ws qs ↔ q ∈ qs ∧ k ∈ c.queryAt q.query := by
  simp [records, recordsFrom_out, emitTaggedWrite, emitTaggedQuery, AreaBlocks.runQueryKeys_out, Cut.queryAt]
  intro _
  exact ⟨fun ⟨a, b, h, he⟩ => he ▸ h, fun h => ⟨k.1, k.2, h, rfl⟩⟩

theorem Cut.sorted_group_writes (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (g : List Item)
    (hg : g ∈ (sortGroups ((recordsFrom (emitTaggedWrite c) ws).out ++
      (recordsFrom (emitTaggedQuery c) qs).out)).out) :
    ∃ k, ∀ w ∈ (splitItems g).out.1, w ∈ c.writesAt ws k := by
  have hSpec := sortGroups_spec (records c ws qs)
  cases g with
  | nil => exact (hSpec.2.nonempty hg).elim
  | cons a tail =>
    refine ⟨a.key, ?_⟩
    intro w hw
    obtain ⟨k, hk⟩ := splitItems_write.mp hw
    have he : k = a.key := orderingKey_injective
      (hSpec.2.homogeneous (a :: tail) hg _ hk a List.mem_cons_self)
    subst k
    exact (mem_write_record c ws qs a.key w).mp (hSpec.1.mem_iff.mp (List.mem_flatten.mpr ⟨_, hg, hk⟩))

theorem group_eq_of_same_key {groups : List (List Item)}
    (hOrder : groups.Pairwise (fun a b => ∀ a' ∈ a, ∀ b' ∈ b, orderingKey a'.key < orderingKey b'.key))
    {g h : List Item} (hg : g ∈ groups) (hh : h ∈ groups)
    {a b : Item} (ha : a ∈ g) (hb : b ∈ h) (hk : a.key = b.key) : g = h := by
  induction groups with
  | nil => simp at hg
  | cons group tail ih =>
    obtain ⟨hFirst, hTail⟩ := List.pairwise_cons.mp hOrder
    rcases List.mem_cons.mp hg with hgHead | hgTail <;> rcases List.mem_cons.mp hh with hhHead | hhTail
    · exact hgHead.trans hhHead.symm
    · exact ((hFirst h hhTail a (hgHead ▸ ha) b hb).ne (congrArg orderingKey hk)).elim
    · exact ((hFirst g hgTail b (hhHead ▸ hb) a ha).ne (congrArg orderingKey hk.symm)).elim
    · exact ih hTail hgTail hhTail

private theorem cutBatches_out (B : SupportBatch) (c : Cut) (ws : List Write) (qs : List TaggedQuery) :
    (cutBatches B c ws qs).out = (sortGroups (records c ws qs)).out.flatMap fun g =>
      (B.run (splitItems g).out.1 (splitItems g).out.2).out :=
  runGroups_out B (sortGroups (records c ws qs)).out

theorem cutBatches_query_origin (B : SupportBatch) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (a : Answer) (ha : a ∈ (cutBatches B c ws qs).out) : a.1 ∈ qs := by
  rw [cutBatches_out] at ha
  obtain ⟨g, hg, ha⟩ := List.mem_flatMap.mp ha
  have hQ := List.mem_map_of_mem (f := Prod.fst) ha
  rw [B.queryOrder] at hQ
  obtain ⟨k, hk⟩ := splitItems_query.mp hQ
  have hFlat := List.mem_flatten.mpr ⟨g, hg, hk⟩
  exact ((mem_query_record c ws qs k a.1).mp ((sortGroups_spec _).1.mem_iff.mp hFlat)).1

theorem cutBatches_answer_fits (B : SupportBatch) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (hQueries : ∀ q ∈ qs, c.time.Holds q.query.time) (hWrites : ∀ w ∈ ws, c.key.Holds w.key)
    (q : TaggedQuery) (w : Write) (ha : (q, some w) ∈ (cutBatches B c ws qs).out) : w ∈ ws ∧ w.fits q.query := by
  have hOrigin := cutBatches_query_origin B c ws qs _ ha
  rw [cutBatches_out] at ha
  obtain ⟨g, hg, ha⟩ := List.mem_flatMap.mp ha
  let data := splitItems g
  have hBest := B.correct data.out.1 data.out.2 (q, some w) ha
  have hw : w ∈ data.out.1 := hBest.1
  have hQ := List.mem_map_of_mem (f := Prod.fst) ha
  rw [B.queryOrder] at hQ
  obtain ⟨kw, hwk⟩ := splitItems_write.mp hw
  obtain ⟨kq, hqk⟩ := splitItems_query.mp hQ
  have hSpec := sortGroups_spec (records c ws qs)
  have hOrder := hSpec.2.homogeneous g hg _ hwk _ hqk
  have hEq : kw = kq := orderingKey_injective hOrder
  subst kq
  obtain ⟨_, hQueryKey⟩ := (mem_query_record c ws qs kw q).mp (hSpec.1.mem_iff.mp
    (List.mem_flatten.mpr ⟨g, hg, hqk⟩))
  have hWriteKey := (mem_write_record c ws qs kw w).mp (hSpec.1.mem_iff.mp
    (List.mem_flatten.mpr ⟨g, hg, hwk⟩))
  exact (c.eligible_iff_bucket (hQueries q hOrigin) hWrites).mp ⟨kw, hQueryKey, hWriteKey⟩

theorem cutBatches_answer_dominates (B : SupportBatch) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (hWrites : ∀ w ∈ ws, c.key.Holds w.key) (q : TaggedQuery) (hq : q ∈ qs) (hTime : c.time.Holds q.query.time)
    (w : Write) (hw : w ∈ ws) (hFit : w.fits q.query) :
    ∃ best, (q, some best) ∈ (cutBatches B c ws qs).out ∧ value q.query.point w.lift ≤ value q.query.point best.lift := by
  obtain ⟨k, hqk, hwk⟩ := (c.eligible_iff_bucket hTime hWrites).mpr ⟨hw, hFit⟩
  have hSpec := sortGroups_spec (records c ws qs)
  have hQflat := hSpec.1.mem_iff.mpr ((mem_query_record c ws qs k q).mpr ⟨hq, hqk⟩)
  have hWflat := hSpec.1.mem_iff.mpr ((mem_write_record c ws qs k w).mpr hwk)
  obtain ⟨g, hg, hgW⟩ := List.mem_flatten.mp hWflat
  obtain ⟨g', hg', hgQ⟩ := List.mem_flatten.mp hQflat
  have he := group_eq_of_same_key hSpec.2.ordered hg hg' hgW hgQ rfl
  subst g'
  let data := splitItems g
  have hWrite : w ∈ data.out.1 := splitItems_write.mpr ⟨k, hgW⟩
  have hQuery : q ∈ data.out.2 := splitItems_query.mpr ⟨k, hgQ⟩
  have hMapped : q ∈ (B.run data.out.1 data.out.2).out.map Prod.fst := by rwa [B.queryOrder]
  obtain ⟨⟨q', chosen⟩, ha, he⟩ := List.mem_map.mp hMapped
  change q' = q at he
  subst q'
  have hBest := B.correct data.out.1 data.out.2 (q, chosen) ha
  cases chosen with
  | none => exact (hBest w hWrite).elim
  | some best =>
    refine ⟨best, ?_, hBest.2 w hWrite⟩
    rw [cutBatches_out]
    exact List.mem_flatMap.mpr ⟨g, hg, ha⟩

end ConvexLean.AreaBuckets
