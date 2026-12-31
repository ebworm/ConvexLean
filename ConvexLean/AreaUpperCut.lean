import ConvexLean.AreaUpperGroups

/-! Exact support answers and their charged cost for an actual sorted cut. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

def cutUpperBatches (builder : UpperHullBuilder) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (good : ∀ g ∈ (sortGroups (records c ws qs)).out, upperGroupSites g) : Counted (List Answer) :=
  let W := recordsFrom (emitTaggedWrite c) ws
  let Q := recordsFrom (emitTaggedQuery c) qs
  let groups := sortGroups (W.out ++ Q.out)
  let answers := runUpperGroups builder groups.out good
  ⟨answers.out, W.steps + Q.steps + 4 * W.out.length + groups.steps + answers.steps + 8⟩

theorem cutUpperBatches_steps (builder : UpperHullBuilder) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (good : ∀ g ∈ (sortGroups (records c ws qs)).out, upperGroupSites g) :
    let W := recordsFrom (emitTaggedWrite c) ws
    let Q := recordsFrom (emitTaggedQuery c) qs
    let R := W.out.length + Q.out.length
    (cutUpperBatches builder c ws qs good).steps ≤
      W.steps + Q.steps + 4 * W.out.length + 144 * (R.log2 + 2) * max 1 R + 48 * R +
        ((builder.factor + 500070) * (R.log2 + 2) + 28) * R + 20 := by
  let W := recordsFrom (emitTaggedWrite c) ws
  let Q := recordsFrom (emitTaggedQuery c) qs
  let R := W.out.length + Q.out.length
  let groups := sortGroups (W.out ++ Q.out)
  have hSpec := sortGroups_spec (W.out ++ Q.out)
  have hCount : groups.out.flatten.length = R := by simpa only [List.length_append] using hSpec.1.length_eq
  have hGroups : ∀ g ∈ groups.out, g.length ≤ R := fun _ hg => (length_le_flatten hg).trans_eq hCount
  have hSolve := runUpperGroups_steps builder groups.out good R hGroups hSpec.2.nonempty
  have hSort : groups.steps ≤ 144 * (R.log2 + 2) * max 1 R + 48 * R + 8 := by
    simpa only [List.length_append] using sortGroups_steps (W.out ++ Q.out)
  rw [hCount] at hSolve
  change W.steps + Q.steps + 4 * W.out.length + groups.steps + (runUpperGroups builder groups.out good).steps + 8 ≤
    W.steps + Q.steps + 4 * W.out.length + 144 * (R.log2 + 2) * max 1 R + 48 * R +
      ((builder.factor + 500070) * (R.log2 + 2) + 28) * R + 20
  omega

theorem cutUpperBatches_query_origin (builder : UpperHullBuilder) (c : Cut) (ws : List Write)
    (qs : List TaggedQuery) (good : ∀ g ∈ (sortGroups (records c ws qs)).out, upperGroupSites g)
    (a : Answer) (ha : a ∈ (cutUpperBatches builder c ws qs good).out) : a.1 ∈ qs := by
  obtain ⟨g, hg, ha⟩ := (runUpperGroups_mem builder _ good _).mp ha
  have hQuery := List.mem_map_of_mem (f := Prod.fst) ha
  rw [runRotatedSupport_queryOrder builder _ _ (good g hg)] at hQuery
  obtain ⟨key, hRecord⟩ := splitItems_query.mp hQuery
  exact ((mem_query_record c ws qs key a.1).mp ((sortGroups_spec _).1.mem_iff.mp
    (List.mem_flatten.mpr ⟨g, hg, hRecord⟩))).1

theorem cutUpperBatches_answer_fits (builder : UpperHullBuilder) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (good : ∀ g ∈ (sortGroups (records c ws qs)).out, upperGroupSites g)
    (hQueries : ∀ q ∈ qs, c.time.Holds q.query.time) (hWrites : ∀ w ∈ ws, c.key.Holds w.key)
    (q : TaggedQuery) (w : Write) (ha : (q, some w) ∈ (cutUpperBatches builder c ws qs good).out) :
    q ∈ qs ∧ w ∈ ws ∧ w.fits q.query := by
  obtain ⟨g, hg, ha⟩ := (runUpperGroups_mem builder _ good _).mp ha
  let data := splitItems g
  have hBest := runRotatedSupport_correct builder data.out.1 data.out.2 (good g hg) (q, some w) ha
  have hWrite : w ∈ data.out.1 := hBest.1
  have hQuery := List.mem_map_of_mem (f := Prod.fst) ha
  rw [runRotatedSupport_queryOrder builder data.out.1 data.out.2 (good g hg)] at hQuery
  obtain ⟨kw, hwk⟩ := splitItems_write.mp hWrite
  obtain ⟨kq, hqk⟩ := splitItems_query.mp hQuery
  have hSpec := sortGroups_spec (records c ws qs)
  have he : kw = kq := orderingKey_injective (hSpec.2.homogeneous g hg _ hwk _ hqk)
  subst kq
  obtain ⟨hq, hQueryKey⟩ := (mem_query_record c ws qs kw q).mp (hSpec.1.mem_iff.mp
    (List.mem_flatten.mpr ⟨g, hg, hqk⟩))
  have hWriteKey := (mem_write_record c ws qs kw w).mp (hSpec.1.mem_iff.mp
    (List.mem_flatten.mpr ⟨g, hg, hwk⟩))
  exact ⟨hq, (c.eligible_iff_bucket (hQueries q hq) hWrites).mp ⟨kw, hQueryKey, hWriteKey⟩⟩

theorem cutUpperBatches_answer_dominates (builder : UpperHullBuilder) (c : Cut) (ws : List Write)
    (qs : List TaggedQuery) (good : ∀ g ∈ (sortGroups (records c ws qs)).out, upperGroupSites g)
    (hWrites : ∀ w ∈ ws, c.key.Holds w.key) (q : TaggedQuery) (hq : q ∈ qs) (hTime : c.time.Holds q.query.time)
    (w : Write) (hw : w ∈ ws) (hFit : w.fits q.query) :
    ∃ best, (q, some best) ∈ (cutUpperBatches builder c ws qs good).out ∧
      value q.query.point w.lift ≤ value q.query.point best.lift := by
  obtain ⟨k, hqk, hwk⟩ := (c.eligible_iff_bucket hTime hWrites).mpr ⟨hw, hFit⟩
  have hSpec := sortGroups_spec (records c ws qs)
  have hQflat := hSpec.1.mem_iff.mpr ((mem_query_record c ws qs k q).mpr ⟨hq, hqk⟩)
  have hWflat := hSpec.1.mem_iff.mpr ((mem_write_record c ws qs k w).mpr hwk)
  obtain ⟨g, hg, hW⟩ := List.mem_flatten.mp hWflat
  obtain ⟨g', hg', hQ⟩ := List.mem_flatten.mp hQflat
  have he := group_eq_of_same_key hSpec.2.ordered hg hg' hW hQ rfl
  subst g'
  let data := splitItems g
  have hWrite : w ∈ data.out.1 := splitItems_write.mpr ⟨k, hW⟩
  have hQuery : q ∈ data.out.2 := splitItems_query.mpr ⟨k, hQ⟩
  let localAnswers := runRotatedSupport builder data.out.1 data.out.2 (good g hg)
  have hMapped : q ∈ localAnswers.out.map Prod.fst := by
    change q ∈ (runRotatedSupport builder data.out.1 data.out.2 (good g hg)).out.map Prod.fst
    rwa [runRotatedSupport_queryOrder builder data.out.1 data.out.2 (good g hg)]
  obtain ⟨⟨q', chosen⟩, ha, he⟩ := List.mem_map.mp hMapped
  change q' = q at he
  subst q'
  have hBest := runRotatedSupport_correct builder data.out.1 data.out.2 (good g hg) (q, chosen) ha
  cases chosen with
  | none => exact (hBest w hWrite).elim
  | some best =>
    exact ⟨best, (runUpperGroups_mem builder _ good _).mpr ⟨g, hg, ha⟩, hBest.2 w hWrite⟩

end
end ConvexLean.AreaBuckets
