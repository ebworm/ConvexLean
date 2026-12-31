import ConvexLean.AreaUpperReplay
import ConvexLean.AreaBestArray

/-! Turn the geometric bucket answers into the original query-indexed winner array. -/
namespace ConvexLean.AreaBuckets

open Cost (Counted)

noncomputable section

def cutUpperWinners (builder : UpperHullBuilder) (c : Cut) (ws : List Write) (qs : List TaggedQuery) (m : ℕ)
    (good : ∀ g ∈ (sortGroups (records c ws qs)).out, upperGroupSites g) : Counted (Vector (Option Write) m) :=
  let batches := cutUpperBatches builder c ws qs good
  let merged := mergeAnswers batches.out (Vector.replicate m none)
  ⟨merged.out, batches.steps + merged.steps + 4 * m + 8⟩

theorem cutUpperWinners_correct (builder : UpperHullBuilder) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (m : ℕ) (good : ∀ g ∈ (sortGroups (records c ws qs)).out, upperGroupSites g)
    (hQueries : ∀ q ∈ qs, c.time.Holds q.query.time) (hWrites : ∀ w ∈ ws, c.key.Holds w.key)
    (hUnique : ∀ q ∈ qs, ∀ r ∈ qs, q.id = r.id → q = r)
    (q : TaggedQuery) (hq : q ∈ qs) (hId : q.id < m) :
    Best q.query.point (fun w => w ∈ ws ∧ w.fits q.query) (cutUpperWinners builder c ws qs m good).out[q.id] :=
  mergeCutAnswers_correct ws qs m (cutUpperBatches builder c ws qs good).out
    (cutUpperBatches_query_origin builder c ws qs good)
    (fun r w hw => (cutUpperBatches_answer_fits builder c ws qs good hQueries hWrites r w hw).2)
    (fun r hr => cutUpperBatches_answer_dominates builder c ws qs good hWrites r hr (hQueries r hr))
    hUnique q hq hId

theorem cutUpperWinners_steps_span (builder : UpperHullBuilder) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (good : ∀ g ∈ (sortGroups (records c ws qs)).out, upperGroupSites g)
    (H m : ℕ) (ht : c.time.height ≤ H) (hk : c.key.height ≤ H) (hEvents : ws.length + qs.length ≤ 2 ^ H) :
    (cutUpperWinners builder c ws qs m good).steps ≤
      (8 * (builder.factor + 500070) + 2100) * ((ws.length + qs.length + 1) * (H + 1) ^ 3) + 4 * m := by
  let Z := (ws.length + qs.length + 1) * (H + 1) ^ 3
  let R := (records c ws qs).length
  let batches := cutUpperBatches builder c ws qs good
  have hRecords : batches.out.length ≤ R := by
    change (runUpperGroups builder (sortGroups (records c ws qs)).out good).out.length ≤ R
    exact (runUpperGroups_length builder _ good).trans_eq (sortGroups_spec (records c ws qs)).1.length_eq
  have hWidth : recordWidth c ≤ (H + 1) ^ 3 := calc
    _ ≤ (H + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (Nat.succ_le_succ ht) (Nat.succ_le_succ hk)
    _ ≤ _ := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hLeft := (recordsFrom_bound (emitTaggedWrite c) ws (2 * recordWidth c) (148 * recordWidth c)
    (fun w _ => (emitTaggedWrite_bound c w).1) (fun w _ => (emitTaggedWrite_bound c w).2)).1
  have hRight := (recordsFrom_bound (emitTaggedQuery c) qs (2 * recordWidth c) (148 * recordWidth c)
    (fun q _ => (emitTaggedQuery_bound c q).1) (fun q _ => (emitTaggedQuery_bound c q).2)).1
  have hR : R ≤ 2 * Z := calc
    _ ≤ ws.length * (2 * recordWidth c) + qs.length * (2 * recordWidth c) := by
      simp only [R, List.length_append]; exact Nat.add_le_add hLeft hRight
    _ = (ws.length + qs.length) * (2 * recordWidth c) := by rw [Nat.add_mul]
    _ ≤ (ws.length + qs.length + 1) * (2 * (H + 1) ^ 3) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ hWidth)
    _ = _ := by unfold Z; ring
  have hSpan := chargeCutBatches_span (builder.factor + 500070) batches.steps c ws qs H ht hk hEvents
    (cutUpperBatches_steps builder c ws qs good)
  have hZ : 0 < Z := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  have hSpan' : batches.steps ≤ (8 * (builder.factor + 500070) + 2000) * Z := by
    simpa only [Z, Nat.mul_assoc] using hSpan
  change batches.steps + (mergeAnswers batches.out (Vector.replicate m none)).steps + 4 * m + 8 ≤
    (8 * (builder.factor + 500070) + 2100) * Z + 4 * m
  rw [mergeAnswers_steps, Nat.add_mul]
  rw [Nat.add_mul] at hSpan'
  omega

end
end ConvexLean.AreaBuckets
