import ConvexLean.AreaBatchSemantics
import ConvexLean.AreaBatchRates

/-! Merge bucket answers in one pass into a query-indexed array, preserving
the maximizing write and adding only linear work in the output records. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open Cost (Counted)
open AreaEnvelope (value)

def betterWrite (q : Point) : Option Write → Option Write → Option Write
  | none, w => w
  | w, none => w
  | some a, some b => if value q a.lift ≤ value q b.lift then some b else some a

theorem best_union {q : Point} {A B : Write → Prop} {a b : Option Write}
    (ha : Best q A a) (hb : Best q B b) : Best q (fun w => A w ∨ B w) (betterWrite q a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact fun w h => h.elim (ha w) (hb w)
    | some w => exact ⟨Or.inr hb.1, fun v hv => hb.2 v (hv.resolve_left (ha v))⟩
  | some a =>
    cases b with
    | none => exact ⟨Or.inl ha.1, fun v hv => ha.2 v (hv.resolve_right (hb v))⟩
    | some b =>
      by_cases h : value q a.lift ≤ value q b.lift
      · simp only [betterWrite, ite_eq_left h]
        exact ⟨Or.inr hb.1, fun w hw => hw.elim (fun hA => (ha.2 w hA).trans h) (hb.2 w)⟩
      · simp only [betterWrite, ite_eq_right h]
        exact ⟨Or.inl ha.1, fun w hw => hw.elim (ha.2 w) (fun hB => (hb.2 w hB).trans (le_of_not_ge h))⟩

theorem best_congr_of_iff {q : Point} {A B : Write → Prop} {x : Option Write}
    (h : ∀ w, A w ↔ B w) (hx : Best q A x) : Best q B x := by
  cases x with
  | none => exact fun w hw => hx w ((h w).mpr hw)
  | some x => exact ⟨(h x).mp hx.1, fun w hw => hx.2 w ((h w).mpr hw)⟩

private def postAnswer {m : Nat} (a : Answer) (table : Vector (Option Write) m) : Vector (Option Write) m :=
  if h : a.1.id < m then
    table.set a.1.id (betterWrite a.1.query.point a.2 table[a.1.id])
  else table

def mergeAnswers {m : Nat} : List Answer → Vector (Option Write) m → Counted (Vector (Option Write) m)
  | [], table => ⟨table, 4⟩
  | a :: as, table =>
    let rest := mergeAnswers as table
    ⟨postAnswer a rest.out, rest.steps + 32⟩

theorem mergeAnswers_steps {m : Nat} (as : List Answer) (table : Vector (Option Write) m) :
    (mergeAnswers as table).steps = 32 * as.length + 4 := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [mergeAnswers, ih, List.length_cons, Nat.mul_succ]

def recorded (q : TaggedQuery) (as : List Answer) (w : Write) : Prop :=
  ∃ a ∈ as, a.1.id = q.id ∧ a.2 = some w

theorem mergeAnswers_correct {m : Nat} (q : TaggedQuery) (hq : q.id < m) (as : List Answer)
    (hPoints : ∀ a ∈ as, a.1.id = q.id → a.1.query.point = q.query.point)
    (table : Vector (Option Write) m) (p : Write → Prop)
    (hTable : Best q.query.point p table[q.id]) :
    Best q.query.point (fun w => recorded q as w ∨ p w) (mergeAnswers as table).out[q.id] := by
  induction as with
  | nil => simpa [mergeAnswers, recorded] using hTable
  | cons a as ih =>
    have hTail := ih (fun b hb => hPoints b (List.mem_cons_of_mem _ hb))
    by_cases he : a.1.id = q.id
    · have ha : a.1.id < m := he.symm ▸ hq
      have hPoint := hPoints a List.mem_cons_self he
      have hSingle : Best q.query.point (fun w => a.2 = some w) a.2 := by
        cases e : a.2 with
        | none => simp [Best]
        | some x => simp [Best]
      have hRead : (mergeAnswers (a :: as) table).out[q.id] =
          betterWrite q.query.point a.2 (mergeAnswers as table).out[q.id] := by
        simp only [mergeAnswers, postAnswer, dite_eq_left ha, ← he, Vector.getElem_set_self, hPoint]
      rw [hRead]
      apply best_congr_of_iff _ (best_union hSingle hTail)
      intro w
      simp only [recorded, List.mem_cons, or_and_right, exists_or, exists_eq_left, he, true_and]
      exact or_assoc.symm
    · have hRead : (mergeAnswers (a :: as) table).out[q.id] = (mergeAnswers as table).out[q.id] := by
        by_cases ha : a.1.id < m
        · simp only [mergeAnswers, postAnswer, dite_eq_left ha, Vector.getElem_set_ne ha hq he]
        · simp only [mergeAnswers, postAnswer, dite_eq_right ha]
      rw [hRead]
      apply best_congr_of_iff _ hTail
      intro w
      simp [recorded, List.mem_cons, or_and_right, exists_or, he]

def cutWinners (B : SupportBatch) (c : Cut) (ws : List Write) (qs : List TaggedQuery) (m : Nat) :
    Counted (Vector (Option Write) m) :=
  let batches := cutBatches B c ws qs
  let output := mergeAnswers batches.out (Vector.replicate m none)
  ⟨output.out, batches.steps + output.steps + 4 * m + 8⟩

theorem mergeCutAnswers_correct (ws : List Write) (qs : List TaggedQuery) (m : Nat) (as : List Answer)
    (hOrigin : ∀ a ∈ as, a.1 ∈ qs)
    (hFits : ∀ q w, (q, some w) ∈ as → w ∈ ws ∧ w.fits q.query)
    (hDominates : ∀ q ∈ qs, ∀ w ∈ ws, w.fits q.query →
      ∃ best, (q, some best) ∈ as ∧ value q.query.point w.lift ≤ value q.query.point best.lift)
    (hUnique : ∀ q ∈ qs, ∀ r ∈ qs, q.id = r.id → q = r)
    (q : TaggedQuery) (hq : q ∈ qs) (hId : q.id < m) :
    Best q.query.point (fun w => w ∈ ws ∧ w.fits q.query) (mergeAnswers as (Vector.replicate m none)).out[q.id] := by
  have hPoints : ∀ a ∈ as, a.1.id = q.id → a.1.query.point = q.query.point :=
    fun a ha he => congrArg (fun r => r.query.point) (hUnique _ (hOrigin a ha) q hq he)
  have hRes : Best q.query.point (fun w => recorded q as w) (mergeAnswers as (Vector.replicate m none)).out[q.id] := by
    have hInitial : Best q.query.point (fun _ => False) (Vector.replicate m none)[q.id] := by simp [Best]
    simpa only [or_false] using mergeAnswers_correct q hId as hPoints _ _ hInitial
  have hSound (w : Write) (h : recorded q as w) : w ∈ ws ∧ w.fits q.query := by
    obtain ⟨⟨r, chosen⟩, hr, he, hChoice⟩ := h
    have hEq := hUnique r (hOrigin _ hr) q hq he
    subst r
    change chosen = some w at hChoice
    subst chosen
    exact hFits q w hr
  have hComplete (w : Write) (hw : w ∈ ws) (hFit : w.fits q.query) :
      ∃ best, recorded q as best ∧ value q.query.point w.lift ≤ value q.query.point best.lift := by
    obtain ⟨best, hAns, hVal⟩ := hDominates q hq w hw hFit
    exact ⟨best, ⟨(q, some best), hAns, rfl, rfl⟩, hVal⟩
  cases h : (mergeAnswers as (Vector.replicate m none)).out[q.id] with
  | none =>
    rw [h] at hRes
    rintro w ⟨hw, hFit⟩
    obtain ⟨a, ha, _⟩ := hComplete w hw hFit
    exact hRes a ha
  | some w =>
    rw [h] at hRes
    refine ⟨hSound w hRes.1, ?_⟩
    rintro a ⟨ha, hFit⟩
    obtain ⟨best, hb, hVal⟩ := hComplete a ha hFit
    exact hVal.trans (hRes.2 best hb)

theorem cutWinners_correct (B : SupportBatch) (c : Cut) (ws : List Write) (qs : List TaggedQuery) (m : Nat)
    (hQueries : ∀ q ∈ qs, c.time.Holds q.query.time) (hWrites : ∀ w ∈ ws, c.key.Holds w.key)
    (hUnique : ∀ q ∈ qs, ∀ r ∈ qs, q.id = r.id → q = r)
    (q : TaggedQuery) (hq : q ∈ qs) (hId : q.id < m) :
    Best q.query.point (fun w => w ∈ ws ∧ w.fits q.query) (cutWinners B c ws qs m).out[q.id] :=
  mergeCutAnswers_correct ws qs m (cutBatches B c ws qs).out
    (cutBatches_query_origin B c ws qs) (cutBatches_answer_fits B c ws qs hQueries hWrites)
    (fun r hr => cutBatches_answer_dominates B c ws qs hWrites r hr (hQueries r hr)) hUnique q hq hId

private theorem runGroups_length (B : SupportBatch) (gs : List (List Item)) :
    (runGroups B gs).out.length ≤ gs.flatten.length := by
  induction gs with
  | nil => simp [runGroups]
  | cons g gs ih =>
    have he := congrArg List.length (B.queryOrder (splitItems g).out.1 (splitItems g).out.2)
    simp only [List.length_map] at he
    have h := (splitItems_spec g).1
    simp only [runGroups, List.length_append, List.flatten_cons, he]
    omega

theorem cutWinners_steps_span (B : SupportBatch) (c : Cut) (ws : List Write) (qs : List TaggedQuery)
    (H m : Nat) (ht : c.time.height ≤ H) (hk : c.key.height ≤ H) (hEvents : ws.length + qs.length ≤ 2 ^ H) :
    (cutWinners B c ws qs m).steps ≤ (8 * B.factor + 2100) * (ws.length + qs.length + 1) * (H + 1) ^ 3 + 4 * m := by
  let Z := (ws.length + qs.length + 1) * (H + 1) ^ 3
  let R := (recordsFrom (emitTaggedWrite c) ws).out.length + (recordsFrom (emitTaggedQuery c) qs).out.length
  let batches := cutBatches B c ws qs
  have hRecords : batches.out.length ≤ R := by
    let rs := (recordsFrom (emitTaggedWrite c) ws).out ++ (recordsFrom (emitTaggedQuery c) qs).out
    have hPerm := (sortGroups_spec rs).1.length_eq
    have hLen : rs.length = R := by simp [rs, R]
    change (runGroups B (sortGroups rs).out).out.length ≤ R
    exact (runGroups_length B _).trans_eq (hPerm.trans hLen)
  have hWidth : recordWidth c ≤ (H + 1) ^ 3 := calc
    _ ≤ (H + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (Nat.succ_le_succ ht) (Nat.succ_le_succ hk)
    _ ≤ _ := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hLeft := (recordsFrom_bound (emitTaggedWrite c) ws (2 * recordWidth c) (148 * recordWidth c)
    (fun w _ => (emitTaggedWrite_bound c w).1) (fun w _ => (emitTaggedWrite_bound c w).2)).1
  have hRight := (recordsFrom_bound (emitTaggedQuery c) qs (2 * recordWidth c) (148 * recordWidth c)
    (fun q _ => (emitTaggedQuery_bound c q).1) (fun q _ => (emitTaggedQuery_bound c q).2)).1
  have hR : R ≤ 2 * Z := calc
    _ ≤ ws.length * (2 * recordWidth c) + qs.length * (2 * recordWidth c) := Nat.add_le_add hLeft hRight
    _ = (ws.length + qs.length) * (2 * recordWidth c) := by rw [Nat.add_mul]
    _ ≤ (ws.length + qs.length + 1) * (2 * (H + 1) ^ 3) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ hWidth)
    _ = _ := by unfold Z; ring
  have hSpan : batches.steps ≤ (8 * B.factor + 2000) * Z := by
    simpa only [Z, Nat.mul_assoc] using cutBatches_steps_span B c ws qs H ht hk hEvents
  have hZ : 0 < Z := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  change batches.steps + (mergeAnswers batches.out (Vector.replicate m none)).steps + 4 * m + 8 ≤ _
  rw [mergeAnswers_steps]
  have hFinish : batches.steps + (32 * batches.out.length + 4) + 4 * m + 8 ≤ (8 * B.factor + 2100) * Z + 4 * m := by
    rw [Nat.add_mul] at hSpan ⊢
    omega
  simpa only [Z, Nat.mul_assoc] using hFinish

end ConvexLean.AreaBuckets
