import ConvexLean.AreaRecords

/-! Process the nonempty buckets of one cut in a single sorted pass. The
geometric backend is charged for the actual writes and queries in its bucket. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open Cost (Counted)

structure TaggedQuery where
  id : Nat
  query : Query

abbrev Item := Record (Sum Write TaggedQuery)

def emitTaggedWrite (c : Cut) (w : Write) : Counted (List Item) :=
  let keys := AreaBlocks.runWriteKeys w.start w.stop w.key c.time.base c.time.height c.key.base c.key.height
  ⟨keys.out.map (fun k => ⟨k, .inl w⟩), keys.steps + 8 * keys.out.length + 4⟩

def emitTaggedQuery (c : Cut) (q : TaggedQuery) : Counted (List Item) :=
  let keys := AreaBlocks.runQueryKeys q.query.time q.query.lo q.query.hi c.time.base c.time.height
    c.key.base c.key.height
  ⟨keys.out.map (fun k => ⟨k, .inr q⟩), keys.steps + 8 * keys.out.length + 4⟩

def recordsFrom {T : Type*} (emit : T → Counted (List Item)) : List T → Counted (List Item)
  | [] => ⟨[], 4⟩
  | x :: xs =>
    let here := emit x
    let rest := recordsFrom emit xs
    ⟨here.out ++ rest.out, here.steps + rest.steps + 4 * here.out.length + 8⟩

theorem recordsFrom_out {T : Type*} (emit : T → Counted (List Item)) (xs : List T) :
    (recordsFrom emit xs).out = xs.flatMap fun x => (emit x).out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [recordsFrom, List.flatMap_cons, ih]

theorem recordsFrom_bound {T : Type*} (emit : T → Counted (List Item)) (xs : List T)
    (R C : Nat) (hLen : ∀ x ∈ xs, (emit x).out.length ≤ R) (hStep : ∀ x ∈ xs, (emit x).steps ≤ C) :
    (recordsFrom emit xs).out.length ≤ xs.length * R ∧
      (recordsFrom emit xs).steps ≤ xs.length * (C + 4 * R + 8) + 4 := by
  induction xs with
  | nil => simp [recordsFrom]
  | cons x xs ih =>
    obtain ⟨hTailLen, hTailCost⟩ := ih (fun z hz => hLen z (List.mem_cons_of_mem _ hz))
      (fun z hz => hStep z (List.mem_cons_of_mem _ hz))
    have hHeadLen := hLen x List.mem_cons_self
    have hHeadCost := hStep x List.mem_cons_self
    constructor
    · simp only [recordsFrom, List.length_append, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · change (emit x).steps + (recordsFrom emit xs).steps + 4 * (emit x).out.length + 8 ≤
        (xs.length + 1) * (C + 4 * R + 8) + 4
      rw [Nat.add_mul, Nat.one_mul]
      omega

def splitItems : List Item → Counted (List Write × List TaggedQuery)
  | [] => ⟨([], []), 4⟩
  | r :: rs =>
    let tail := splitItems rs
    match r.id with
    | .inl w => ⟨(w :: tail.out.1, tail.out.2), tail.steps + 8⟩
    | .inr q => ⟨(tail.out.1, q :: tail.out.2), tail.steps + 8⟩

theorem splitItems_spec (rs : List Item) :
    (splitItems rs).out.1.length + (splitItems rs).out.2.length = rs.length ∧
      (splitItems rs).steps = 8 * rs.length + 4 := by
  induction rs with
  | nil => simp [splitItems]
  | cons r rs ih =>
    cases h : r.id <;> simp only [splitItems, h, List.length_cons, Nat.mul_succ]
    all_goals omega

abbrev Answer := TaggedQuery × Option Write

structure SupportBatch where
  run : List Write → List TaggedQuery → Counted (List Answer)
  queryOrder (ws qs) : (run ws qs).out.map Prod.fst = qs
  correct (ws qs) (answer : Answer) : answer ∈ (run ws qs).out →
    Best answer.1.query.point (fun w => w ∈ ws) answer.2
  factor : Nat
  steps (ws qs) : (run ws qs).steps ≤
    factor * (ws.length + qs.length) * ((ws.length + qs.length).log2 + 2) + 4

def runGroups (backend : SupportBatch) : List (List Item) → Counted (List Answer)
  | [] => ⟨[], 4⟩
  | group :: groups =>
    let bucket := splitItems group
    let answer := backend.run bucket.out.1 bucket.out.2
    let rest := runGroups backend groups
    ⟨answer.out ++ rest.out, bucket.steps + answer.steps + rest.steps + 4 * answer.out.length + 8⟩

theorem runGroups_out (backend : SupportBatch) (groups : List (List Item)) :
    (runGroups backend groups).out = groups.flatMap fun g =>
      (backend.run (splitItems g).out.1 (splitItems g).out.2).out := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp only [runGroups, List.flatMap_cons, ih]

theorem runGroups_steps (backend : SupportBatch) (groups : List (List Item))
    (S : Nat) (hBound : ∀ g ∈ groups, g.length ≤ S) (hNonempty : [] ∉ groups) :
    (runGroups backend groups).steps ≤
      (backend.factor * (S.log2 + 2) + 28) * groups.flatten.length + 4 := by
  induction groups with
  | nil => simp [runGroups]
  | cons g gs ih =>
    let data := splitItems g
    let ans := backend.run data.out.1 data.out.2
    have hSize : data.out.1.length + data.out.2.length = g.length := (splitItems_spec g).1
    have hData : data.steps = 8 * g.length + 4 := (splitItems_spec g).2
    have hAns : ans.out.length = data.out.2.length := by
      have h := congrArg List.length (backend.queryOrder data.out.1 data.out.2)
      simpa only [List.length_map] using h
    have hHere : ans.steps ≤ backend.factor * g.length * (g.length.log2 + 2) + 4 := by
      simpa only [hSize] using backend.steps data.out.1 data.out.2
    have hLengthPos : 0 < g.length := List.length_pos_iff.mpr (fun he => hNonempty (he ▸ List.mem_cons_self))
    have hGroup := hBound g List.mem_cons_self
    have hLog : g.length.log2 ≤ S.log2 :=
      (Nat.le_log2 (hLengthPos.trans_le hGroup).ne').mpr ((Nat.log2_self_le hLengthPos.ne').trans hGroup)
    have hHere' : ans.steps ≤ (backend.factor * (S.log2 + 2)) * g.length + 4 := calc
      _ ≤ backend.factor * g.length * (g.length.log2 + 2) + 4 := hHere
      _ ≤ backend.factor * g.length * (S.log2 + 2) + 4 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hLog _)) _
      _ = _ := by ac_rfl
    have hBucket : data.steps + ans.steps + 4 * ans.out.length + 8 ≤
        (backend.factor * (S.log2 + 2) + 28) * g.length := by
      rw [Nat.add_mul]
      omega
    have hTail := ih (fun z hz => hBound z (List.mem_cons_of_mem _ hz))
      (fun hz => hNonempty (List.mem_cons_of_mem _ hz))
    change data.steps + ans.steps + (runGroups backend gs).steps + 4 * ans.out.length + 8 ≤
      (backend.factor * (S.log2 + 2) + 28) * (g ++ gs.flatten).length + 4
    rw [List.length_append, Nat.mul_add]
    omega

def cutBatches (backend : SupportBatch) (c : Cut) (writes : List Write) (queries : List TaggedQuery) :
    Counted (List Answer) :=
  let W := recordsFrom (emitTaggedWrite c) writes
  let Q := recordsFrom (emitTaggedQuery c) queries
  let groups := sortGroups (W.out ++ Q.out)
  let answers := runGroups backend groups.out
  ⟨answers.out, W.steps + Q.steps + 4 * W.out.length + groups.steps + answers.steps + 8⟩

theorem length_le_flatten {T : Type*} {g : List T} {groups : List (List T)} (h : g ∈ groups) :
    g.length ≤ groups.flatten.length := by
  induction groups with
  | nil => simp at h
  | cons r rs ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_add_right _ _
    · exact (ih ht).trans (Nat.le_add_left _ _)

theorem cutBatches_steps (backend : SupportBatch) (c : Cut) (writes : List Write) (queries : List TaggedQuery) :
    let W := recordsFrom (emitTaggedWrite c) writes
    let Q := recordsFrom (emitTaggedQuery c) queries
    let R := W.out.length + Q.out.length
    (cutBatches backend c writes queries).steps ≤
      W.steps + Q.steps + 4 * W.out.length + 144 * (R.log2 + 2) * max 1 R +
        48 * R + (backend.factor * (R.log2 + 2) + 28) * R + 20 := by
  let W := recordsFrom (emitTaggedWrite c) writes
  let Q := recordsFrom (emitTaggedQuery c) queries
  let R := W.out.length + Q.out.length
  let gs := sortGroups (W.out ++ Q.out)
  have hPerm := (sortGroups_spec (W.out ++ Q.out)).1
  have hCount : gs.out.flatten.length = R := by simpa only [List.length_append] using hPerm.length_eq
  have hGroups : ∀ g ∈ gs.out, g.length ≤ R := fun _ hg => (length_le_flatten hg).trans_eq hCount
  have hNonempty : [] ∉ gs.out := (sortGroups_spec (W.out ++ Q.out)).2.nonempty
  have hSolve := runGroups_steps backend gs.out R hGroups hNonempty
  have hSort : gs.steps ≤ 144 * (R.log2 + 2) * max 1 R + 48 * R + 8 := by
    simpa only [List.length_append] using sortGroups_steps (W.out ++ Q.out)
  rw [hCount] at hSolve
  change W.steps + Q.steps + 4 * W.out.length + gs.steps + (runGroups backend gs.out).steps + 8 ≤
    W.steps + Q.steps + 4 * W.out.length + 144 * (R.log2 + 2) * max 1 R +
      48 * R + (backend.factor * (R.log2 + 2) + 28) * R + 20
  omega

end ConvexLean.AreaBuckets
