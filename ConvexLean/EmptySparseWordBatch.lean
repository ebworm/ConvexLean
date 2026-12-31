import ConvexLean.EmptySparseWordRay

/-! Batching preserves the merge-like scan of jobs and consecutive
directory blocks, with each probe executed over integer registers. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize RaySearch RayOracle

variable {n : ℕ} {V : Type*}

def batchWord (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (jobs : List (Job V)) (blocks : List (WordRayReady V)) :
    Counted (Option (List V)) :=
  RayBatch.charged (fun job b => queryWord d rev p id b job) jobs blocks

variable [LinearOrder V] {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

structure WordBlockMatches (T : Terrain V) (depth : ℕ) (word : WordRayReady V)
    (entry : RayPreprocess.LevelEntry T depth) : Prop where
  table : word.table.Matches entry.block.prepared.table
  keys : word.keys.map (fun key => slope (T.pt key.1) (T.pt key.2)) =
    entry.block.prepared.rootMarks

private theorem WordBlockMatches.probe_budget {depth : ℕ} {word : WordRayReady V}
    {entry : RayPreprocess.LevelEntry T depth} (h : WordBlockMatches T depth word entry)
    (job : Job V) :
    (queryWord d rev p id word job).steps ≤ 2359400 * (depth + 1) := by
  have hSize : word.keys.size = entry.block.prepared.rootMarks.size := by
    rw [← h.keys, Array.size_map]
  apply queryWord_steps
  · rw [hSize]
    by_cases hz : entry.block.prepared.rootMarks.size = 0
    · simp [hz]
    · exact ((Nat.log2_lt hz).mpr entry.marks_lt).le
  · rw [h.table.depth, entry.depth_eq]

private theorem batch_run_eq (h : TerrainRealizes T d rev p id)
    (depth : ℕ) (jobs : List (Job V)) {words : List (WordRayReady V)}
    {entries : List (RayPreprocess.LevelEntry T depth)}
    (hBlocks : List.Forall₂ (WordBlockMatches T depth) words entries) :
    RayBatch.run (fun job b => (queryWord d rev p id b job).out) jobs words =
      RayBatch.run (fun r b => (RayRank.queuedProbe T r b).out)
        (jobs.map (fun job => job.ray T)) (entries.map RayPreprocess.LevelEntry.block) := by
  induction jobs generalizing words entries with
  | nil => simp [RayBatch.run]
  | cons job rest ih =>
    induction hBlocks with
    | nil => simp [RayBatch.run]
    | @cons word entry ws es hBlock hTail ihTail =>
      have he := queryWord_out h word entry.block.prepared hBlock.table hBlock.keys job
      change (queryWord d rev p id word job).out = (RayRank.queuedProbe T (job.ray T) entry.block).out at he
      cases hc : (queryWord d rev p id word job).out with
      | none =>
        have hh := he.symm.trans hc
        simp only [RayBatch.run, List.map_cons, hc, hh, ihTail]
      | some v =>
        have hh := he.symm.trans hc
        have hNext := ih (.cons hBlock hTail)
        simp only [RayBatch.run, List.map_cons, hc, hh, hNext]

private theorem batch_probe_budget (depth : ℕ) {words : List (WordRayReady V)}
    {entries : List (RayPreprocess.LevelEntry T depth)}
    (hBlocks : List.Forall₂ (WordBlockMatches T depth) words entries)
    (job : Job V) (word : WordRayReady V) (hw : word ∈ words) :
    (queryWord d rev p id word job).steps ≤ 2359400 * (depth + 1) := by
  induction hBlocks with
  | nil => simp at hw
  | @cons word' entry ws es hBlock hTail ih =>
    rcases List.mem_cons.mp hw with rfl | hm
    · exact hBlock.probe_budget job
    · exact ih hm

private theorem query_count (probe : Job V → WordRayReady V → Option V) (jobs : List (Job V))
    (blocks : List (WordRayReady V)) :
    (RayBatch.run probe jobs blocks).queries ≤ jobs.length + blocks.length := by
  induction jobs generalizing blocks with
  | nil => simp [RayBatch.run]
  | cons job jobs ih =>
    induction blocks with
    | nil => simp [RayBatch.run]
    | cons block blocks ihBlocks =>
      have hRest := ih (block :: blocks)
      simp only [List.length_cons] at ihBlocks hRest
      cases h : probe job block <;> simp only [RayBatch.run, h, List.length_cons] <;> omega

theorem batchWord_verified (h : TerrainRealizes T d rev p id)
    (depth : ℕ) (jobs : List (Job V)) {words : List (WordRayReady V)}
    {entries : List (RayPreprocess.LevelEntry T depth)}
    (hBlocks : List.Forall₂ (WordBlockMatches T depth) words entries) :
    (batchWord d rev p id jobs words).out =
      (RayBatch.charged (RayRank.queuedProbe T) (jobs.map (fun job => job.ray T))
        (entries.map RayPreprocess.LevelEntry.block)).out ∧
    (batchWord d rev p id jobs words).steps ≤
      ((2359400 * (depth + 1) + 8) * (jobs.length + words.length)) + 4 := by
  let probe := fun job b => queryWord d rev p id b job
  have hr := RayBatch.charged_spec probe (2359400 * (depth + 1)) jobs words
    (fun job _ word hw => batch_probe_budget depth hBlocks job word hw)
  let realJobs := jobs.map (fun job => job.ray T)
  let realBlocks := entries.map RayPreprocess.LevelEntry.block
  have ht := RayBatch.charged_spec (RayRank.queuedProbe T) (32 * (depth + 1)) realJobs realBlocks
    (by
      intro ray _ b hb
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
      exact RayRank.query_steps_le e.block.prepared ray depth e.marks_lt.le e.depth_eq.le)
  change (RayBatch.charged probe jobs words).out = _ ∧ (RayBatch.charged probe jobs words).steps ≤ _
  refine ⟨hr.1.trans ((congrArg RayBatch.Result.answers (batch_run_eq h depth jobs hBlocks)).trans ht.1.symm), ?_⟩
  exact hr.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (query_count _ jobs words)) _)

theorem batchWord_steps_ref (h : TerrainRealizes T d rev p id)
    (depth : ℕ) (jobs : List (Job V)) {words : List (WordRayReady V)}
    {entries : List (RayPreprocess.LevelEntry T depth)}
    (hBlocks : List.Forall₂ (WordBlockMatches T depth) words entries) :
    (batchWord d rev p id jobs words).steps ≤ 1179664 *
      (RayBatch.charged (RayRank.queuedProbe T) (jobs.map (fun job => job.ray T))
        (entries.map RayPreprocess.LevelEntry.block)).steps := by
  unfold batchWord
  induction jobs generalizing words entries with
  | nil => simp [RayBatch.charged]
  | cons job rest ih =>
    induction hBlocks with
    | nil => simp [RayBatch.charged]
    | @cons word entry ws es hBlock hTail ihTail =>
      obtain ⟨he, hSteps⟩ := queryWord_refines h word entry.block.prepared hBlock.table hBlock.keys job
      change (queryWord d rev p id word job).out =
        (RayRank.queuedProbe T (job.ray T) entry.block).out at he
      change (queryWord d rev p id word job).steps ≤ 1179664 *
        ((RayRank.queuedProbe T (job.ray T) entry.block).steps + 1) at hSteps
      cases hc : (queryWord d rev p id word job).out with
      | none =>
        have hh := he.symm.trans hc
        simp only [RayBatch.charged, List.map_cons, hc, hh, Nat.mul_add, Nat.mul_one] at ihTail hSteps ⊢
        omega
      | some v =>
        have hh := he.symm.trans hc
        have hNext := ih (.cons hBlock hTail)
        simp only [RayBatch.charged, List.map_cons, hc, hh, Nat.mul_add, Nat.mul_one] at hNext hSteps ⊢
        omega

end ConvexLean.EmptySparseWords
