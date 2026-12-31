import ConvexLean.AreaHistoryOrder

/-! Correct physical input and output cells suffice for the actual
prepared anchor. The terminal and geometric obligations follow from the
forward-history language. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open AreaTraversal (TerrainScore ScoreDependencies execute run schedule)
open CutSchedule.SparseCutRuns (Assembly ConnectionLanguage)
open CutSchedule.SparseLiveAssembly (Prepared)
open EmptyDagSolve (MatchesScores)
open Projection (RightVertex TerrainClique)

variable {H n : Nat}

def HistoryCell.valid {C : Assembly H} (vertex : Fin C.vertices → Fin n) (hPad : C.vertices ≤ 2 ^ H)
    (vectors : Fin n → Point) (prep : Prepared H) (size : Option Nat) (s : AreaState n) (v : TerrainScore H) : Prop :=
  match v with
  | .input owner id j rank => j < layerCount size → ∀ i : ArrivingPort C,
      i.scoreTag hPad j = .input owner id j rank →
      Best vectors (vertex i.rank) ((physicalPorts C vertex).runtimeInput size j i)
        (getPort prep (s.getD j #[]) i.physical.port)
  | .output owner id j rank => j < layerCount size → ∀ o : DepartingPort C,
      o.scoreTag hPad j = .output owner id j rank →
      Best vectors (vertex o.rank) ((physicalPorts C vertex).runtimeOutput size j o)
        (getPort prep (s.getD j #[]) o.physical.port)

theorem HistoryCell.valid_input {C : Assembly H} (vertex : Fin C.vertices → Fin n) (hPad : C.vertices ≤ 2 ^ H)
    (vectors : Fin n → Point) (prep : Prepared H) (size : Option Nat) (s : AreaState n)
    (i : ArrivingPort C) {j : Nat} (hj : j < layerCount size)
    (h : HistoryCell.valid vertex hPad vectors prep size s (i.scoreTag hPad j)) :
    Best vectors (vertex i.rank) ((physicalPorts C vertex).runtimeInput size j i)
      (getPort prep (s.getD j #[]) i.physical.port) := h hj i rfl

theorem HistoryCell.valid_output {C : Assembly H} (vertex : Fin C.vertices → Fin n) (hPad : C.vertices ≤ 2 ^ H)
    (vectors : Fin n → Point) (prep : Prepared H) (size : Option Nat) (s : AreaState n)
    (o : DepartingPort C) {j : Nat} (hj : j < layerCount size)
    (h : HistoryCell.valid vertex hPad vectors prep size s (o.scoreTag hPad j)) :
    Best vectors (vertex o.rank) ((physicalPorts C vertex).runtimeOutput size j o)
      (getPort prep (s.getD j #[]) o.physical.port) := h hj o rfl

structure HistoryProgramLaws (C : Assembly H) (prep : Prepared H)
    (vertex : Fin C.vertices → Fin n) (hPad : C.vertices ≤ 2 ^ H)
    (vectors : Fin n → Point) (size : Option Nat) (plan : BisectionProgram (AreaState n) n) where
  depends : TerrainScore H → TerrainScore H → Prop
  dependencies : ∀ u v, depends u v → u.RequiredBefore v
  storageInvariant : AreaState n → Prop
  initialShape : plan.initial.HasShape (layerCount size) prep.offsets.total
  keepShape : ∀ job ∈ schedule 0 H, ∀ s, s.HasShape (layerCount size) prep.offsets.total →
    (execute plan.leaf plan.cut job s).HasShape (layerCount size) prep.offsets.total
  initialInvariant : storageInvariant plan.initial
  keepInvariant : ∀ job ∈ schedule 0 H, ∀ s, s.HasShape (layerCount size) prep.offsets.total → storageInvariant s →
    storageInvariant (execute plan.leaf plan.cut job s)
  update : ∀ job ∈ schedule 0 H, ∀ s v, s.HasShape (layerCount size) prep.offsets.total → storageInvariant s → v.producer = job →
    (∀ u, depends u v → HistoryCell.valid vertex hPad vectors prep size s u) →
    HistoryCell.valid vertex hPad vectors prep size
      (execute plan.leaf plan.cut job s) v
  preserve : ∀ job ∈ schedule 0 H, ∀ s v, s.HasShape (layerCount size) prep.offsets.total → storageInvariant s → v.producer ≠ job →
    HistoryCell.valid vertex hPad vectors prep size s v →
    HistoryCell.valid vertex hPad vectors prep size
      (execute plan.leaf plan.cut job s) v

abbrev PreparedHistoryLaws (B : SupportBatch) (C : Assembly H) (prep : Prepared H)
    (vertex : Fin C.vertices → Fin n) (rankVertex : RankMap n) (hPad : C.vertices ≤ 2 ^ H)
    (vectors : Fin n → Point) (size : Option Nat) :=
  HistoryProgramLaws C prep vertex hPad vectors size (terrainPlan B prep rankVertex vectors size).out

theorem terrainProgram_history_valid (C : Assembly H) (prep : Prepared H)
    (vertex : Fin C.vertices → Fin n) (hPad : C.vertices ≤ 2 ^ H) (vectors : Fin n → Point) (size : Option Nat)
    (plan : BisectionProgram (AreaState n) n) (laws : HistoryProgramLaws C prep vertex hPad vectors size plan) :
    ∀ v, HistoryCell.valid vertex hPad vectors prep size (run plan.leaf plan.cut 0 H plan.initial).out v := by
  let Shape := fun s : AreaState n => s.HasShape (layerCount size) prep.offsets.total ∧ laws.storageInvariant s
  let step := execute plan.leaf plan.cut
  let jobs := schedule 0 H
  let D := TerrainScore.dependencies laws.depends
  have hShape (job : AreaTraversal.Job) (hj : job ∈ jobs) (s : AreaState n) (hs : Shape s) : Shape (step job s) := by
    exact ⟨laws.keepShape job hj s hs.1, laws.keepInvariant job hj s hs.1 hs.2⟩
  let checkedStep : AreaTraversal.Job → {s : AreaState n // Shape s} → {s : AreaState n // Shape s} :=
    fun job s => if hj : job ∈ jobs then ⟨step job s.val, hShape job hj s.val s.property⟩ else s
  let checkedValid := fun (s : {s : AreaState n // Shape s}) => HistoryCell.valid vertex hPad vectors prep size s.val
  have hLaw : AreaTraversal.ScoreJobLaw D checkedValid checkedStep := by
    constructor
    · intro job s v hv hBefore
      have he : v.producer = job := hv
      have hj : job ∈ jobs := he ▸ v.producer_mem
      simpa only [checkedValid, checkedStep, dite_eq_left hj] using laws.update job hj s.val v s.property.1 s.property.2 hv hBefore
    · intro job s v hv hBefore
      by_cases hj : job ∈ jobs
      · simpa only [checkedValid, checkedStep, dite_eq_left hj] using laws.preserve job hj s.val v s.property.1 s.property.2 hv hBefore
      · simpa only [checkedStep, dite_eq_right hj] using hBefore
  let initial : {s : AreaState n // Shape s} := ⟨plan.initial, laws.initialShape, laws.initialInvariant⟩
  let final := jobs.foldl (fun s job => checkedStep job s) initial
  have hValue (xs : List AreaTraversal.Job) (hJobs : ∀ j ∈ xs, j ∈ jobs) (s : {s : AreaState n // Shape s}) :
      (xs.foldl (fun t job => checkedStep job t) s).val = xs.foldl (fun t job => step job t) s.val := by
    induction xs generalizing s with
    | nil => rfl
    | cons j js ih =>
      rw [List.foldl_cons, List.foldl_cons, ih (fun b hb => hJobs b (List.mem_cons_of_mem _ hb))]
      simp only [checkedStep, dite_eq_left (hJobs j List.mem_cons_self)]
  have hValid (v : TerrainScore H) : HistoryCell.valid vertex hPad vectors prep size final.val v := by
    apply ScoreDependencies.Ordered.fold_valid D checkedValid checkedStep hLaw
      (TerrainScore.ordered laws.depends laws.dependencies) initial (by simp) v
    exact Or.inr ⟨v.producer, v.producer_mem, rfl⟩
  have hRun : (run plan.leaf plan.cut 0 H plan.initial).out = final.val := by
    rw [AreaTraversal.run_out]
    exact (hValue jobs (fun _ h => h) initial).symm
  change ∀ v, HistoryCell.valid vertex hPad vectors prep size (run plan.leaf plan.cut 0 H plan.initial).out v
  intro v
  rw [hRun]
  exact hValid v

theorem terrainRun_history_valid (B : SupportBatch) (C : Assembly H) (prep : Prepared H)
    (vertex : Fin C.vertices → Fin n) (rankVertex : RankMap n) (hPad : C.vertices ≤ 2 ^ H)
    (vectors : Fin n → Point) (size : Option Nat)
    (laws : PreparedHistoryLaws B C prep vertex rankVertex hPad vectors size) :
    let plan := (terrainPlan B prep rankVertex vectors size).out
    ∀ v, HistoryCell.valid vertex hPad vectors prep size (run plan.leaf plan.cut 0 H plan.initial).out v :=
  terrainProgram_history_valid C prep vertex hPad vectors size _ laws

theorem solvePreparedAnchor_history_laws (B : SupportBatch) (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat) (hSize : ∀ k, size = some k → 3 ≤ k)
    (uniqueRank : ∀ u v : Fin C.vertices, ∀ a ∈ C.ports.inputs u.val, a ∈ C.ports.inputs v.val → u = v)
    {G : OrderedGraph (Fin C.vertices)} (hX : G.Capped) (hShort : C.short = false)
    (model : ConnectionLanguage C G) (hClique : ∀ word, G.Clique word ↔ TerrainClique (word.map verts))
    (prep : Prepared H) (hPorts : prep.ports = C.ports) (hRows : C.ports.rightPorts.size = C.vertices)
    (rankVertex : RankMap n) (hPad : C.vertices ≤ 2 ^ H)
    (laws : PreparedHistoryLaws B C prep (fun v => (verts v).val) rankVertex hPad
      (fun v => (sheared P).pt v - (sheared P).pt p) size) :
    MatchesScores ((solvePreparedAnchor B prep rankVertex (fun v => (sheared P).pt v - (sheared P).pt p) size).out.map
      fun z => (p :: z.word, z.score)) (AreaExhaustive.Represented P (sheared P) size [p]) := by
  let vertex := fun v => (verts v).val
  let vectors := fun v => (sheared P).pt v - (sheared P).pt p
  let plan := (terrainPlan B prep rankVertex vectors size).out
  let states := (run plan.leaf plan.cut 0 H plan.initial).out
  have hValid := terrainRun_history_valid B C prep vertex rankVertex hPad vectors size laws
  have hPositive : 0 < layerCount size := by
    cases size with
    | none => decide
    | some k =>
      have hk := hSize k rfl
      simp only [layerCount]
      omega
  exact finishTerrain_optimal_histories P p C verts size hSize uniqueRank hX hShort model hClique prep hPorts hRows states
    (fun i => HistoryCell.valid_input vertex hPad vectors prep size states i (by omega)
      (hValid (i.scoreTag hPad (layerCount size - 1))))

end ConvexLean.AreaRecurrence
