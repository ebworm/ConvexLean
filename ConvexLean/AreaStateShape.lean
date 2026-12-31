import ConvexLean.AreaCertifiedPlan

/-! Layered score storage is rectangular throughout the measured traversal.
The correctness invariant may assume this property at each job. -/

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparseCutRuns (Result)
open AreaTraversal (TerrainScore ScoreDependencies execute run schedule completed)
open EmptyDagSolve (MatchesScores WeightedCandidate)
open Cost (Counted)

variable {H n : Nat}

def AreaState.HasShape (layers ports : Nat) (s : AreaState n) : Prop :=
  s.size = layers ∧ ∀ i (hi : i < s.size), s[i].size = ports

theorem AreaState.HasShape.setLayer {layers ports : Nat} {s : AreaState n}
    (hs : s.HasShape layers ports) (j : Nat) (values : Scores n)
    (hValues : j < s.size → values.size = ports) : AreaState.HasShape layers ports (s.setIfInBounds j values) := by
  refine ⟨by simpa using hs.1, ?_⟩
  intro i hi
  have hOld : i < s.size := by simpa using hi
  by_cases he : i = j
  · subst i
    rw [Array.getElem_setIfInBounds_self hi]
    exact hValues hOld
  · rw [Array.getElem_setIfInBounds_ne hOld (Ne.symm he)]
    exact hs.2 i hOld

theorem AreaState.HasShape.getD_size {layers ports : Nat} {s : AreaState n}
    (hs : s.HasShape layers ports) {i : Nat} (hi : i < layers) : (s.getD i #[]).size = ports := by
  have hOld : i < s.size := hs.1.symm ▸ hi
  rw [← Array.getElem_eq_getD (h := hOld)]
  exact hs.2 i hOld

private theorem runLayers_shape {layers ports : Nat} (update : Nat → AreaState n → Counted (AreaState n))
    (hUpdate : ∀ i s, s.HasShape layers ports → (update i s).out.HasShape layers ports)
    (k : Nat) (s : AreaState n) (hs : s.HasShape layers ports) :
    (runLayers update k s).out.HasShape layers ports := by
  induction k with
  | zero => exact hs
  | succ k ih => exact hUpdate k _ ih

theorem updateLeaf_shape (prep : Prepared H) (vertex : RankMap n) (size : Option Nat)
    (rank : Nat) (s : AreaState n) (hs : s.HasShape (layerCount size) prep.offsets.total) :
    (updateLeaf prep vertex size rank s).out.HasShape (layerCount size) prep.offsets.total := by
  cases h : vertex rank with
  | none => simpa only [updateLeaf, h] using hs
  | some v =>
    simp only [updateLeaf, h]
    apply runLayers_shape _ _ _ _ hs
    intro i st hShape
    apply hShape.setLayer
    intro hi
    rw [applyLeaf_size]
    exact hShape.getD_size (hShape.1 ▸ hi)

theorem updateCut_shape (B : SupportBatch) (prep : Prepared H) (cache : Array (Option (Result H))) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (base height : Nat) (s : AreaState n)
    (hs : s.HasShape (layerCount size) prep.offsets.total) :
    (updateCut B prep cache vertex vectors size base height s).out.HasShape (layerCount size) prep.offsets.total := by
  unfold updateCut
  split
  · exact hs
  · apply runLayers_shape _ _ _ _ hs
    intro i st hShape
    unfold updateCutLayer
    split
    · exact hShape
    · apply hShape.setLayer
      intro hi
      rw [applyCut_size]
      exact hShape.getD_size (hShape.1 ▸ hi)

theorem terrainPlan_shape (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n) (vectors : Fin n → Point)
    (size : Option Nat) : (terrainPlan B prep vertex vectors size).out.initial.HasShape (layerCount size) prep.offsets.total := by
  refine ⟨by simp [terrainPlan], ?_⟩
  intro i hi
  simp [terrainPlan]

structure ShapedTerrainCertificate (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (p : Fin n) (eligible : WeightedCandidate n → Prop) where
  depends : TerrainScore H → TerrainScore H → Prop
  valid : AreaState n → TerrainScore H → Prop
  dependencies : ∀ u v, depends u v → u.RequiredBefore v
  update : ∀ job st v, st.HasShape (layerCount size) prep.offsets.total → v.producer = job →
    (∀ u, depends u v → valid st u) →
    valid (execute (terrainPlan B prep vertex vectors size).out.leaf (terrainPlan B prep vertex vectors size).out.cut job st) v
  preserve : ∀ job st v, st.HasShape (layerCount size) prep.offsets.total → v.producer ≠ job → valid st v →
    valid (execute (terrainPlan B prep vertex vectors size).out.leaf (terrainPlan B prep vertex vectors size).out.cut job st) v
  finish : ∀ st, st.HasShape (layerCount size) prep.offsets.total → (∀ v, valid st v) →
    MatchesScores ((finishTerrain prep size st).out.map fun z => (p :: z.word, z.score)) eligible

theorem solvePreparedAnchor_shaped (B : SupportBatch) (prep : Prepared H) (vertex : RankMap n)
    (vectors : Fin n → Point) (size : Option Nat) (p : Fin n) (eligible : WeightedCandidate n → Prop)
    (cert : ShapedTerrainCertificate B prep vertex vectors size p eligible) :
    MatchesScores ((solvePreparedAnchor B prep vertex vectors size).out.map fun z => (p :: z.word, z.score)) eligible := by
  let plan := (terrainPlan B prep vertex vectors size).out
  let Shape := AreaState.HasShape (n := n) (layerCount size) prep.offsets.total
  let step := execute plan.leaf plan.cut
  let known := TerrainScore.dependencies cert.depends
  have hShape (job : AreaTraversal.Job) (s : AreaState n) (hs : Shape s) : Shape (step job s) := by
    cases job with
    | leaf rank => exact updateLeaf_shape prep vertex size rank s hs
    | cut base height => exact updateCut_shape B prep _ vertex vectors size base height s hs
  let checkedStep : AreaTraversal.Job → {s : AreaState n // Shape s} → {s : AreaState n // Shape s} :=
    fun job s => ⟨step job s.val, hShape job s.val s.property⟩
  let checkedValid := fun (s : {s : AreaState n // Shape s}) => cert.valid s.val
  have hLaw : AreaTraversal.ScoreJobLaw known checkedValid checkedStep :=
    ⟨fun job s v hv hBefore => cert.update job s.val v s.property hv hBefore,
      fun job s v hv hBefore => cert.preserve job s.val v s.property hv hBefore⟩
  let initial : {s : AreaState n // Shape s} := ⟨plan.initial, terrainPlan_shape B prep vertex vectors size⟩
  let jobs := schedule 0 H
  let final := jobs.foldl (fun s job => checkedStep job s) initial
  have hValue (xs : List AreaTraversal.Job) (s : {s : AreaState n // Shape s}) :
      (xs.foldl (fun t job => checkedStep job t) s).val = xs.foldl (fun t job => step job t) s.val := by
    induction xs generalizing s with
    | nil => rfl
    | cons j js ih => exact ih (checkedStep j s)
  have hValid (v : TerrainScore H) : cert.valid final.val v := by
    apply ScoreDependencies.Ordered.fold_valid known checkedValid checkedStep hLaw
      (TerrainScore.ordered cert.depends cert.dependencies) initial (by simp) v
    exact Or.inr ⟨v.producer, v.producer_mem, rfl⟩
  have hRun : (run plan.leaf plan.cut 0 H plan.initial).out = final.val := by
    rw [AreaTraversal.run_out]
    exact (hValue jobs initial).symm
  have hFinish := cert.finish final.val final.property hValid
  rw [← hRun] at hFinish
  exact hFinish

end ConvexLean.AreaRecurrence
