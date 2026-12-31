import ConvexLean.AreaPortOrder
import ConvexLean.AreaPreparedSolve

/-! Local port invariants suffice to certify an actual prepared area
plan. The dyadic traversal discharges all predecessor-read obligations. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open Cost (Counted)
open EmptyDagSolve (MatchesScores WeightedCandidate)
open AreaTraversal (TerrainScore ScoreJobLaw completed schedule run execute)
open Projection (GeneralPosition prepareSizedRayTerrain)
open AreaBuckets (SupportBatch)

variable {n H : Nat} {State : Type*}

structure TerrainCertificate (H : Nat) (p : Fin n) (plan : BisectionProgram State n)
    (eligible : WeightedCandidate n → Prop) where
  depends : TerrainScore H → TerrainScore H → Prop
  valid : State → TerrainScore H → Prop
  dependencies : ∀ u v, depends u v → u.RequiredBefore v
  stepLaw : ScoreJobLaw (TerrainScore.dependencies depends) valid (execute plan.leaf plan.cut)
  finishLaw : ∀ s, (∀ v, valid s v) →
    MatchesScores ((plan.finish s).out.map fun z => (p :: z.word, z.score)) eligible

theorem certifiedRunAnchor (p : Fin n) (setup : Counted (BisectionProgram State n))
    (eligible : WeightedCandidate n → Prop) (cert : TerrainCertificate H p setup.out eligible) :
    MatchesScores ((runAnchor H setup).out.map fun z => (p :: z.word, z.score)) eligible := by
  let st := (run setup.out.leaf setup.out.cut 0 H setup.out.initial).out
  have hOrder := TerrainScore.ordered cert.depends cert.dependencies
  have hFinal : ∀ v, cert.valid st v := by
    intro v
    have hMem : v ∈ completed (TerrainScore.dependencies cert.depends) (schedule 0 H) ∅ := by
      exact Or.inr ⟨v.producer, v.producer_mem, rfl⟩
    exact AreaTraversal.run_score_invariant _ _ setup.out.leaf setup.out.cut cert.stepLaw 0 H hOrder setup.out.initial
      (by simp) v hMem
  exact cert.finishLaw st hFinal

theorem solvePreparedAnchor_certified (B : SupportBatch) (prep : CutSchedule.SparseLiveAssembly.Prepared H)
    (vertex : RankMap n) (vectors : Fin n → Point) (size : Option Nat) (p : Fin n)
    (eligible : WeightedCandidate n → Prop)
    (cert : TerrainCertificate H p (terrainPlan B prep vertex vectors size).out eligible) :
    MatchesScores ((solvePreparedAnchor B prep vertex vectors size).out.map fun z => (p :: z.word, z.score)) eligible :=
  certifiedRunAnchor p _ eligible cert

theorem solvePointAnchor_certified (B : SupportBatch) (P Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (size : Option Nat) :
    let ranked := prepareSizedRayTerrain Q p hGP
    (∀ hZero : ranked.out.size ≠ 0,
      let first : Fin ranked.out.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
      let prepared := CutSchedule.TerrainSparse.prepare ranked.out.terrain ranked.out.capped first
      let vertex : RankMap n := fun i =>
        if hi : i < ranked.out.size then some (ranked.out.vertices ⟨i, hi⟩).val else none
      TerrainCertificate (ranked.out.size.log2 + 1) p
        (terrainPlan B prepared.out.graph vertex (fun v => Q.pt v - Q.pt p) size).out
        (AreaExhaustive.Represented P Q size [p])) →
    MatchesScores ((solvePointAnchor B Q p hGP size).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P Q size [p]) := by
  intro ranked cert
  by_cases hZero : ranked.out.size = 0
  · have hResult : (solvePointAnchor B Q p hGP size).out = none := by
      change (prepareSizedRayTerrain Q p hGP).out.size = 0 at hZero
      simp [solvePointAnchor, hZero]
    rw [hResult]
    change ¬ ∃ a, AreaExhaustive.Represented P Q size [p] a
    rintro ⟨a, q, hq, word, hLen, _⟩
    have he : q = p := List.mem_singleton.mp hq
    subst q
    cases word with
    | nil => simp at hLen
    | cons x xs =>
      have hx := (ranked.out.vertices.symm x).isLt
      omega
  · have h := cert hZero
    change (prepareSizedRayTerrain Q p hGP).out.size ≠ 0 at hZero
    simpa only [solvePointAnchor, dite_eq_right hZero] using solvePreparedAnchor_certified B _ _ _ size p _ h

def HasAnchorCertificate (B : SupportBatch) (P Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (size : Option Nat) : Prop :=
  let ranked := prepareSizedRayTerrain Q p hGP
  ∀ hZero : ranked.out.size ≠ 0,
    let first : Fin ranked.out.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let prepared := CutSchedule.TerrainSparse.prepare ranked.out.terrain ranked.out.capped first
    let vertex : RankMap n := fun i =>
      if hi : i < ranked.out.size then some (ranked.out.vertices ⟨i, hi⟩).val else none
    Nonempty (TerrainCertificate (ranked.out.size.log2 + 1) p
      (terrainPlan B prepared.out.graph vertex (fun v => Q.pt v - Q.pt p) size).out
      (AreaExhaustive.Represented P Q size [p]))

theorem solveRecordedTerrain_certified (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat)
    (hCert : ∀ p Q (h : Q = sheared P), HasAnchorCertificate B P Q p
      (h.symm ▸ (generalPosition_sheared_iff P).mpr hGP) size) :
    AreaExhaustive.GeometricBest P size (solveRecordedTerrain B P hGP size).out := by
  let memo := EmptyDenseSolve.memoSheared P
  let hQ : GeneralPosition memo.out.val := memo.out.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let solve := fun p => solvePointAnchor B memo.out.val p hQ size
  have hSolve (p : Fin n) : MatchesScores ((solve p).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P (sheared P) size [p]) := by
    have h := solvePointAnchor_certified B P memo.out.val p hQ size
      (fun hZero => Classical.choice (hCert p memo.out.val memo.out.property hZero))
    change MatchesScores ((solve p).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P memo.out.val size [p]) at h
    have he := congrArg (fun Q => AreaExhaustive.Represented P Q size [p]) memo.out.property
    rwa [he] at h
  exact solveAll_correct P hGP size solve hSolve

private theorem represented_length_le (P Q : Input n) (size : Option Nat) (p : Fin n)
    (tip : Prefix (Fin n)) (h : AreaExhaustive.Represented P Q size [p] (p :: tip.word, tip.score)) :
    tip.word.length ≤ n := by
  obtain ⟨a, _, word, _, hClique, _, hEq⟩ := h
  have hn := Projection.anchored_nodup_of_angular (Projection.clique_angular hClique)
  have he := congrArg Prod.fst hEq
  change p :: tip.word = a :: Projection.indices word at he
  rw [← he] at hn
  have hCard := Finset.card_le_univ (s := (p :: tip.word).toFinset)
  rw [List.toFinset_card_of_nodup hn, Fintype.card_fin, List.length_cons] at hCard
  exact (Nat.le_succ _).trans hCard

theorem solveRecordedTerrain_certified_steps (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) (T : Nat)
    (hCert : ∀ p Q (h : Q = sheared P), HasAnchorCertificate B P Q p
      (h.symm ▸ (generalPosition_sheared_iff P).mpr hGP) size)
    (hWork : ∀ p Q (h : Q = sheared P),
      (solvePointAnchor B Q p (h.symm ▸ (generalPosition_sheared_iff P).mpr hGP) size).steps ≤ T) :
    (solveRecordedTerrain B P hGP size).steps ≤ 64 * n * n + 16 * n + 42 + n * (T + 4 * n + 17) := by
  apply solveRecordedTerrain_steps B P hGP size T hWork
  intro p Q h tip hTip
  have hResult := solvePointAnchor_certified B P Q p _ size
    (fun hZero => Classical.choice (hCert p Q h hZero))
  rw [hTip] at hResult
  exact represented_length_le P Q size p tip hResult.1

end ConvexLean.AreaRecurrence
