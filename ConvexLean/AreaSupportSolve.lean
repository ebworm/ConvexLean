import ConvexLean.AreaPreparedCertified
import ConvexLean.AreaRecordedRate

/-! The actual all-anchor area solver is correct given its charged
support-query backend. Both modes use the same measured traversal. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (SupportBatch)
open EmptyDagSolve (MatchesScores)
open Projection (GeneralPosition prepareSizedRayTerrain)

variable {n : Nat}

theorem solvePointAnchor_matches (B : SupportBatch) (P : Input n) (p : Fin n)
    (hGP : GeneralPosition (sheared P)) (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores ((solvePointAnchor B (sheared P) p hGP size).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P (sheared P) size [p]) := by
  let ranked := prepareSizedRayTerrain (sheared P) p hGP
  by_cases hZero : ranked.out.size = 0
  · have hResult : (solvePointAnchor B (sheared P) p hGP size).out = none := by
      change (prepareSizedRayTerrain (sheared P) p hGP).out.size = 0 at hZero
      simp [solvePointAnchor, hZero]
    rw [hResult]
    change ¬ ∃ a, AreaExhaustive.Represented P (sheared P) size [p] a
    rintro ⟨a, q, hq, word, hLen, _⟩
    have he : q = p := List.mem_singleton.mp hq
    subst q
    cases word with
    | nil => simp at hLen
    | cons x xs => have hx := (ranked.out.vertices.symm x).isLt; omega
  · let first : Fin ranked.out.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let prepared := (CutSchedule.TerrainSparse.prepare ranked.out.terrain ranked.out.capped first).out
    let vertex : RankMap n := fun i => if hi : i < ranked.out.size then some (ranked.out.vertices ⟨i, hi⟩).val else none
    have hVertex (i : Fin ranked.out.size) : vertex i.val = some (ranked.out.vertices i).val := by
      simp only [vertex, dite_eq_left i.isLt]
    have hNone (i : Nat) (hi : ranked.out.size ≤ i) : vertex i = none := by
      simp only [vertex, dite_eq_right (Nat.not_lt.mpr hi)]
    have h := solvePreparedAnchor_matches B prepared.setup.family Nat.lt_log2_self.le ranked.out.capped
      prepared.setup.lastBound first (fun a b => (prepared.setup.test a b).out) (prepared.setup.test_spec ranked.out.capped)
      P p ranked.out.vertices ranked.out.cliques vertex hVertex hNone size hSize
    change (prepareSizedRayTerrain (sheared P) p hGP).out.size ≠ 0 at hZero
    simp only [solvePointAnchor, dite_eq_right hZero]
    change MatchesScores ((solvePreparedAnchor B prepared.graph vertex
      (fun v => (sheared P).pt v - (sheared P).pt p) size).out.map fun z => (p :: z.word, z.score)) _
    rwa [prepared.graph_eq]

theorem solveRecordedTerrain_correct (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    AreaExhaustive.GeometricBest P size (solveRecordedTerrain B P hGP size).out := by
  let memo := EmptyDenseSolve.memoSheared P
  let hQ : GeneralPosition memo.out.val := memo.out.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let solve := fun p => solvePointAnchor B memo.out.val p hQ size
  have hSolve (p : Fin n) : MatchesScores ((solve p).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P (sheared P) size [p]) := by
    have h (Q : Input n) (he : Q = sheared P) (hX : GeneralPosition Q) :
        MatchesScores ((solvePointAnchor B Q p hX size).out.map fun z => (p :: z.word, z.score))
          (AreaExhaustive.Represented P (sheared P) size [p]) := by
      subst Q
      exact solvePointAnchor_matches B P p hX size hSize
    exact h memo.out.val memo.out.property hQ
  exact solveAll_correct P hGP size solve hSolve

theorem solveRecordedTerrain_unrestricted_correct (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P) :
    AreaExhaustive.GeometricBest P none (solveRecordedTerrain B P hGP none).out :=
  solveRecordedTerrain_correct B P hGP none (by simp)

theorem solveRecordedTerrain_exact_correct (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Nat) (hSize : 3 ≤ size) :
    AreaExhaustive.GeometricBest P (some size) (solveRecordedTerrain B P hGP (some size)).out :=
  solveRecordedTerrain_correct B P hGP (some size) (fun k hk => Option.some.inj hk ▸ hSize)

private theorem solvePointAnchor_output_length (B : SupportBatch) (P : Input n) (p : Fin n)
    (hGP : GeneralPosition (sheared P)) (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t)
    (tip : Prefix (Fin n)) (hTip : (solvePointAnchor B (sheared P) p hGP size).out = some tip) : tip.word.length ≤ n := by
  have h := solvePointAnchor_matches B P p hGP size hSize
  rw [hTip] at h
  obtain ⟨q, _, word, _, hClique, _, hEq⟩ := h.1
  have hn := Projection.anchored_nodup_of_angular (Projection.clique_angular hClique)
  have he := congrArg Prod.fst hEq
  change p :: tip.word = q :: Projection.indices word at he
  rw [← he] at hn
  have hCard := Finset.card_le_univ (s := (p :: tip.word).toFinset)
  rw [List.toFinset_card_of_nodup hn, Fintype.card_fin, List.length_cons] at hCard
  exact (Nat.le_succ _).trans hCard

theorem solveRecordedTerrain_backend_steps (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    (solveRecordedTerrain B P hGP size).steps ≤
      (3000 * B.factor + 5000000200) * (n + 1) ^ 2 * (layerCount size + 1) * (n.log2 + 2) ^ 4 := by
  let U := (n + 1) * (layerCount size + 1) * (n.log2 + 2) ^ 4
  let C := 3000 * B.factor + 5000000000
  have hLength (p : Fin n) (Q : Input n) (q : Q = sheared P)
      (tip : Prefix (Fin n)) (hTip : (solvePointAnchor B Q p
        (q.symm ▸ (generalPosition_sheared_iff P).mpr hGP) size).out = some tip) : tip.word.length ≤ n := by
    subst Q
    exact solvePointAnchor_output_length B P p _ size hSize tip hTip
  have h := solveRecordedTerrain_steps B P hGP size (C * U)
    (fun p Q _ => solvePointAnchor_paper_steps B Q p _ size) hLength
  have hU : n + 1 ≤ U :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hFixed : 64 * n * n + 16 * n + 42 ≤ 122 * ((n + 1) * U) := by
    have hQuad : n * n ≤ (n + 1) * U := Nat.mul_le_mul (Nat.le_succ n) ((Nat.le_succ n).trans hU)
    have hLower : n + 1 ≤ (n + 1) * U := Nat.le_mul_of_pos_right _ ((Nat.succ_pos _).trans_le hU)
    rw [Nat.mul_assoc 64 n n]
    omega
  have hExtra : 4 * n + 17 ≤ 21 * U := by omega
  calc
    _ ≤ 64 * n * n + 16 * n + 42 + n * (C * U + 4 * n + 17) := h
    _ ≤ 122 * ((n + 1) * U) + (n + 1) * (C * U + 21 * U) :=
      Nat.add_le_add hFixed (Nat.mul_le_mul (Nat.le_succ _) (by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left hExtra _))
    _ = (C + 143) * ((n + 1) * U) := by ring
    _ ≤ (C + 200) * ((n + 1) * U) := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by decide) _)
    _ = _ := by unfold U C; ring

theorem solveRecordedTerrain_unrestricted_verified (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P) :
    AreaExhaustive.GeometricBest P none (solveRecordedTerrain B P hGP none).out ∧
      (solveRecordedTerrain B P hGP none).steps ≤
        (6000 * B.factor + 10000000400) * (n + 1) ^ 2 * (n.log2 + 2) ^ 4 := by
  refine ⟨solveRecordedTerrain_unrestricted_correct B P hGP, ?_⟩
  calc
    _ ≤ (3000 * B.factor + 5000000200) * (n + 1) ^ 2 * 2 * (n.log2 + 2) ^ 4 :=
      solveRecordedTerrain_backend_steps B P hGP none (by simp)
    _ = _ := by ring

theorem solveRecordedTerrain_exact_verified (B : SupportBatch) (P : Input n) (hGP : GeneralPosition P)
    (size : Nat) (hSize : 3 ≤ size) :
    AreaExhaustive.GeometricBest P (some size) (solveRecordedTerrain B P hGP (some size)).out ∧
      (solveRecordedTerrain B P hGP (some size)).steps ≤
        (3000 * B.factor + 5000000200) * (n + 1) ^ 2 * size * (n.log2 + 2) ^ 4 := by
  refine ⟨solveRecordedTerrain_exact_correct B P hGP size hSize, ?_⟩
  have hLayer : layerCount (some size) + 1 = size := by simp only [layerCount]; omega
  simpa only [hLayer] using solveRecordedTerrain_backend_steps B P hGP (some size) (fun k hk => Option.some.inj hk ▸ hSize)

end ConvexLean.AreaRecurrence
