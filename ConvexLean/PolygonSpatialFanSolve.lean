import ConvexLean.PolygonSpatialFanPart

/-! Combine the spatial area maxima of the ranked visibility fans. -/

noncomputable section

namespace ConvexLean.PolygonVisibility.FanPrepare

open Cost (Counted)
open AreaExhaustive (permits)
open AreaRecurrence (layerCount)
open EmptyDagSolve (MatchesScores WeightedCandidate weightedChoice weightedChoice_scores)
open PolygonArea (boundaryScore)
open scoped BigOperators Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

def runSpatialReportedArea (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete)
    (size : Option ℕ) : Counted (Option (WeightedCandidate n)) :=
  let prepared := prepareFans F rep
  let outcomes := (List.finRange (n * 2)).map fun i =>
    let p := (fanAddress n i).1
    let j := (fanAddress n i).2
    let ranked := rankedPartRun F rep prepared.out complete p j
    let result := areaSpatialPart F p ranked.out size
    (⟨result.out, ranked.steps + result.steps + 8⟩ : Counted (Option (WeightedCandidate n)))
  ⟨(outcomes.map Counted.out).foldr weightedChoice none,
     prepared.steps + (outcomes.map fun result => result.steps + 6).sum + 4⟩

private theorem weightedFanChoices_match {I : Type*} (indices : List I) (result : I → Option (WeightedCandidate n))
    (valid : I → WeightedCandidate n → Prop) (hValid : ∀ i, MatchesScores (result i) (valid i)) :
    MatchesScores ((indices.map result).foldr weightedChoice none) (fun c => ∃ i ∈ indices, valid i c) := by
  induction indices with
  | nil => simp [MatchesScores]
  | cons i tail ih =>
    have hAll : (fun c => ∃ j ∈ i :: tail, valid j c) = fun c => valid i c ∨ ∃ j ∈ tail, valid j c := by
      funext c
      apply propext
      simp [List.mem_cons, exists_eq_or_imp]
    rw [hAll, List.map_cons, List.foldr_cons]
    exact weightedChoice_scores (hValid i) ih

theorem runSpatialReportedArea_correct (F : FanModel P R) (hCompact : IsCompact R) (rep : Reports P R)
    (complete : rep.Complete) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    ContainedBest P R size (runSpatialReportedArea F rep complete size).out := by
  let result (i : Fin (n * 2)) :=
    let p := (fanAddress n i).1
    let j := (fanAddress n i).2
    let U := (rankedPartRun F rep (prepareFans F rep).out complete p j).out
    (areaSpatialPart F p U size).out
  let valid (i : Fin (n * 2)) := fanAreaCandidate F (fanAddress n i).1 (fanAddress n i).2 size
  have hPart (i : Fin (n * 2)) : MatchesScores (result i) (valid i) :=
    areaSpatialPart_matches F (fanAddress n i).1 (fanAddress n i).2 _ size hSize
  have h := weightedFanChoices_match (List.finRange (n * 2)) result valid hPart
  have hUniverse : (fun c => ∃ i ∈ List.finRange (n * 2), valid i c) =
      fun c => CanonicalVisibilityWord P R c.1 ∧ 3 ≤ c.1.length ∧ permits size c.1.length ∧ c.2 = boundaryScore P c.1 := by
    funext c
    apply propext
    constructor
    · rintro ⟨i, _, tail, hFan, hLen, hPerm, rfl⟩
      exact ⟨F.fanWord_cons _ _ _ hFan, Nat.succ_le_succ hLen, hPerm, rfl⟩
    · obtain ⟨word, score⟩ := c
      rintro ⟨rfl | ⟨p, qs, rfl, hSee, hPair⟩, hLen, hPerm, hScore⟩
      · simp at hLen
      obtain ⟨j, hFan, _⟩ := F.routed p qs hSee hPair
      let i := (fanAddress n).symm (p, j)
      have hi : fanAddress n i = (p, j) := Equiv.apply_symm_apply _ _
      refine ⟨i, List.mem_finRange i, ?_⟩
      change fanAreaCandidate F (fanAddress n i).1 (fanAddress n i).2 size _
      rw [hi]
      exact ⟨Projection.indices qs, hFan, Nat.le_of_succ_le_succ hLen, hPerm, Prod.ext rfl hScore⟩
  rw [hUniverse] at h
  apply containedBest_of_areaWords F hCompact size
  simpa only [runSpatialReportedArea, List.map_map, Function.comp_def, result] using h

theorem runSpatialReportedArea_steps (F : FanModel P R) (rep : Reports P R) (complete : rep.Complete)
    (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    (runSpatialReportedArea F rep complete size).steps ≤
      (432 * spatialFanFactor + 14743800964) *
        (rep.edges.length * ((layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let A := prepareFans F rep
  let m := rep.edges.length
  let D := (layerCount size + 1) * (n.log2 + 4) ^ 4
  let C := 144 * spatialFanFactor + 4914600040
  let part (i : Fin (n * 2)) := rankedPartRun F rep A.out complete (fanAddress n i).1 (fanAddress n i).2
  let k (i : Fin (n * 2)) := (part i).out.size
  let fee (i : Fin (n * 2)) := (part i).steps +
    (areaSpatialPart F (fanAddress n i).1 (part i).out size).steps + 8 + 6
  have hDPos : 0 < D := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  have hLogD : n.log2 + 2 ≤ D := by
    have hPow : n.log2 + 4 ≤ (n.log2 + 4) ^ 4 := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    exact (show n.log2 + 2 ≤ n.log2 + 4 by omega).trans
      (hPow.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hFee (i : Fin (n * 2)) : fee i ≤ C * (k i + 1) * D := by
    let p := (fanAddress n i).1
    let j := (fanAddress n i).2
    let U := (part i).out
    have hArea := areaSpatialPart_steps F p U size hSize
    have hLog := logarithms_bound U.size (rankedPart_size_le F rep A.out complete p j)
    have hProd : (U.size + 1) * (layerCount size + 1) * (U.size.log2 + 4) ^ 4 ≤ (U.size + 1) * D := by
      dsimp only [D]
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hLog 4) _)
    have hScaled := Nat.mul_le_mul_left (144 * spatialFanFactor + 4914600010) hProd
    have hSide : U.size + 1 ≤ (U.size + 1) * D := Nat.le_mul_of_pos_right _ hDPos
    change 16 * U.size + 4 + (areaSpatialPart F p U size).steps + 8 + 6 ≤ C * (U.size + 1) * D
    let base := (144 * spatialFanFactor + 4914600010) * ((U.size + 1) * D)
    calc
      _ ≤ 20 * U.size + 30 + base := by dsimp only [base]; omega
      _ ≤ 30 * ((U.size + 1) * D) + base := Nat.add_le_add_right (by omega) _
      _ = _ := by dsimp only [C, base]; ring
  have hSizes : (∑ i, k i) = m := sizes_over_address F rep complete A.out
  have hAll : (List.finRange (n * 2)).toFinset = Finset.univ := by ext i; simp
  have hSum : ((List.finRange (n * 2)).map fee).sum ≤ C * (m + 2 * n) * D := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _), hAll]
    apply (Finset.sum_le_sum (fun i _ => hFee i)).trans_eq
    simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_one, hSizes]
    push_cast
    ring
  have hPrepare : A.steps ≤ 840 * (m * (n.log2 + 2)) := prepare_steps_of_covers_cycle F rep hCycle hm
  have hPrepare' := hPrepare.trans (Nat.mul_le_mul_left 840 (Nat.mul_le_mul_left m hLogD))
  have hScale : C * (m + 2 * n) * D ≤ 3 * C * (m * D) := calc
    _ ≤ C * (3 * m) * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by change n ≤ m at hCycle; omega))
    _ = _ := by ring
  have hCharge : 0 < m * D := Nat.mul_pos hm hDPos
  have hRun := hSum.trans hScale
  simp only [runSpatialReportedArea, List.map_map, Function.comp_def]
  change A.steps + ((List.finRange (n * 2)).map fee).sum + 4 ≤ _
  change _ ≤ (432 * spatialFanFactor + 14743800964) * (m * D)
  have hCoeff : 3 * C + 844 = 432 * spatialFanFactor + 14743800964 := by dsimp only [C]; ring
  rw [← hCoeff, Nat.add_mul]
  omega

theorem runSpatialReportedArea_verified (F : FanModel P R) (hCompact : IsCompact R) (rep : Reports P R)
    (complete : rep.Complete) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t)
    (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    ContainedBest P R size (runSpatialReportedArea F rep complete size).out ∧
      (runSpatialReportedArea F rep complete size).steps ≤
        (432 * spatialFanFactor + 14743800964) *
          (rep.edges.length * ((layerCount size + 1) * (n.log2 + 4) ^ 4)) :=
  ⟨runSpatialReportedArea_correct F hCompact rep complete size hSize,
    runSpatialReportedArea_steps F rep complete size hSize hCycle hm⟩

end ConvexLean.PolygonVisibility.FanPrepare
