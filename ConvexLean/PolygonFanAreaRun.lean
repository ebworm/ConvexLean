import ConvexLean.PolygonVisibleArea
import ConvexLean.PolygonReportedEvaluationCost
import ConvexLean.AreaRecordedRate

/-! Run the recorded-area traversal separately in each ranked visibility fan. -/
namespace ConvexLean.PolygonVisibility.FanPrepare

open Cost (Counted)
open AreaBuckets (SupportBatch)
open AreaRecurrence (Prefix RankMap layerCount solvePreparedAnchor recoverAt)
open EmptyDagSolve (WeightedCandidate weightedChoice)
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def areaRankMap {p : Fin n} {S : Set (Projection.RightVertex P p)} (U : RankedPart S) : RankMap n :=
  fun i => if hi : i < U.size then some (U.labels ⟨i, hi⟩) else none

def areaPartPrefix (B : SupportBatch) (p : Fin n) {S : Set (Projection.RightVertex P p)} (U : RankedPart S)
    (size : Option ℕ) : Counted (Option (Prefix (Fin n))) :=
  if hm : U.size = 0 then ⟨none, 6⟩ else
    let hx := Terrain_capped U.terrain
    let a := CutSchedule.TerrainSparse.prepare U.terrain hx ⟨0, Nat.pos_of_ne_zero hm⟩
    let r := solvePreparedAnchor B a.out.graph (areaRankMap U) (fun v => P.pt v - P.pt p) size
    ⟨r.out, a.steps + r.steps + 8⟩

theorem areaPartPrefix_steps (B : SupportBatch) (p : Fin n) {S : Set (Projection.RightVertex P p)} (U : RankedPart S)
    (size : Option ℕ) : (areaPartPrefix B p U size).steps ≤
      (144 * B.factor + 4914600010) * ((U.size + 1) * (layerCount size + 1) * (U.size.log2 + 4) ^ 4) := by
  let k := U.size
  let L := layerCount size + 1
  let D := k.log2 + 4
  let bound := (k + 1) * L * D ^ 4
  have hk : k + 1 ≤ bound := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold D; omega)))
  by_cases hm : k = 0
  · have hn : (6 : ℕ) ≤ 144 * B.factor + 4914600010 := by omega
    change U.size = 0 at hm
    rw [areaPartPrefix, dite_eq_left hm]
    exact hn.trans (Nat.le_mul_of_pos_right _ ((Nat.succ_pos _).trans_le hk))
  · have hx := Terrain_capped U.terrain
    let first : Fin k := ⟨0, Nat.pos_of_ne_zero hm⟩
    let a := CutSchedule.TerrainSparse.prepare U.terrain hx first
    let r := solvePreparedAnchor B a.out.graph (areaRankMap U) (fun v => P.pt v - P.pt p) size
    have hPad : 2 ^ (k.log2 + 1) ≤ 2 * (k + 1) := by
      rw [pow_succ, Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left _ ((Nat.log2_self_le hm).trans (Nat.le_succ _))
    have hD : k.log2 + 2 ≤ D ^ 4 := calc
      _ ≤ D := by unfold D; omega
      _ ≤ _ := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by unfold D; omega))
    have hA : a.steps ≤ 4910000000 * bound :=
      (CutSchedule.TerrainSparse.prepare_steps U.terrain hx first).trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hD))
    have hRun : r.steps ≤ (144 * B.factor + 4600000) * bound := calc
      _ ≤ (72 * B.factor + 2300000) * L * 2 ^ (k.log2 + 1) * D ^ 4 :=
        AreaRecurrence.solvePreparedAnchor_terrain_steps B a.out hx _ _ size
      _ ≤ (72 * B.factor + 2300000) * L * (2 * (k + 1)) * D ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPad)
      _ = _ := by unfold bound; ring
    change U.size ≠ 0 at hm
    rw [areaPartPrefix, dite_eq_right hm]
    change a.steps + r.steps + 8 ≤ (144 * B.factor + 4914600010) * bound
    simp only [Nat.add_mul, Nat.mul_assoc] at ⊢ hRun
    omega

def areaPart (B : SupportBatch) (p : Fin n) {S : Set (Projection.RightVertex P p)} (U : RankedPart S)
    (size : Option ℕ) : Counted (Option (WeightedCandidate n)) :=
  let result := areaPartPrefix B p U size
  let recovered := recoverAt p result.out
  ⟨recovered.out, result.steps + recovered.steps + 4⟩

theorem areaPart_steps (B : SupportBatch) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) (size : Option ℕ)
    (hLength : ∀ tip, (areaPartPrefix B p U size).out = some tip → tip.word.length ≤ U.size) :
    (areaPart B p U size).steps ≤
      (144 * B.factor + 4914600010) * ((U.size + 1) * (layerCount size + 1) * (U.size.log2 + 4) ^ 4) +
      4 * U.size + 12 := by
  let r := areaPartPrefix B p U size
  have hRecovery : (recoverAt p r.out).steps ≤ 4 * U.size + 8 := by
    cases h : r.out with
    | none => simp only [AreaRecurrence.recoverAt]; omega
    | some tip =>
      have hLen := hLength tip h
      simp only [AreaRecurrence.recoverAt, tip.recover_spec.2]
      omega
  have hPrefix := areaPartPrefix_steps B p U size
  change r.steps + (recoverAt p r.out).steps + 4 ≤ _
  change r.steps ≤ _ at hPrefix
  omega

def runReportedArea (B : SupportBatch) (F : FanModel P R) (rep : Reports P R) (hComplete : rep.Complete)
    (size : Option ℕ) : Counted (Option (WeightedCandidate n)) :=
  let prepared := prepareFans F rep
  let outcomes := (List.finRange (n * 2)).map fun i =>
    let p := (fanAddress n i).1
    let j := (fanAddress n i).2
    let ranked := rankedPartRun F rep prepared.out hComplete p j
    let result := areaPart B p ranked.out size
    (⟨result.out, ranked.steps + result.steps + 8⟩ : Counted (Option (WeightedCandidate n)))
  ⟨(outcomes.map Counted.out).foldr weightedChoice none,
    prepared.steps + (outcomes.map fun r => r.steps + 6).sum + 4⟩

theorem runReportedArea_steps (B : SupportBatch) (F : FanModel P R) (rep : Reports P R)
    (hComplete : rep.Complete) (size : Option ℕ) (hCycle : n ≤ rep.edges.length)
    (hm : 0 < rep.edges.length)
    (hLength : ∀ p j tip,
      let U := rankedPart F rep (prepareFans F rep).out hComplete p j
      (areaPartPrefix B p U size).out = some tip → tip.word.length ≤ U.size) :
    (runReportedArea B F rep hComplete size).steps ≤
      (432 * B.factor + 14743800964) *
        (rep.edges.length * ((layerCount size + 1) * (n.log2 + 4) ^ 4)) := by
  let A := prepareFans F rep
  let m := rep.edges.length
  let D := (layerCount size + 1) * (n.log2 + 4) ^ 4
  let C := 144 * B.factor + 4914600040
  let part (i : Fin (n * 2)) := rankedPartRun F rep A.out hComplete (fanAddress n i).1 (fanAddress n i).2
  let k (i : Fin (n * 2)) := (part i).out.size
  let fee (i : Fin (n * 2)) := (part i).steps +
    (areaPart B (fanAddress n i).1 (part i).out size).steps + 8 + 6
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
    have hArea := areaPart_steps B p U size (hLength p j)
    have hLog := logarithms_bound U.size (rankedPart_size_le F rep A.out hComplete p j)
    have hProd : (U.size + 1) * (layerCount size + 1) * (U.size.log2 + 4) ^ 4 ≤ (U.size + 1) * D := by
      dsimp only [D]
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hLog 4) _)
    have hScaled := Nat.mul_le_mul_left (144 * B.factor + 4914600010) hProd
    have hSide : U.size + 1 ≤ (U.size + 1) * D := Nat.le_mul_of_pos_right _ hDPos
    change 16 * U.size + 4 + (areaPart B p U size).steps + 8 + 6 ≤ C * (U.size + 1) * D
    let base := (144 * B.factor + 4914600010) * ((U.size + 1) * D)
    calc
      _ ≤ 20 * U.size + 30 + base := by dsimp only [base]; omega
      _ ≤ 30 * ((U.size + 1) * D) + base := Nat.add_le_add_right (by omega) _
      _ = _ := by dsimp only [C, base]; ring
  have hSizes : (∑ i, k i) = m := sizes_over_address F rep hComplete A.out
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
  simp only [runReportedArea, List.map_map, Function.comp_def]
  change A.steps + ((List.finRange (n * 2)).map fee).sum + 4 ≤ _
  change _ ≤ (432 * B.factor + 14743800964) * (m * D)
  have hCoeff : 3 * C + 844 = 432 * B.factor + 14743800964 := by dsimp only [C]; ring
  rw [← hCoeff, Nat.add_mul]
  omega

end
end ConvexLean.PolygonVisibility.FanPrepare
