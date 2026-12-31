import ConvexLean.PolygonFanAreaCorrect
import ConvexLean.AreaSpatialUpperSolve

/-! A ranked polygon fan uses the concrete spatial hull queries at
its recorded cuts. -/

noncomputable section

namespace ConvexLean.PolygonVisibility.FanPrepare

open Cost (Counted)
open AreaBuckets (spatialUpperHullBuilder)
open AreaExhaustive (permits)
open AreaRecurrence (Prefix RankedCandidate RankedGeometry layerCount recoverAt solvePreparedUpperAnchor
  solvePreparedUpperAnchorWithGraph solvePreparedUpperAnchorWithGraph_eq)
open EmptyDagSolve (MatchesScores WeightedCandidate)
open PolygonArea (boundaryScore)

variable {n : ℕ} {P : Input n} {R : Set Point}

abbrev spatialFanFactor : ℕ := spatialUpperHullBuilder.factor + 500070

private theorem areaSpatialRankMap_some {p : Fin n} {S : Set (Projection.RightVertex P p)} (U : RankedPart S)
    (i : Fin U.size) : areaRankMap U i.val = some (U.labels i) := by
  simp only [areaRankMap, dite_eq_left i.isLt]

private theorem areaSpatialRankMap_none {p : Fin n} {S : Set (Projection.RightVertex P p)} (U : RankedPart S)
    (i : ℕ) (hi : U.size ≤ i) : areaRankMap U i = none := by
  simp only [areaRankMap, dite_eq_right (Nat.not_lt.mpr hi)]

private theorem areaSpatialGeometry (F : FanModel P R) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) : RankedGeometry U.labels (fun v => P.pt v - P.pt p) :=
  AreaRecurrence.ranked_anchor_geometry P p F.generalPosition F.horizontal U.labels U.labels_injective

def areaSpatialPartPrefix (F : FanModel P R) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) (size : Option ℕ) : Counted (Option (Prefix (Fin n))) :=
  if hm : U.size = 0 then ⟨none, 6⟩ else
    let first : Fin U.size := ⟨0, Nat.pos_of_ne_zero hm⟩
    let prepared := CutSchedule.TerrainSparse.prepare U.terrain (Terrain_capped U.terrain) first
    let result := solvePreparedUpperAnchorWithGraph prepared.out.setup.family prepared.out.setup.lastBound first
      (fun a b => (prepared.out.setup.test a b).out) spatialUpperHullBuilder U.labels (areaRankMap U)
      (areaSpatialRankMap_some U) (fun v => P.pt v - P.pt p) (areaSpatialGeometry F p U) size
      prepared.out.graph prepared.out.graph_eq
    ⟨result.out, prepared.steps + result.steps + 8⟩

theorem areaSpatialPartPrefix_matches (F : FanModel P R) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores ((areaSpatialPartPrefix F p U size).out.map fun z => (p :: z.word, z.score))
      (RankedCandidate U.terrain.visibilityGraph U.labels p (fun v => P.pt v - P.pt p) size) := by
  by_cases hZero : U.size = 0
  · rw [areaSpatialPartPrefix, dite_eq_left hZero]
    change ¬∃ a, RankedCandidate U.terrain.visibilityGraph U.labels p _ size a
    rintro ⟨a, ranks, _, hLen, _, _⟩
    cases ranks with
    | nil => simp at hLen
    | cons r rs => have h := r.isLt; omega
  · let first : Fin U.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let hX := Terrain_capped U.terrain
    let prepared := (CutSchedule.TerrainSparse.prepare U.terrain hX first).out
    have h := AreaRecurrence.solvePreparedUpperAnchor_ranked_matches prepared.setup.family Nat.lt_log2_self.le hX
      prepared.setup.lastBound first (fun a b => (prepared.setup.test a b).out) (prepared.setup.test_spec hX)
      spatialUpperHullBuilder U.labels (areaRankMap U) (areaSpatialRankMap_some U) (fun v => P.pt v - P.pt p)
      (areaSpatialGeometry F p U) size p (areaSpatialRankMap_none U) hSize
    simp only [areaSpatialPartPrefix, dite_eq_right hZero, solvePreparedUpperAnchorWithGraph_eq]
    exact h

theorem areaSpatialPartPrefix_length (F : FanModel P R) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t)
    (tip : Prefix (Fin n)) (hTip : (areaSpatialPartPrefix F p U size).out = some tip) : tip.word.length ≤ U.size := by
  have h := areaSpatialPartPrefix_matches F p U size hSize
  rw [hTip] at h
  obtain ⟨ranks, hc, _, _, he⟩ := h.1
  have hRanks := Finset.card_le_univ (s := ranks.toFinset)
  rw [List.toFinset_card_of_nodup hc.nodup, Fintype.card_fin] at hRanks
  have hWord := List.cons.inj (congrArg Prod.fst he)
  rw [hWord.2, List.length_map]
  exact hRanks

def areaSpatialPart (F : FanModel P R) (p : Fin n) {S : Set (Projection.RightVertex P p)} (U : RankedPart S)
    (size : Option ℕ) : Counted (Option (WeightedCandidate n)) :=
  let scored := areaSpatialPartPrefix F p U size
  let recovered := recoverAt p scored.out
  ⟨recovered.out, scored.steps + recovered.steps + 4⟩

theorem areaSpatialPart_matches (F : FanModel P R) (p : Fin n) (j : Bool)
    (U : RankedPart (F.part p j)) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores (areaSpatialPart F p U size).out (fanAreaCandidate F p j size) := by
  change MatchesScores (recoverAt p (areaSpatialPartPrefix F p U size).out).out _
  rw [AreaRecurrence.recoverAt_correct]
  have hEquiv : RankedCandidate U.terrain.visibilityGraph U.labels p (fun v => P.pt v - P.pt p) size =
      fanAreaCandidate F p j size := by
    funext c
    apply propext
    constructor
    · rintro ⟨ranks, hClique, hLen, hPermit, rfl⟩
      refine ⟨ranks.map U.labels, (U.fanWord_iff F j _).mpr ⟨ranks, rfl, hClique⟩, ?_, hPermit, ?_⟩
      · simpa only [List.length_map] using hLen
      · exact Prod.ext rfl (AreaRecurrence.chainSum_anchor P p _)
    · rintro ⟨tail, hFan, hLen, hPermit, hEq⟩
      obtain ⟨ranks, rfl, hClique⟩ := (U.fanWord_iff F j tail).mp hFan
      refine ⟨ranks, hClique, ?_, hPermit, ?_⟩
      · simpa only [List.length_map] using hLen
      · simpa only [AreaRecurrence.chainSum_anchor] using hEq
  rw [← hEquiv]
  exact areaSpatialPartPrefix_matches F p U size hSize

theorem areaSpatialPartPrefix_steps (F : FanModel P R) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) (size : Option ℕ) :
    (areaSpatialPartPrefix F p U size).steps ≤
      (144 * spatialFanFactor + 4914600010) * ((U.size + 1) * (layerCount size + 1) * (U.size.log2 + 4) ^ 4) := by
  let k := U.size
  let L := layerCount size + 1
  let D := k.log2 + 4
  let bound := (k + 1) * L * D ^ 4
  have hBound : k + 1 ≤ bound := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold D; omega)))
  by_cases hm : k = 0
  · have hSix : (6 : ℕ) ≤ 144 * spatialFanFactor + 4914600010 := by omega
    change U.size = 0 at hm
    rw [areaSpatialPartPrefix, dite_eq_left hm]
    exact hSix.trans (Nat.le_mul_of_pos_right _ ((Nat.succ_pos _).trans_le hBound))
  · let hx := Terrain_capped U.terrain
    let first : Fin k := ⟨0, Nat.pos_of_ne_zero hm⟩
    let prepared := CutSchedule.TerrainSparse.prepare U.terrain hx first
    let result := solvePreparedUpperAnchor prepared.out.setup.family prepared.out.setup.lastBound first
      (fun a b => (prepared.out.setup.test a b).out) spatialUpperHullBuilder U.labels (areaRankMap U)
      (areaSpatialRankMap_some U) (fun v => P.pt v - P.pt p) (areaSpatialGeometry F p U) size
    have hPad : 2 ^ (k.log2 + 1) ≤ 2 * (k + 1) := by
      rw [pow_succ, Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left _ ((Nat.log2_self_le hm).trans (Nat.le_succ _))
    have hD : k.log2 + 2 ≤ D ^ 4 := calc
      _ ≤ D := by unfold D; omega
      _ ≤ _ := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by unfold D; omega))
    have hPrepare : prepared.steps ≤ 4910000000 * bound :=
      (CutSchedule.TerrainSparse.prepare_steps U.terrain hx first).trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hD))
    have hRun : result.steps ≤ (144 * spatialFanFactor + 4600000) * bound := calc
      _ ≤ (72 * spatialFanFactor + 2300000) * L * 2 ^ (k.log2 + 1) * D ^ 4 :=
        AreaRecurrence.solvePreparedUpperAnchor_terrain_steps spatialUpperHullBuilder prepared.out hx U.labels (areaRankMap U)
          (areaSpatialRankMap_some U) (fun v => P.pt v - P.pt p) (areaSpatialGeometry F p U) size
      _ ≤ (72 * spatialFanFactor + 2300000) * L * (2 * (k + 1)) * D ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPad)
      _ = _ := by unfold bound; ring
    change U.size ≠ 0 at hm
    simp only [areaSpatialPartPrefix, dite_eq_right hm, solvePreparedUpperAnchorWithGraph_eq]
    change prepared.steps + result.steps + 8 ≤ (144 * spatialFanFactor + 4914600010) * bound
    simp only [Nat.add_mul, Nat.mul_assoc] at ⊢ hRun
    omega

theorem areaSpatialPart_steps (F : FanModel P R) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    (areaSpatialPart F p U size).steps ≤
      (144 * spatialFanFactor + 4914600010) * ((U.size + 1) * (layerCount size + 1) * (U.size.log2 + 4) ^ 4) +
      4 * U.size + 12 := by
  let result := areaSpatialPartPrefix F p U size
  have hRecover : (recoverAt p result.out).steps ≤ 4 * U.size + 8 := by
    cases he : result.out with
    | none => simp only [recoverAt]; omega
    | some tip =>
      have hLen := areaSpatialPartPrefix_length F p U size hSize tip he
      simp only [recoverAt, tip.recover_spec.2]
      omega
  have hPrefix := areaSpatialPartPrefix_steps F p U size
  change result.steps + (recoverAt p result.out).steps + 4 ≤ _
  change result.steps ≤ _ at hPrefix
  omega

end ConvexLean.PolygonVisibility.FanPrepare
