import ConvexLean.PolygonFanAreaRun
import ConvexLean.AreaPreparedCertified

/-! The local area maxima combine into a maximum over all contained convex polygons. -/
namespace ConvexLean.PolygonVisibility.FanPrepare

open AreaBuckets (SupportBatch)
open AreaExhaustive (permits)
open AreaRecurrence (Prefix RankedCandidate solvePreparedAnchor recoverAt)
open EmptyDagSolve (MatchesScores WeightedCandidate weightedChoice weightedChoice_scores)
open PolygonArea (boundaryScore)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

def fanAreaCandidate (F : FanModel P R) (p : Fin n) (j : Bool) (size : Option ℕ) (c : WeightedCandidate n) : Prop :=
  ∃ tail, F.fanWord p j tail ∧ 2 ≤ tail.length ∧ permits size (p :: tail).length ∧
    c = (p :: tail, boundaryScore P (p :: tail))

private theorem areaPartPrefix_matches (B : SupportBatch) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores ((areaPartPrefix B p U size).out.map fun z => (p :: z.word, z.score))
      (RankedCandidate U.terrain.visibilityGraph U.labels p (fun v => P.pt v - P.pt p) size) := by
  by_cases hZero : U.size = 0
  · rw [areaPartPrefix, dite_eq_left hZero]
    change ¬ ∃ a, RankedCandidate U.terrain.visibilityGraph U.labels p _ size a
    rintro ⟨a, ranks, _, hLen, _, _⟩
    cases ranks with
    | nil => simp at hLen
    | cons r rs => have h := r.isLt; omega
  · let first : Fin U.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let hX := Terrain_capped U.terrain
    let prepared := (CutSchedule.TerrainSparse.prepare U.terrain hX first).out
    have hSome (i : Fin U.size) : areaRankMap U i.val = some (U.labels i) := by
      simp only [areaRankMap, dite_eq_left i.isLt]
    have hNone (i : ℕ) (hi : U.size ≤ i) : areaRankMap U i = none := by
      simp only [areaRankMap, dite_eq_right (Nat.not_lt.mpr hi)]
    have h := AreaRecurrence.solvePreparedAnchor_ranked_matches B prepared.setup.family Nat.lt_log2_self.le hX
      prepared.setup.lastBound first (fun a b => (prepared.setup.test a b).out) (prepared.setup.test_spec hX)
      U.labels p (fun v => P.pt v - P.pt p) (areaRankMap U) hSome hNone size hSize
    rw [areaPartPrefix, dite_eq_right hZero]
    change MatchesScores ((solvePreparedAnchor B prepared.graph (areaRankMap U)
      (fun v => P.pt v - P.pt p) size).out.map fun z => (p :: z.word, z.score)) _
    rwa [prepared.graph_eq]

private theorem areaPartPrefix_length (B : SupportBatch) (p : Fin n) {S : Set (Projection.RightVertex P p)}
    (U : RankedPart S) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t)
    (tip : Prefix (Fin n)) (hTip : (areaPartPrefix B p U size).out = some tip) : tip.word.length ≤ U.size := by
  have h := areaPartPrefix_matches B p U size hSize
  rw [hTip] at h
  obtain ⟨ranks, hc, _, _, he⟩ := h.1
  have hRanks := Finset.card_le_univ (s := ranks.toFinset)
  rw [List.toFinset_card_of_nodup hc.nodup, Fintype.card_fin] at hRanks
  have hWord := List.cons.inj (congrArg Prod.fst he)
  rw [hWord.2, List.length_map]
  exact hRanks

theorem areaPart_matches (B : SupportBatch) (F : FanModel P R) (p : Fin n) (j : Bool)
    (U : RankedPart (F.part p j)) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores (areaPart B p U size).out (fanAreaCandidate F p j size) := by
  change MatchesScores (recoverAt p (areaPartPrefix B p U size).out).out _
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
  exact areaPartPrefix_matches B p U size hSize

private theorem fold_scores {I : Type*} (indices : List I) (result : I → Option (WeightedCandidate n))
    (valid : I → WeightedCandidate n → Prop) (hValid : ∀ i, MatchesScores (result i) (valid i)) :
    MatchesScores ((indices.map result).foldr weightedChoice none) (fun c => ∃ i ∈ indices, valid i c) := by
  induction indices with
  | nil => simp [MatchesScores]
  | cons i rest ih =>
    have hAll : (fun c => ∃ j ∈ i :: rest, valid j c) = fun c => valid i c ∨ ∃ j ∈ rest, valid j c := by
      funext c
      apply propext
      simp [List.mem_cons, exists_eq_or_imp]
    rw [hAll, List.map_cons, List.foldr_cons]
    exact weightedChoice_scores (hValid i) ih

theorem runReportedArea_correct_of_parts (B : SupportBatch) (F : FanModel P R) (hCompact : IsCompact R)
    (rep : Reports P R) (complete : rep.Complete) (size : Option ℕ)
    (hPart : ∀ p j, let U := (rankedPartRun F rep (prepareFans F rep).out complete p j).out
      MatchesScores (areaPart B p U size).out (fanAreaCandidate F p j size)) :
    ContainedBest P R size (runReportedArea B F rep complete size).out := by
  let result (i : Fin (n * 2)) :=
    let p := (fanAddress n i).1
    let U := (rankedPartRun F rep (prepareFans F rep).out complete p (fanAddress n i).2).out
    (areaPart B p U size).out
  let valid (i : Fin (n * 2)) := fanAreaCandidate F (fanAddress n i).1 (fanAddress n i).2 size
  have h := fold_scores (List.finRange (n * 2)) result valid (fun i => hPart (fanAddress n i).1 (fanAddress n i).2)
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
      · obtain ⟨j, hFan, _⟩ := F.routed p qs hSee hPair
        let i := (fanAddress n).symm (p, j)
        have hi : fanAddress n i = (p, j) := Equiv.apply_symm_apply _ _
        refine ⟨i, List.mem_finRange i, ?_⟩
        change fanAreaCandidate F (fanAddress n i).1 (fanAddress n i).2 size _
        rw [hi]
        exact ⟨Projection.indices qs, hFan, Nat.le_of_succ_le_succ hLen, hPerm, Prod.ext rfl hScore⟩
  rw [hUniverse] at h
  apply containedBest_of_areaWords F hCompact size
  simpa only [runReportedArea, List.map_map, Function.comp_def, result] using h

theorem runReportedArea_verified (B : SupportBatch) (F : FanModel P R) (hCompact : IsCompact R)
    (rep : Reports P R) (complete : rep.Complete) (size : Option ℕ) (hSize : ∀ t, size = some t → 3 ≤ t)
    (hCycle : n ≤ rep.edges.length) (hm : 0 < rep.edges.length) :
    ContainedBest P R size (runReportedArea B F rep complete size).out ∧
    (runReportedArea B F rep complete size).steps ≤ (432 * B.factor + 14743800964) *
      (rep.edges.length * ((AreaRecurrence.layerCount size + 1) * (n.log2 + 4) ^ 4)) :=
  ⟨runReportedArea_correct_of_parts B F hCompact rep complete size (fun p j => areaPart_matches B F p j _ size hSize),
    runReportedArea_steps B F rep complete size hCycle hm (fun p j => areaPartPrefix_length B p _ size hSize)⟩

end
end ConvexLean.PolygonVisibility.FanPrepare
