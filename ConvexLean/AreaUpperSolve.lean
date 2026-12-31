import ConvexLean.AreaUpperCertified
import ConvexLean.AreaSupportSolve

/-! Run the geometric area solver on the ranked terrain at every input point. -/
namespace ConvexLean.AreaRecurrence

open AreaBuckets (UpperHullBuilder)
open Cost (Counted)
open EmptyDagSolve (MatchesScores WeightedCandidate)
open Projection (GeneralPosition RightVertex TerrainClique prepareSizedRayTerrain)

noncomputable section

variable {n k : ℕ}

theorem ranked_anchor_geometry (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (hX : Function.Injective fun v => (Q.pt v).1) (vertex : Fin k → Fin n) (hVertex : Function.Injective vertex) :
    RankedGeometry vertex (fun v => Q.pt v - Q.pt p) := by
  constructor
  · intro u v h
    change (Q.pt (vertex u)).1 - (Q.pt p).1 = (Q.pt (vertex v)).1 - (Q.pt p).1 at h
    exact hVertex (hX (sub_left_inj.mp h))
  · intro u a b hua hub hab
    have hTranslate : orient (Q.pt (vertex u) - Q.pt p) (Q.pt (vertex a) - Q.pt p) (Q.pt (vertex b) - Q.pt p) =
        orient (Q.pt (vertex u)) (Q.pt (vertex a)) (Q.pt (vertex b)) := by
      simp only [orient, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hTranslate]
    exact hGP _ _ _ (fun h => hua (hVertex h)) (fun h => hub (hVertex h)) (fun h => hab (hVertex h))

def solvePointUpperAnchor (builder : UpperHullBuilder) (Q : Input n) (p : Fin n) (hGP : GeneralPosition Q)
    (hX : Function.Injective fun v => (Q.pt v).1) (size : Option Nat) : Counted (Option (Prefix (Fin n))) :=
  let ranked := prepareSizedRayTerrain Q p hGP
  if hZero : ranked.out.size = 0 then ⟨none, ranked.steps + 8⟩ else
    let first : Fin ranked.out.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let prepared := CutSchedule.TerrainSparse.prepare ranked.out.terrain ranked.out.capped first
    let vertex := fun i => (ranked.out.vertices i).val
    let rankVertex : RankMap n := fun i => if hi : i < ranked.out.size then some (vertex ⟨i, hi⟩) else none
    have hRank : ∀ i : Fin ranked.out.size, rankVertex i.val = some (vertex i) := fun i => by simp [rankVertex]
    let geometry := ranked_anchor_geometry Q p hGP hX vertex (fun _ _ he => ranked.out.vertices.injective (Subtype.ext he))
    let result := solvePreparedUpperAnchorWithGraph prepared.out.setup.family prepared.out.setup.lastBound first
      (fun a b => (prepared.out.setup.test a b).out) builder vertex rankVertex hRank (fun v => Q.pt v - Q.pt p) geometry
      size prepared.out.graph prepared.out.graph_eq
    ⟨result.out, ranked.steps + prepared.steps + result.steps + 12⟩

private theorem rankedCandidate_equiv_represented (P : Input n) (p : Fin n) {G : OrderedGraph (Fin k)}
    (verts : Fin k ≃ RightVertex (sheared P) p) (hClique : ∀ word, G.Clique word ↔ TerrainClique (word.map verts))
    (size : Option Nat) :
    RankedCandidate G (fun v => (verts v).val) p (fun v => (sheared P).pt v - (sheared P).pt p) size =
      AreaExhaustive.Represented P (sheared P) size [p] := by
  funext candidate
  apply propext
  have hIndices (word : List (Fin k)) : Projection.indices (word.map verts) = word.map (fun v => (verts v).val) := by
    simp only [Projection.indices, List.map_map, Function.comp_def]
  constructor
  · rintro ⟨ranks, hG, hLen, hPermit, hCandidate⟩
    refine ⟨p, List.mem_singleton_self _, ranks.map verts, by simpa using hLen, (hClique _).mp hG, ?_, ?_⟩
    · simpa only [hIndices] using hPermit
    · rw [hIndices, ← chainSum_sheared]
      exact hCandidate
  · rintro ⟨q, hq, word, hLen, hTerrain, hPermit, hCandidate⟩
    obtain rfl := List.mem_singleton.mp hq
    let ranks := word.map verts.symm
    have hWord : ranks.map verts = word := by simp [ranks, List.map_map, Function.comp_def]
    have hMapped := (hIndices ranks).symm.trans (congrArg Projection.indices hWord)
    refine ⟨ranks, (hClique _).mpr (hWord.symm ▸ hTerrain), by simpa [ranks] using hLen, ?_, ?_⟩
    · simpa only [hMapped] using hPermit
    · rw [hMapped, chainSum_sheared]
      exact hCandidate

theorem solvePointUpperAnchor_matches (builder : UpperHullBuilder) (P : Input n) (p : Fin n)
    (hGP : GeneralPosition (sheared P)) (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    MatchesScores ((solvePointUpperAnchor builder (sheared P) p hGP (sheared_x_injective P) size).out.map
      fun z => (p :: z.word, z.score)) (AreaExhaustive.Represented P (sheared P) size [p]) := by
  let ranked := prepareSizedRayTerrain (sheared P) p hGP
  by_cases hZero : ranked.out.size = 0
  · change (prepareSizedRayTerrain (sheared P) p hGP).out.size = 0 at hZero
    simp only [solvePointUpperAnchor, dite_eq_left hZero, Option.map_none]
    change ¬ ∃ a, AreaExhaustive.Represented P (sheared P) size [p] a
    rintro ⟨a, q, hq, word, hLen, _⟩
    obtain rfl := List.mem_singleton.mp hq
    cases word with
    | nil => simp at hLen
    | cons x xs =>
      have hx := (ranked.out.vertices.symm x).isLt
      have hz : ranked.out.size = 0 := hZero
      omega
  · let first : Fin ranked.out.size := ⟨0, Nat.pos_of_ne_zero hZero⟩
    let prepared := (CutSchedule.TerrainSparse.prepare ranked.out.terrain ranked.out.capped first).out
    let vertex := fun i => (ranked.out.vertices i).val
    let rankVertex : RankMap n := fun i => if hi : i < ranked.out.size then some (vertex ⟨i, hi⟩) else none
    have hRank (i : Fin ranked.out.size) : rankVertex i.val = some (vertex i) := by simp [rankVertex]
    have hNone (i : Nat) (hi : ranked.out.size ≤ i) : rankVertex i = none := by
      simp only [rankVertex, dite_eq_right (Nat.not_lt.mpr hi)]
    let geometry := ranked_anchor_geometry (sheared P) p hGP (sheared_x_injective P) vertex
      (fun _ _ he => ranked.out.vertices.injective (Subtype.ext he))
    have h := solvePreparedUpperAnchor_ranked_matches prepared.setup.family Nat.lt_log2_self.le ranked.out.capped
      prepared.setup.lastBound first (fun a b => (prepared.setup.test a b).out) (prepared.setup.test_spec ranked.out.capped)
      builder vertex rankVertex hRank (fun v => (sheared P).pt v - (sheared P).pt p) geometry size p hNone hSize
    rw [rankedCandidate_equiv_represented P p ranked.out.vertices ranked.out.cliques size] at h
    change (prepareSizedRayTerrain (sheared P) p hGP).out.size ≠ 0 at hZero
    simpa only [solvePointUpperAnchor, dite_eq_right hZero, solvePreparedUpperAnchorWithGraph_eq] using h

def solveUpperRecordedTerrain (builder : UpperHullBuilder) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) : Counted (Option (WeightedCandidate n)) :=
  let memo := EmptyDenseSolve.memoSheared P
  let hQ : GeneralPosition memo.out.val := memo.out.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let hX : Function.Injective (fun v => (memo.out.val.pt v).1) := memo.out.property.symm ▸ sheared_x_injective P
  let result := runAnchors (fun p => solvePointUpperAnchor builder memo.out.val p hQ hX size) (List.finRange n)
  ⟨result.out, memo.steps + result.steps + 8⟩

theorem solveUpperRecordedTerrain_correct (builder : UpperHullBuilder) (P : Input n) (hGP : GeneralPosition P)
    (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t) :
    AreaExhaustive.GeometricBest P size (solveUpperRecordedTerrain builder P hGP size).out := by
  let memo := EmptyDenseSolve.memoSheared P
  let hQ : GeneralPosition memo.out.val := memo.out.property.symm ▸ (generalPosition_sheared_iff P).mpr hGP
  let hX : Function.Injective (fun v => (memo.out.val.pt v).1) := memo.out.property.symm ▸ sheared_x_injective P
  let solve := fun p => solvePointUpperAnchor builder memo.out.val p hQ hX size
  have hSolve (p : Fin n) : MatchesScores ((solve p).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P (sheared P) size [p]) := by
    have h (Q : Input n) (he : Q = sheared P) (hGQ : GeneralPosition Q) (hXQ : Function.Injective fun v => (Q.pt v).1) :
        MatchesScores ((solvePointUpperAnchor builder Q p hGQ hXQ size).out.map fun z => (p :: z.word, z.score))
          (AreaExhaustive.Represented P (sheared P) size [p]) := by
      subst Q
      exact solvePointUpperAnchor_matches builder P p hGQ size hSize
    exact h memo.out.val memo.out.property hQ hX
  exact solveAll_correct P hGP size solve hSolve

end
end ConvexLean.AreaRecurrence
