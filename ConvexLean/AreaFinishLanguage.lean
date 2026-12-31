import ConvexLean.AreaArrivalLanguage
import ConvexLean.AreaHistory
import ConvexLean.AreaLayerMemory

/-! The union collected by the prepared area finish pass is exactly the
set of empty polygons represented at this anchor, with original scores. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open CutSchedule.SparseCutRuns (Assembly Link ArrivalHistory AtVertex Accepts)
open CutSchedule.SparseLiveAssembly (Prepared)
open EmptyDagSolve (WeightedCandidate MatchesScores)
open Projection (RightVertex TerrainClique indices)

variable {H n : Nat}

def arrivalCandidate (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    (port : AtVertex H) (c : WeightedCandidate n) : Prop :=
  ∃ (u v : Fin C.vertices) (link : Link C u v) (word : List (Fin C.vertices)),
    link.inPort = port ∧ ArrivalHistory C (.arrived u link) word ∧
    AreaExhaustive.permits size (p :: indices (word.map verts)).length ∧
    c = (p :: indices (word.map verts), chainSum (fun v => (sheared P).pt v - (sheared P).pt p) (indices (word.map verts)))

def arrivalWords (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    (port : AtVertex H) (word : List (Fin n)) : Prop :=
  ∃ (u v : Fin C.vertices) (link : Link C u v) (ranks : List (Fin C.vertices)),
    link.inPort = port ∧ ArrivalHistory C (.arrived u link) ranks ∧
    AreaExhaustive.permits size (p :: word).length ∧ word = indices (ranks.map verts)

theorem arrivalCandidate_iff_words (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    (port : AtVertex H) (c : WeightedCandidate n) :
    arrivalCandidate P p C verts size port c ↔
      ∃ word, arrivalWords P p C verts size port word ∧
        c = (p :: word, chainSum (fun v => (sheared P).pt v - (sheared P).pt p) word) := by
  constructor
  · rintro ⟨u, v, link, ranks, hp, hArrival, hPermits, hc⟩
    exact ⟨_, ⟨u, v, link, ranks, hp, hArrival, hPermits, rfl⟩, hc⟩
  · rintro ⟨word, ⟨u, v, link, ranks, hp, hArrival, hPermits, rfl⟩, hc⟩
    exact ⟨u, v, link, ranks, hp, hArrival, hPermits, hc⟩

theorem bestArrival_matches (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    (port : AtVertex H) (tail : Fin n) (chosen : Option (Prefix (Fin n)))
    (h : Best (fun v => (sheared P).pt v - (sheared P).pt p) tail (arrivalWords P p C verts size port) chosen) :
    MatchesScores (chosen.map fun z => (p :: z.word, z.score)) (arrivalCandidate P p C verts size port) := by
  cases chosen with
  | none =>
    rintro ⟨c, hc⟩
    obtain ⟨word, hWord, _⟩ := (arrivalCandidate_iff_words P p C verts size port c).mp hc
    exact h word hWord
  | some z =>
    refine ⟨(arrivalCandidate_iff_words P p C verts size port _).mpr ⟨z.word, h.admissible, ?_⟩, ?_⟩
    · exact Prod.ext rfl h.valid
    · intro c hc
      obtain ⟨word, hWord, rfl⟩ := (arrivalCandidate_iff_words P p C verts size port c).mp hc
      exact h.maximum word hWord

private theorem inListArray {α : Type*} {a : α} (rows : Array (List α)) (i : Nat)
    (h : a ∈ rows.getD i []) : a ∈ rows.toList.flatten := by
  by_cases hi : i < rows.size
  · have hRow : rows[i] ∈ rows.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
    exact List.mem_flatten.mpr ⟨rows[i], hRow, by rwa [Array.getElem_eq_getD (h := hi)]⟩
  · have he : rows.getD i [] = [] := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none]
    simp [he] at h

theorem arrivalCandidate_represented (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    {G : OrderedGraph (Fin C.vertices)} (hX : G.Capped) (hShort : C.short = false)
    (model : CutSchedule.SparseCutRuns.ConnectionLanguage C G)
    (hClique : ∀ word, G.Clique word ↔ TerrainClique (word.map verts)) (c : WeightedCandidate n) :
    (∃ a ∈ C.ports.rightPorts.toList.flatten, arrivalCandidate P p C verts size a c) ↔
      AreaExhaustive.Represented P (sheared P) size [p] c := by
  constructor
  · rintro ⟨_, _, u, v, link, word, _, hArrival, hLen, hc⟩
    have hAccept := (CutSchedule.SparseCutRuns.arrivalHistory_iff_accepted hShort hX model word).mp ⟨u, v, link, hArrival⟩
    have hLong : 2 ≤ word.length := by simpa [Accepts] using hAccept.2
    refine ⟨p, List.mem_singleton_self _, word.map verts, by simpa using hLong,
      (hClique word).mp hAccept.1, hLen, ?_⟩
    simpa only [chainSum_sheared] using hc
  · rintro ⟨q, hq, word, hLong, hC, hLen, hc⟩
    obtain rfl : q = p := List.mem_singleton.mp hq
    let ranked := word.map verts.symm
    have hRank : ranked.map verts = word := by simp [ranked, List.map_map, Function.comp_def]
    have hAccept : Accepts G false ranked := by
      refine ⟨(hClique ranked).mpr (hRank.symm ▸ hC), Or.inr ?_⟩
      simpa [ranked] using hLong
    obtain ⟨u, v, link, hArrival⟩ := (CutSchedule.SparseCutRuns.arrivalHistory_iff_accepted hShort hX model ranked).mpr hAccept
    refine ⟨link.inPort, inListArray C.ports.rightPorts v.val link.inAt, u, v, link, ranked, rfl, hArrival, ?_, ?_⟩
    · simpa only [hRank] using hLen
    · simpa only [hRank, chainSum_sheared] using hc

theorem finishTerrain_represented (P : Input n) (p : Fin n) (C : Assembly H)
    (verts : Fin C.vertices ≃ RightVertex (sheared P) p) (size : Option Nat)
    {G : OrderedGraph (Fin C.vertices)} (hX : G.Capped) (hShort : C.short = false)
    (model : CutSchedule.SparseCutRuns.ConnectionLanguage C G)
    (hClique : ∀ word, G.Clique word ↔ TerrainClique (word.map verts))
    (prep : Prepared H) (hPorts : prep.ports = C.ports) (states : AreaState n)
    (hState : ∀ a ∈ prep.ports.rightPorts.toList.flatten,
      MatchesScores ((getPort prep (states.getD (layerCount size - 1) #[]) a.port).map
        fun z => (p :: z.word, z.score)) (arrivalCandidate P p C verts size a)) :
    MatchesScores ((finishTerrain prep size states).out.map fun z => (p :: z.word, z.score))
      (AreaExhaustive.Represented P (sheared P) size [p]) := by
  have h := finishTerrain_matches prep size states p (arrivalCandidate P p C verts size) hState
  have he : (fun c => ∃ a ∈ prep.ports.rightPorts.toList.flatten, arrivalCandidate P p C verts size a c) =
      AreaExhaustive.Represented P (sheared P) size [p] := by
    funext c
    apply propext
    rw [hPorts]
    exact arrivalCandidate_represented P p C verts size hX hShort model hClique c
  rwa [he] at h

end ConvexLean.AreaRecurrence
