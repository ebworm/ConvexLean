import ConvexLean.AreaRuntimeHistories

/-! The terminal area pass optimizes over the accepted words of an arbitrary
ranked graph. Ranks can represent a proper subset of an anchor's vertices. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open CutSchedule.SparseCutRuns (Assembly Accepts AtVertex ConnectionLanguage)
open CutSchedule.SparseLiveAssembly (Prepared)
open EmptyDagSolve (MatchesScores WeightedCandidate)

variable {H k n : Nat}

def RankedCandidate (G : OrderedGraph (Fin k)) (vertex : Fin k → Fin n) (anchor : Fin n)
    (vectors : Fin n → Point) (size : Option Nat) (c : WeightedCandidate n) : Prop :=
  ∃ ranks, G.Clique ranks ∧ 2 ≤ ranks.length ∧
    AreaExhaustive.permits size (anchor :: ranks.map vertex).length ∧
    c = (anchor :: ranks.map vertex, chainSum vectors (ranks.map vertex))

private theorem runtimeInput_ranked_finish (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (anchor : Fin n) (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t)
    (i : ArrivingPort C) (word : List (Fin n)) :
    (physicalPorts C vertex).runtimeInput size (layerCount size - 1) i word ↔
      inputHistory C vertex i word ∧ AreaExhaustive.permits size (anchor :: word).length := by
  cases size with
  | none =>
    simpa only [Ports.runtimeInput, AreaExhaustive.permits, and_true] using
      inputHistory_any_iff C vertex i word
  | some t =>
    have ht := hSize t rfl
    have hLayer : layerCount (some t) - 1 = (t - 3) + 1 := by simp only [layerCount]; omega
    rw [hLayer]
    simp only [Ports.runtimeInput, AreaExhaustive.permits, List.length_cons, inputHistory_layer_iff]
    constructor <;> rintro ⟨hHist, hLen⟩ <;> exact ⟨hHist, by omega⟩

theorem finishTerrain_ranked (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (anchor : Fin n) (vectors : Fin n → Point) (size : Option Nat) (hSize : ∀ t, size = some t → 3 ≤ t)
    {G : OrderedGraph (Fin C.vertices)} (hX : G.Capped) (hShort : C.short = false)
    (model : ConnectionLanguage C G) (prep : Prepared H) (hPorts : prep.ports = C.ports)
    (hRows : C.ports.rightPorts.size = C.vertices) (states : AreaState n)
    (hValid : ∀ i : ArrivingPort C, Best vectors (vertex i.rank)
      ((physicalPorts C vertex).runtimeInput size (layerCount size - 1) i)
      (getPort prep (states.getD (layerCount size - 1) #[]) i.physical.port)) :
    MatchesScores ((finishTerrain prep size states).out.map fun z => (anchor :: z.word, z.score))
      (RankedCandidate G vertex anchor vectors size) := by
  let eligible (a : AtVertex H) (c : WeightedCandidate n) : Prop :=
    ∃ (i : ArrivingPort C) (word : List (Fin n)), i.physical = a ∧
      (physicalPorts C vertex).runtimeInput size (layerCount size - 1) i word ∧
      c = (anchor :: word, chainSum vectors word)
  have hPort a (ha : a ∈ prep.ports.rightPorts.toList.flatten) :
      MatchesScores ((getPort prep (states.getD (layerCount size - 1) #[]) a.port).map
        fun z => (anchor :: z.word, z.score)) (eligible a) := by
    rw [hPorts] at ha
    obtain ⟨row, hRow, hIn⟩ := List.mem_flatten.mp ha
    obtain ⟨idx, hIdx⟩ := List.mem_iff_getElem?.mp hRow
    have hLt : idx < C.vertices := by
      simpa only [Array.length_toList, hRows] using (List.getElem?_eq_some_iff.mp hIdx).1
    have he : C.ports.rightPorts.getD idx [] = row := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hIdx, Option.getD_some]
    let i : ArrivingPort C := ⟨⟨idx, hLt⟩, a, by change a ∈ C.ports.rightPorts.getD idx []; rwa [he]⟩
    let chosen := getPort prep (states.getD (layerCount size - 1) #[]) a.port
    change MatchesScores (chosen.map fun z => (anchor :: z.word, z.score)) (eligible a)
    have hBest (j : ArrivingPort C) (hj : j.physical = a) : Best vectors (vertex j.rank)
        ((physicalPorts C vertex).runtimeInput size (layerCount size - 1) j) chosen := by
      simpa only [chosen, hj] using hValid j
    cases hChosen : chosen with
    | none =>
      rintro ⟨c, j, word, hAt, hWord, _⟩
      have hj := hBest j hAt
      rw [hChosen] at hj
      exact hj word hWord
    | some z =>
      have hi := hBest i rfl
      rw [hChosen] at hi
      refine ⟨⟨i, z.word, rfl, hi.admissible, Prod.ext rfl hi.valid⟩, ?_⟩
      rintro c ⟨j, word, hAt, hWord, rfl⟩
      have hj := hBest j hAt
      rw [hChosen] at hj
      exact hj.maximum word hWord
  have h := finishTerrain_matches prep size states anchor eligible hPort
  have he : (fun c => ∃ a ∈ prep.ports.rightPorts.toList.flatten, eligible a c) =
      RankedCandidate G vertex anchor vectors size := by
    funext c
    apply propext
    constructor
    · rintro ⟨a, _, i, word, _, hWord, hCandidate⟩
      obtain ⟨⟨u, link, ranks, _, hHistory, rfl⟩, hLen⟩ :=
        (runtimeInput_ranked_finish C vertex anchor size hSize i word).mp hWord
      have hAccept := (CutSchedule.SparseCutRuns.arrivalHistory_iff_accepted hShort hX model ranks).mp
        ⟨u, i.rank, link, hHistory⟩
      exact ⟨ranks, hAccept.1, by simpa [Accepts] using hAccept.2, hLen, hCandidate⟩
    · rintro ⟨ranks, hClique, hLong, hLen, hCandidate⟩
      have hAccept : Accepts G false ranks := ⟨hClique, Or.inr hLong⟩
      obtain ⟨u, v, link, hHistory⟩ :=
        (CutSchedule.SparseCutRuns.arrivalHistory_iff_accepted hShort hX model ranks).mpr hAccept
      let i : ArrivingPort C := ⟨v, link.inPort, link.inAt⟩
      refine ⟨i.physical, ?_, i, ranks.map vertex, rfl, ?_, hCandidate⟩
      · rw [hPorts]
        have hv : v.val < C.ports.rightPorts.size := by simpa only [hRows] using v.isLt
        have hRow : C.ports.rightPorts[v.val] ∈ C.ports.rightPorts.toList :=
          Array.mem_toList_iff.mpr (Array.getElem_mem hv)
        refine List.mem_flatten.mpr ⟨_, hRow, ?_⟩
        rw [Array.getElem_eq_getD (h := hv)]
        exact i.retained
      · exact (runtimeInput_ranked_finish C vertex anchor size hSize i _).mpr
          ⟨⟨u, link, ranks, rfl, hHistory, rfl⟩, hLen⟩
  rwa [he] at h

end ConvexLean.AreaRecurrence
