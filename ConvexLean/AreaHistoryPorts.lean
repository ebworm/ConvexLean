import ConvexLean.AreaFinishLanguage

/-! Associate a finalized score with the actual live port, its rank, and
the forward histories it admits. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open CutSchedule.SparseCutRuns (Assembly Link ArrivalHistory AtLabel AtVertex)
open PathRepresentation (Walk)

variable {H n : Nat}

structure ArrivingPort (C : Assembly H) where
  rank : Fin C.vertices
  physical : AtVertex H
  retained : physical ∈ C.ports.inputs rank.val

structure DepartingPort (C : Assembly H) where
  rank : Fin C.vertices
  index : Fin (C.ports.outputs rank.val).length

def DepartingPort.physical {C : Assembly H} (o : DepartingPort C) : AtVertex H :=
  (C.ports.outputs o.rank.val)[o.index.val]

theorem DepartingPort.atIndex {C : Assembly H} (o : DepartingPort C) :
    (C.ports.outputs o.rank.val)[o.index.val]? = some o.physical := List.getElem?_eq_getElem o.index.isLt

def physicalPorts (C : Assembly H) (vertex : Fin C.vertices → Fin n) :
    Ports (Fin n) (ArrivingPort C) (DepartingPort C) where
  arrive := fun i => vertex i.rank
  depart := fun o => vertex o.rank
  cross := fun o i => ∃ path, Walk C.CutArc o.physical.port i.physical.port path
  localMatch := fun i o => i.rank = o.rank ∧ ∃ j ≤ o.index.val, C.entry i.rank.val i.physical.port = some j
  match_vertex := fun _ _ h => congrArg vertex h.1

def inputHistory (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (i : ArrivingPort C) (word : List (Fin n)) : Prop :=
  ∃ (u : Fin C.vertices) (link : Link C u i.rank) (ranks : List (Fin C.vertices)),
    link.inPort = i.physical ∧ ArrivalHistory C (.arrived u link) ranks ∧ word = ranks.map vertex

def outputHistory (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (o : DepartingPort C) (word : List (Fin n)) : Prop :=
  (physicalPorts C vertex).OutputWords (inputHistory C vertex) true o word

theorem inputHistory_step (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (i : ArrivingPort C) (word : List (Fin n)) :
    inputHistory C vertex i word ↔ (physicalPorts C vertex).InputWords (outputHistory C vertex) i word := by
  constructor
  · rintro ⟨u, link, ranks, hIn, h, rfl⟩
    cases h with
    | @extend _ _ a prior j earlier _ hStart hChoice =>
      let out : DepartingPort C := ⟨u, ⟨link.outIndex, (List.getElem?_eq_some_iff.mp link.outAt).1⟩⟩
      have hPhysical : out.physical = link.outPort := Option.some.inj (out.atIndex.symm.trans link.outAt)
      have hCross : (physicalPorts C vertex).cross out i := by
        exact ⟨link.route, by simpa only [hPhysical, hIn] using link.connected⟩
      refine ⟨out, prior.map vertex, hCross, ?_, by simp [physicalPorts]⟩
      cases a with
      | initial => cases earlier; exact Or.inl ⟨rfl, rfl⟩
      | arrived earlierRank incoming =>
        let input : ArrivingPort C := ⟨u, incoming.inPort, incoming.inAt⟩
        exact Or.inr ⟨input, ⟨rfl, j, hChoice, hStart⟩, earlierRank, incoming, prior, rfl, earlier, rfl⟩
  · rintro ⟨o, older, ⟨path, hPath⟩, hPrior, rfl⟩
    let link : Link C o.rank i.rank := ⟨o.index.val, o.physical, i.physical, path, o.atIndex, i.retained, hPath⟩
    rcases hPrior with ⟨_, hSeed⟩ | ⟨previous, ⟨hRank, j, hj, hEntry⟩, u, incoming, ranks, hIn, h, hWord⟩
    · refine ⟨o.rank, link, [o.rank, i.rank], rfl, ?_, ?_⟩
      · exact .extend (.start o.rank) link rfl (Nat.zero_le _)
      · simpa only [physicalPorts, List.map_cons, List.map_nil, List.singleton_append] using
          congrArg (fun ws => ws ++ [vertex i.rank]) hSeed
    · rcases previous with ⟨x, port, hPort⟩
      rcases o with ⟨y, k⟩
      change x = y at hRank
      subst y
      refine ⟨x, link, ranks ++ [i.rank], rfl, ?_, ?_⟩
      · apply ArrivalHistory.extend h link (j := j) _ hj
        change C.entry x.val incoming.inPort.port = some j
        rw [hIn]
        exact hEntry
      · simp only [physicalPorts, List.map_append, List.map_cons, List.map_nil, hWord]

private theorem history_tail {C : Assembly H} {v : Fin C.vertices} {a : AtLabel C v} {word : List (Fin C.vertices)}
    (h : ArrivalHistory C a word) : ∃ prior, word = prior ++ [v] := by
  cases h with
  | start i => exact ⟨[], rfl⟩
  | extend _ _ _ _ => exact ⟨_, rfl⟩

theorem inputHistory_tail (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (i : ArrivingPort C) (word : List (Fin n)) (h : inputHistory C vertex i word) :
    ∃ vs, word = vs ++ [vertex i.rank] := by
  obtain ⟨u, link, ranks, _, hArrival, rfl⟩ := h
  obtain ⟨prior, rfl⟩ := history_tail hArrival
  exact ⟨prior.map vertex, by simp⟩

theorem outputHistory_tail (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (o : DepartingPort C) (word : List (Fin n)) (h : outputHistory C vertex o word) :
    ∃ vs, word = vs ++ [vertex o.rank] := by
  rcases h with ⟨_, rfl⟩ | ⟨i, ⟨hRank, _⟩, hIn⟩
  · exact ⟨[], rfl⟩
  · obtain ⟨vs, hVs⟩ := inputHistory_tail C vertex i word hIn
    exact ⟨vs, by simpa only [hRank] using hVs⟩

private theorem outputLayer_history (C : Assembly H) (vertex : Fin C.vertices → Fin n) (layer : Nat)
    (o : DepartingPort C) (word : List (Fin n)) (h : (physicalPorts C vertex).outputLayer layer o word) :
    outputHistory C vertex o word := by
  induction layer generalizing o word with
  | zero => exact Or.inl ⟨rfl, h⟩
  | succ layer ih =>
    change (physicalPorts C vertex).OutputWords ((physicalPorts C vertex).inputLayer layer) false o word at h
    rcases h with h | ⟨i, hMatch, a, vs, hCross, hBefore, rfl⟩
    · simp at h
    · exact Or.inr ⟨i, hMatch, (inputHistory_step C vertex i _).mpr ⟨a, vs, hCross, ih a vs hBefore, rfl⟩⟩

private theorem outputHistory_any (C : Assembly H) (vertex : Fin C.vertices → Fin n) (limit : Nat)
    (o : DepartingPort C) (word : List (Fin n)) (hLen : word.length ≤ limit) (h : outputHistory C vertex o word) :
    (physicalPorts C vertex).anyOutput o word := by
  induction limit generalizing o word with
  | zero =>
    obtain ⟨vs, rfl⟩ := outputHistory_tail C vertex o word h
    simp at hLen
  | succ limit ih =>
    apply ((physicalPorts C vertex).anyOutput_unfold o word).mpr
    rcases h with hStart | ⟨i, hMatch, hArrival⟩
    · exact Or.inl hStart
    · obtain ⟨prior, vs, hCross, hBefore, rfl⟩ := (inputHistory_step C vertex i word).mp hArrival
      refine Or.inr ⟨i, hMatch, ((physicalPorts C vertex).anyInput_unfold i _).mpr ⟨prior, vs, hCross, ?_, rfl⟩⟩
      apply ih prior vs _ hBefore
      simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hLen

theorem outputHistory_any_iff (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (o : DepartingPort C) (word : List (Fin n)) :
    (physicalPorts C vertex).anyOutput o word ↔ outputHistory C vertex o word :=
  ⟨fun ⟨j, h⟩ => outputLayer_history C vertex j o word h,
    outputHistory_any C vertex word.length o word le_rfl⟩

theorem inputHistory_any_iff (C : Assembly H) (vertex : Fin C.vertices → Fin n)
    (i : ArrivingPort C) (word : List (Fin n)) :
    (physicalPorts C vertex).anyInput i word ↔ inputHistory C vertex i word := by
  rw [(physicalPorts C vertex).anyInput_unfold i word, inputHistory_step C vertex i word]
  constructor
  · rintro ⟨o, vs, hCross, hBefore, rfl⟩
    exact ⟨o, vs, hCross, (outputHistory_any_iff C vertex o vs).mp hBefore, rfl⟩
  · rintro ⟨o, vs, hCross, hBefore, rfl⟩
    exact ⟨o, vs, hCross, (outputHistory_any_iff C vertex o vs).mpr hBefore, rfl⟩

theorem outputHistory_layer_iff (C : Assembly H) (vertex : Fin C.vertices → Fin n) (j : Nat)
    (o : DepartingPort C) (word : List (Fin n)) :
    (physicalPorts C vertex).outputLayer j o word ↔ outputHistory C vertex o word ∧ word.length = j + 1 := by
  constructor
  · intro h
    exact ⟨outputLayer_history C vertex j o word h, (physicalPorts C vertex).outputLayer_length j o word h⟩
  · rintro ⟨h, hLen⟩
    obtain ⟨k, hLayer⟩ := (outputHistory_any_iff C vertex o word).mpr h
    have he := (physicalPorts C vertex).outputLayer_length k o word hLayer
    have hk : k = j := by omega
    exact hk ▸ hLayer

theorem inputHistory_layer_iff (C : Assembly H) (vertex : Fin C.vertices → Fin n) (j : Nat)
    (i : ArrivingPort C) (word : List (Fin n)) :
    (physicalPorts C vertex).inputLayer j i word ↔ inputHistory C vertex i word ∧ word.length = j + 2 := by
  constructor
  · intro h
    exact ⟨(inputHistory_any_iff C vertex i word).mp ⟨j, h⟩, (physicalPorts C vertex).inputLayer_length j i word h⟩
  · rintro ⟨h, hLen⟩
    obtain ⟨k, hLayer⟩ := (inputHistory_any_iff C vertex i word).mpr h
    have he := (physicalPorts C vertex).inputLayer_length k i word hLayer
    have hk : k = j := by omega
    exact hk ▸ hLayer

end ConvexLean.AreaRecurrence
