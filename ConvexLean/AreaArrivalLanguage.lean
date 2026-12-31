import ConvexLean.SparseFamilyLanguage

/-! A forward area history uses the same links and suffix entries as an
accepting sparse terrain path. Ending at an arriving port excludes chains
of fewer than two terrain vertices. -/

namespace ConvexLean.CutSchedule.SparseCutRuns

open PathRepresentation (Walk)

variable {H : Nat} {C : Assembly H}

inductive ArrivalHistory (C : Assembly H) : {v : Fin C.vertices} → AtLabel C v → List (Fin C.vertices) → Prop where
  | start (v : Fin C.vertices) : ArrivalHistory C (.initial (v := v)) [v]
  | extend {v w : Fin C.vertices} {a : AtLabel C v} {word : List (Fin C.vertices)} {j : Nat}
      (earlier : ArrivalHistory C a word) (link : Link C v w) (hStart : a.entryAt j) (hChoice : j ≤ link.outIndex) :
      ArrivalHistory C (.arrived v link) (word ++ [w])

theorem ArrivalHistory.expand {v : Fin C.vertices} {a : AtLabel C v} {word : List (Fin C.vertices)}
    (h : ArrivalHistory C a word) {rest : List (Node H)} (hRest : Walk C.Arc a.node .sink rest) :
    ∃ path, Walk C.Arc .source .sink path ∧ C.read path = word.map Fin.val ++ C.read rest := by
  induction h generalizing rest with
  | start v => exact ⟨.initial v.val :: rest, .cons (.init v.isLt) hRest, rfl⟩
  | extend before link hStart hChoice ih =>
    obtain ⟨path, hPath, hRead⟩ := ih (link.walk_expand _ hStart hChoice hRest)
    refine ⟨path, hPath, ?_⟩
    rw [hRead, link.read_expand, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]

theorem ArrivalHistory.finish {u v : Fin C.vertices} {link : Link C u v} {word : List (Fin C.vertices)}
    (h : ArrivalHistory C (.arrived u link) word) :
    ∃ path, Walk C.Arc .source .sink path ∧ C.read path = word.map Fin.val := by
  obtain ⟨path, hPath, hRead⟩ := h.expand (.cons (.stopArrived v.isLt link.inAt) (.nil _))
  exact ⟨path, hPath, by simpa only [Assembly.read, List.filterMap_cons, Node.label, List.filterMap_nil, List.append_nil] using hRead⟩

private theorem ArrivalHistory.extendAlong {v : Fin C.vertices} {a : AtLabel C v} {word : List (Fin C.vertices)}
    (hShort : C.short = false) (h : ArrivalHistory C a word)
    {xs : List (Node H)} (hWalk : Walk C.Arc a.node .sink xs) :
    ∃ (u w : Fin C.vertices) (link : Link C u w) (longer : List (Fin C.vertices)),
      ArrivalHistory C (.arrived u link) longer ∧ longer.map Fin.val = word.map Fin.val ++ C.read xs := by
  rcases a.view hWalk with ⟨hStop, rfl⟩ | ⟨w, link, j, rest, hStart, hChoice, hNodes, hRest⟩
  · cases a with
    | initial => simp [AtLabel.stop, hShort] at hStop
    | arrived u link => exact ⟨u, v, link, word, h, by simp [Assembly.read, Node.label]⟩
  · obtain ⟨u, z, last, longer, hDone, hRead⟩ :=
      ArrivalHistory.extendAlong hShort (.extend h link hStart hChoice) hRest
    refine ⟨u, z, last, longer, hDone, ?_⟩
    rw [hRead, hNodes, link.read_expand, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append]
termination_by xs.length
decreasing_by
  rw [hNodes]
  simp only [Link.expand, List.length_cons, List.length_append, List.length_map]
  omega

theorem arrivalHistory_iff_accepted {G : OrderedGraph (Fin C.vertices)} (hShort : C.short = false)
    (hX : G.Capped) (model : ConnectionLanguage C G) (word : List (Fin C.vertices)) :
    (∃ (u v : Fin C.vertices) (link : Link C u v), ArrivalHistory C (.arrived u link) word) ↔
      Accepts G false word := by
  have hLanguage := C.language hX model word
  rw [hShort] at hLanguage
  constructor
  · rintro ⟨u, v, link, h⟩
    exact hLanguage.mp h.finish
  · intro hAccept
    obtain ⟨xs, hWalk, hRead⟩ := hLanguage.mpr hAccept
    rcases C.source_block hWalk with ⟨hEmpty, _⟩ | ⟨v, tail, hv, rfl, hTail⟩
    · simp [hShort] at hEmpty
    · let first : Fin C.vertices := ⟨v, hv⟩
      obtain ⟨u, w, link, rotated, hArrival, hRotated⟩ :=
        ArrivalHistory.extendAlong hShort (ArrivalHistory.start first) hTail
      have he : rotated = word := by
        apply List.map_injective_iff.mpr (fun a b he => Fin.ext he)
        exact hRotated.trans hRead
      subst rotated
      exact ⟨u, w, link, hArrival⟩

end ConvexLean.CutSchedule.SparseCutRuns
