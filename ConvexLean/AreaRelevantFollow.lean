import ConvexLean.AreaRecurrence

/-! A cut reads only the departures connected to its queried arrival.
The score proof requires finalized history summaries at those departures. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

variable {Vertex InputPort OutputPort : Type*}

theorem Ports.followWrite_correct_at (G : Ports Vertex InputPort OutputPort) (vectors : Vertex → Point)
    (states : OutputPort → Option (Prefix Vertex)) (outputs : OutputPort → List Vertex → Prop)
    (i : InputPort) (hTail : ∀ o qs, G.cross o i → outputs o qs → ∃ before, qs = before ++ [G.depart o])
    (hStates : ∀ o, G.cross o i → Best vectors (G.depart o) (outputs o) (states o))
    (winner : Option OutputPort)
    (hWinner : ScoreBest (G.crossScore vectors states i) (fun o => G.cross o i) winner) :
    Best vectors (G.arrive i) (G.InputWords outputs i) (G.followWrite vectors states i winner).out := by
  classical
  let liveStates := fun o => if G.cross o i then states o else none
  let liveWords := fun o vs => G.cross o i ∧ outputs o vs
  have hLiveTail (o : OutputPort) (vs : List Vertex) (h : liveWords o vs) : ∃ before, vs = before ++ [G.depart o] :=
    hTail o vs h.1 h.2
  have hLiveStates (o : OutputPort) : Best vectors (G.depart o) (liveWords o) (liveStates o) := by
    by_cases h : G.cross o i
    · simpa only [liveStates, liveWords, ite_eq_left h, h, true_and] using hStates o h
    · simp only [liveStates, ite_eq_right h]
      exact fun vs hVs => h hVs.1
  have hLiveScore (o : OutputPort) (h : G.cross o i) : G.crossScore vectors liveStates i o = G.crossScore vectors states i o := by
    simp only [Ports.crossScore, liveStates, ite_eq_left h]
  have hLiveWinner : ScoreBest (G.crossScore vectors liveStates i) (fun o => G.cross o i) winner := by
    cases winner with
    | none => intro o r ho; rw [hLiveScore o ho]; exact hWinner o r ho
    | some o =>
      obtain ⟨ho, v, hv, hMax⟩ := hWinner
      exact ⟨ho, v, by rwa [hLiveScore o ho], fun w b hw hb => hMax w b hw ((hLiveScore w hw).symm.trans hb)⟩
  have hRun : (G.followWrite vectors liveStates i winner).out = (G.followWrite vectors states i winner).out := by
    cases winner with
    | none => rfl
    | some o => simp only [Ports.followWrite, liveStates, ite_eq_left hWinner.1]
  have hWords : G.InputWords liveWords i = G.InputWords outputs i := by
    funext word
    apply propext
    constructor
    · rintro ⟨o, vs, hc, ⟨_, hs⟩, rfl⟩
      exact ⟨o, vs, hc, hs, rfl⟩
    · rintro ⟨o, vs, hc, hs, rfl⟩
      exact ⟨o, vs, hc, ⟨hc, hs⟩, rfl⟩
  simpa only [hRun, hWords] using G.followWrite_correct vectors liveStates liveWords hLiveTail hLiveStates i winner hLiveWinner

end ConvexLean.AreaRecurrence
