import ConvexLean.AreaRecurrence
import ConvexLean.AreaBuckets

/-! Combine the bucket support answer with the entering-edge recurrence
and verify the vertex counts of prescribed-size layers. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (Write Query)
open AreaEnvelope (value)

variable {Vertex InputPort OutputPort : Type*}

structure CutPortEncoding (G : Ports Vertex InputPort OutputPort) (vectors : Vertex → Point)
    (states : OutputPort → Option (Prefix Vertex)) (i : InputPort) (writes : List Write) (query : Query) where
  decode : Write → OutputPort
  exactScore : ∀ w ∈ writes, w.fits query → G.cross (decode w) i ∧
    G.crossScore vectors states i (decode w) = some (value query.point w.lift)
  completeScore : ∀ o r, G.cross o i → G.crossScore vectors states i o = some r →
    ∃ w ∈ writes, w.fits query ∧ decode w = o ∧ value query.point w.lift = r

theorem CutPortEncoding.scoreBest {G : Ports Vertex InputPort OutputPort} {vectors : Vertex → Point}
    {states : OutputPort → Option (Prefix Vertex)} {i : InputPort} {writes : List Write} {query : Query}
    (C : CutPortEncoding G vectors states i writes query) {winner : Option Write}
    (hBest : AreaBuckets.Best query.point (fun w => w ∈ writes ∧ w.fits query) winner) :
    ScoreBest (G.crossScore vectors states i) (fun o => G.cross o i) (winner.map C.decode) := by
  cases winner with
  | none =>
    intro o r ho hr
    obtain ⟨w, hw, hFit, _, _⟩ := C.completeScore o r ho hr
    exact hBest w ⟨hw, hFit⟩
  | some w =>
    obtain ⟨hw, hFit⟩ := hBest.1
    obtain ⟨hAcross, hScore⟩ := C.exactScore w hw hFit
    refine ⟨hAcross, _, hScore, ?_⟩
    intro o r ho hr
    obtain ⟨other, hOther, hOtherFit, _, hValue⟩ := C.completeScore o r ho hr
    rw [← hValue]
    exact hBest.2 other ⟨hOther, hOtherFit⟩

theorem CutPortEncoding.followBucket_correct {G : Ports Vertex InputPort OutputPort} {vectors : Vertex → Point}
    {states : OutputPort → Option (Prefix Vertex)} {i : InputPort} {writes : List Write} {query : Query}
    (C : CutPortEncoding G vectors states i writes query) {winner : Option Write}
    (hBest : AreaBuckets.Best query.point (fun w => w ∈ writes ∧ w.fits query) winner)
    (outputs : OutputPort → List Vertex → Prop)
    (hTail : ∀ o qs, outputs o qs → ∃ before, qs = before ++ [G.depart o])
    (hStates : ∀ o, Best vectors (G.depart o) (outputs o) (states o)) :
    Best vectors (G.arrive i) (G.InputWords outputs i) (G.followWrite vectors states i (winner.map C.decode)).out :=
  G.followWrite_correct vectors states outputs hTail hStates i (winner.map C.decode) (C.scoreBest hBest)

theorem Ports.inputWords_layer {G : Ports Vertex InputPort OutputPort}
    {outputs : OutputPort → List Vertex → Prop} (i : InputPort) (j : Nat) (vs : List Vertex) :
    G.InputWords (fun o word => outputs o word ∧ word.length = j) i vs ↔
      G.InputWords outputs i vs ∧ vs.length = j + 1 := by
  constructor
  · rintro ⟨o, word, hCross, ⟨hWord, hLength⟩, rfl⟩
    exact ⟨⟨o, word, hCross, hWord, rfl⟩, by simp [hLength]⟩
  · rintro ⟨⟨o, word, hCross, hWord, rfl⟩, hLength⟩
    exact ⟨o, word, hCross, ⟨hWord, by simpa using hLength⟩, rfl⟩

theorem Ports.outputWords_layer {G : Ports Vertex InputPort OutputPort}
    {inputs : InputPort → List Vertex → Prop} (o : OutputPort) (j : Nat) (vs : List Vertex) :
    G.OutputWords (fun i word => inputs i word ∧ word.length = j) false o vs ↔
      G.OutputWords inputs false o vs ∧ vs.length = j := by
  simp only [Ports.OutputWords, Bool.false_eq_true, false_and, false_or]
  constructor
  · rintro ⟨i, hCompat, hWords, hLen⟩
    exact ⟨⟨i, hCompat, hWords⟩, hLen⟩
  · rintro ⟨⟨i, hCompat, hWords⟩, hLen⟩
    exact ⟨i, hCompat, hWords, hLen⟩

theorem Ports.outputWords_initial {G : Ports Vertex InputPort OutputPort} (o : OutputPort) (vs : List Vertex) :
    G.OutputWords (fun _ _ => False) true o vs ↔ vs = [G.depart o] := by
  simp [Ports.OutputWords]

theorem Ports.inputWords_after_start {G : Ports Vertex InputPort OutputPort}
    {outputs : OutputPort → List Vertex → Prop}
    (hTail : ∀ o qs, outputs o qs → ∃ before, qs = before ++ [G.depart o])
    {i : InputPort} {vs : List Vertex} (hWord : G.InputWords outputs i vs) : 3 ≤ vs.length + 1 := by
  obtain ⟨o, word, _, hOld, rfl⟩ := hWord
  obtain ⟨before, rfl⟩ := hTail o word hOld
  simp only [List.length_append, List.length_singleton]
  omega

end ConvexLean.AreaRecurrence
