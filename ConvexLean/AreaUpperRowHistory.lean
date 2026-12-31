import ConvexLean.AreaUpperMergeReplay

/-! At each marker the indexed accumulator projects to a single logical
write for an addressed owner. Extra visits to the same owner at that
ordinate have no effect. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def upperRowObservation {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (rows : Array (BoundaryCursorData (Fin n))) (left right site : Fin n) (y : ℝ) :
    Option (BoundaryPiece (Fin n)) :=
  (chooseUpperRowAfter lift isLeft left right site y (boundaryCursorAt rows y site)).out.filter
    (fun p => positiveWidthAfter p y)

private def addressUpperRows {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool) (y : ℝ) :
    List (Fin n) → UpperRowMergeState n → UpperRowMergeState n
  | [], state => state
  | i :: tail, state => addressUpperRows lift isLeft y tail (updateUpperRowAfter lift isLeft state y i).out

set_option maxHeartbeats 650000 in
private theorem addressUpperRows_projection {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool) (y : ℝ)
    (touched : List (Fin n)) (state : UpperRowMergeState n) (i : Fin n)
    (hChild : state.child.size = n) (hOutput : state.output.size = n) :
    let result := addressUpperRows lift isLeft y touched state
    let prior := state.output.getD i.val (emptyUpperMergedRow n)
    let selection := upperRowObservation lift isLeft state.child state.left state.right i y
    result.output.getD i.val (emptyUpperMergedRow n) =
      if i ∈ touched then (appendUpperMergedRow prior y selection).out.1 else prior := by
  induction touched generalizing state with
  | nil => simp [addressUpperRows]
  | cons owner tail ih =>
    let moved := (updateUpperRowAfter lift isLeft state y owner).out
    let prior := state.output.getD i.val (emptyUpperMergedRow n)
    let selection := upperRowObservation lift isLeft state.child state.left state.right i y
    obtain ⟨hNextChild, hNextOutput, _⟩ := updateUpperRowAfter_work lift isLeft state y owner hChild
    have hChoice : upperRowObservation lift isLeft moved.child moved.left moved.right i y = selection := by
      have hRead := updateUpperRowAfter_future lift isLeft state owner i (y := y) (later := y) le_rfl hChild
      change boundaryCursorAt moved.child y i = boundaryCursorAt state.child y i at hRead
      change (chooseUpperRowAfter lift isLeft state.left state.right i y (boundaryCursorAt moved.child y i)).out.filter _ = selection
      rw [hRead]
      rfl
    have hResult := ih moved hNextChild (hNextOutput.trans hOutput)
    change (addressUpperRows lift isLeft y tail moved).output.getD i.val (emptyUpperMergedRow n) = _
    change (addressUpperRows lift isLeft y tail moved).output.getD i.val (emptyUpperMergedRow n) =
      if i ∈ tail then (appendUpperMergedRow (moved.output.getD i.val (emptyUpperMergedRow n)) y
        (upperRowObservation lift isLeft moved.child moved.left moved.right i y)).out.1
      else moved.output.getD i.val (emptyUpperMergedRow n) at hResult
    rw [hResult, hChoice]
    by_cases he : owner = i
    · subst owner
      have hAt : moved.output.getD i.val (emptyUpperMergedRow n) = (appendUpperMergedRow prior y selection).out.1 :=
        updateUpperRowAfter_at lift isLeft state i y hChild hOutput
      rw [hAt, ite_eq_left List.mem_cons_self]
      by_cases hm : i ∈ tail
      · rw [ite_eq_left hm]
        have he : (appendUpperMergedRow (appendUpperMergedRow prior y selection).out.1 y selection).out =
            ((appendUpperMergedRow prior y selection).out.1, false) := appendUpperMergedRow_replay prior y selection
        have hSame := congrArg (fun p : UpperMergedRow n × Bool => p.1) he
        exact hSame
      · rw [ite_eq_right hm]
    · have hAt : moved.output.getD i.val (emptyUpperMergedRow n) = prior :=
        updateUpperRowAfter_other lift isLeft state owner i y he hOutput
      rw [hAt]
      have hMem : i ∈ owner :: tail ↔ i ∈ tail := by simp [Ne.symm he]
      simp only [hMem, prior, selection]

theorem applyUpperMergeMarker_projection {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (marker : UpperMergeMarker n) (state : UpperRowMergeState n) (i : Fin n)
    (hChild : state.child.size = n) (hOutput : state.output.size = n) :
    let result := (applyUpperMergeMarker lift isLeft state marker).out
    let prior := state.output.getD i.val (emptyUpperMergedRow n)
    let selection := upperRowObservation lift isLeft state.child result.left result.right i marker.ordinate
    result.output.getD i.val (emptyUpperMergedRow n) =
      if marker.job.mentions i then (appendUpperMergedRow prior marker.ordinate selection).out.1 else prior := by
  have hPair := applyUpperMergeMarker_pair lift isLeft state marker
  have hLeft : (applyUpperMergeMarker lift isLeft state marker).out.left =
      (marker.job.outgoingPair (state.left, state.right)).1 := congrArg Prod.fst hPair
  have hRight : (applyUpperMergeMarker lift isLeft state marker).out.right =
      (marker.job.outgoingPair (state.left, state.right)).2 := congrArg Prod.snd hPair
  dsimp only
  rw [hLeft, hRight]
  cases he : marker.job with
  | childCap owner =>
    simp only [applyUpperMergeMarker, he, UpperMergeJob.mentions, UpperMergeJob.outgoingPair]
    have h := addressUpperRows_projection lift isLeft marker.ordinate [owner] state i hChild hOutput
    by_cases hi : i = owner <;> simpa [addressUpperRows, hi] using h
  | seamChange a b c d =>
    let moved := {state with left := c, right := d}
    have h := addressUpperRows_projection lift isLeft marker.ordinate [a, b, c, d] moved i hChild hOutput
    simp only [applyUpperMergeMarker, he, UpperMergeJob.mentions, UpperMergeJob.outgoingPair]
    by_cases hi : i = a ∨ i = b ∨ i = c ∨ i = d <;>
      simpa only [addressUpperRows, List.mem_cons, List.not_mem_nil, or_false, moved, hi, ite_true, ite_false] using h

def logicalUpperRow {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) :
    List (UpperMergeMarker n) → (Fin n × Fin n) → UpperMergedRow n → UpperMergedRow n
  | [], _, row => row
  | marker :: tail, pair, row =>
    let outgoing := marker.job.outgoingPair pair
    let selection := upperRowObservation lift isLeft original outgoing.1 outgoing.2 i marker.ordinate
    let next := if marker.job.mentions i then (appendUpperMergedRow row marker.ordinate selection).out.1 else row
    logicalUpperRow lift isLeft original i tail outgoing next

set_option maxHeartbeats 650000 in
theorem runUpperMergeTape_projection {n : Nat} (lift : Fin n → Lift) (isLeft : Fin n → Bool)
    (original : Array (BoundaryCursorData (Fin n))) (i : Fin n) (tape : List (UpperMergeMarker n))
    (state : UpperRowMergeState n) (hChild : state.child.size = n) (hOutput : state.output.size = n)
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hTracks : ∀ marker ∈ tape, boundaryCursorAt state.child marker.ordinate i =
      boundaryCursorAt original marker.ordinate i) :
    (runUpperMergeTape lift isLeft tape state).out.output.getD i.val (emptyUpperMergedRow n) =
      logicalUpperRow lift isLeft original i tape (state.left, state.right)
        (state.output.getD i.val (emptyUpperMergedRow n)) := by
  induction tape generalizing state with
  | nil => rfl
  | cons marker tail ih =>
    let next := (applyUpperMergeMarker lift isLeft state marker).out
    let pair := marker.job.outgoingPair (state.left, state.right)
    let prior := state.output.getD i.val (emptyUpperMergedRow n)
    obtain ⟨hNextChild, hNextOutput, _⟩ := applyUpperMergeMarker_work lift isLeft state marker hChild
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    have hNextTracks (other : UpperMergeMarker n) (ho : other ∈ tail) :
        boundaryCursorAt next.child other.ordinate i = boundaryCursorAt original other.ordinate i :=
      (applyUpperMergeMarker_future lift isLeft state marker i (hHead other ho) hChild).trans
        (hTracks other (List.mem_cons_of_mem _ ho))
    have hPair : (next.left, next.right) = pair := applyUpperMergeMarker_pair lift isLeft state marker
    have hChoice : upperRowObservation lift isLeft state.child next.left next.right i marker.ordinate =
        upperRowObservation lift isLeft original pair.1 pair.2 i marker.ordinate := by
      rw [← hPair]
      unfold upperRowObservation
      rw [hTracks marker List.mem_cons_self]
    have hAt := applyUpperMergeMarker_projection lift isLeft marker state i hChild hOutput
    change next.output.getD i.val (emptyUpperMergedRow n) =
      if marker.job.mentions i then (appendUpperMergedRow prior marker.ordinate
        (upperRowObservation lift isLeft state.child next.left next.right i marker.ordinate)).out.1 else prior at hAt
    rw [hChoice] at hAt
    change (runUpperMergeTape lift isLeft tail next).out.output.getD i.val (emptyUpperMergedRow n) =
      logicalUpperRow lift isLeft original i tail pair _
    rw [ih next hNextChild (hNextOutput.trans hOutput) hTail hNextTracks, hPair, hAt]

end ConvexLean.AreaEnvelope
