import ConvexLean.PolygonFunnelSideBatch

/-! On one side, repeatedly take the next simultaneous batch and update
only the affected agenda slots. The fuel bounds the number of batches,
while a vacant agenda ends the run immediately. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure MovingSideRun (n : ℕ) where
  state : SideSweepState n
  processed : ℕ

def scanMovingSide (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n) :
    ℕ → ℝ → SideSweepState n → Counted (Option (MovingSideRun n))
  | 0, _, state =>
    match state.agenda.minimum with
    | none => ⟨some ⟨state,0⟩,16⟩
    | some _ => ⟨none,16⟩
  | fuel+1, previous, state =>
    match state.agenda.minimum with
    | none => ⟨some ⟨state,0⟩,16⟩
    | some event =>
      if previous < event.time ∧ event.time < 1 then
        let batch := takeSideWindowBatch P B e event.time (2*n) state.agenda
        let updated := applySideWindowBatch P B e batch.out state
        let remaining := scanMovingSide P B e fuel event.time updated.out
        let count := batch.out.gains.length+batch.out.losses.length
        ⟨remaining.out.map (fun result => {result with processed := count+result.processed}),
          batch.steps+updated.steps+remaining.steps+16*count+32⟩
      else ⟨none,16⟩

def runMovingSide (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (state : SideSweepState n) : Counted (Option (MovingSideRun n)) :=
  scanMovingSide P B e (n*n+1) 0 state

theorem scanMovingSide_empty (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary) (e : Fin n × Fin n)
    (fuel : ℕ) (t : ℝ) (state : SideSweepState n) (h : state.agenda.minimum = none) :
    scanMovingSide P B e fuel t state = ⟨some ⟨state,0⟩,16⟩ := by
  cases fuel <;> simp [scanMovingSide,h]

/-- The cost of a successfully applied batch is its number of events
times the local update budget. This uses the local invariant before
each edit, including while a simultaneous batch is being applied. -/
theorem applySideWindowList_steps_of_local_bound (P : Input n) {S : PolygonSides P R} (B : S.CyclicBoundary)
    (e : Fin n × Fin n) (Good : SideSweepState n → Prop) (bound : ℕ)
    (hStep : ∀ state event, Good state → Good (applySideWindowEvent P B e state event).out ∧
      (applySideWindowEvent P B e state event).steps ≤ bound) (events : List (MovingWindowEvent n))
    (state : SideSweepState n) (hState : Good state) :
    Good (applySideWindowList P B e events state).out ∧
      (applySideWindowList P B e events state).steps ≤ (bound+8)*events.length+8 := by
  induction events generalizing state with
  | nil => exact ⟨hState,by simp [applySideWindowList]⟩
  | cons event events ih =>
    let next := applySideWindowEvent P B e state event
    let rest := applySideWindowList P B e events next.out
    obtain ⟨hNext,hNextSteps⟩ := hStep state event hState
    obtain ⟨hTail,hTailSteps⟩ := ih next.out hNext
    refine ⟨hTail,?_⟩
    change next.steps+rest.steps+8 ≤ (bound+8)*(events.length+1)+8
    change next.steps ≤ _ at hNextSteps
    change rest.steps ≤ _ at hTailSteps
    rw [Nat.mul_succ]
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal
