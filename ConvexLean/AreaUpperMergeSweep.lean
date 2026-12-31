import ConvexLean.AreaPreparedBridgeEvent
import ConvexLean.AreaBridgeCursorStep

/-! Execute the upward bridge sweep by advancing the actual child cursors
and computing the outgoing contact at each finite endpoint. The row
preparation work is carried through the same execution counter. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

structure BridgeSegment (n : Nat) where
  left : Fin n
  right : Fin n
  bottom : ℝ
  top : Option ℝ

structure UpperSweepState (n : Nat) where
  rows : Array (List (BoundaryPiece (Fin n)))
  marks : Array Nat
  stamp : Nat
  y : ℝ
  left : Fin n
  right : Fin n

structure UpperSweepTransition (n : Nat) where
  state : UpperSweepState n
  segment : Option (BridgeSegment n)
  continues : Bool
  complete : Bool
  contactWork : Nat

abbrev PrepareEventRows (n : Nat) :=
  Array (List (BoundaryPiece (Fin n))) → Point → Fin n → Fin n → Counted (Array (List (Fin n)))

private def finishUpperSweepStep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) (s : UpperSweepState n) (line : AffineLine)
    (cursor : BridgeCursorStep n) : Counted (UpperSweepTransition n) :=
  let moved := {s with rows := cursor.rows}
  match cursor.active, cursor.endsAt with
  | none, _ => ⟨⟨moved, none, false, false, 0⟩, 16⟩
  | some _, none => ⟨⟨moved, some ⟨s.left, s.right, s.y, none⟩, false, true, 0⟩, 16⟩
  | some _, some next =>
    if s.y < next then
      let q : Point := (line.eval next, next)
      let lcap := value q (lift s.left)
      let rcap := value q (lift s.right)
      let leftEligible := fun i => isLeft i && decide (value q (lift i) = lcap)
      let rightEligible := fun i => !isLeft i && decide (value q (lift i) = rcap)
      let faceRows := prepareRows cursor.rows q s.left s.right
      let event := prepareBridgeEvent lift hX s.stamp isLeft leftEligible rightEligible
        (fun i => faceRows.out.getD i.val []) s.marks s.left s.right
      let contactWork := faceRows.steps + event.steps
      let piece := some ⟨s.left, s.right, s.y, some next⟩
      match event.out.outgoing with
      | none => ⟨⟨moved, piece, false, false, contactWork⟩, contactWork + 48⟩
      | some bridge =>
        let nextState : UpperSweepState n :=
          ⟨cursor.rows, event.out.marks, s.stamp + 2, next, bridge.left, bridge.right⟩
        ⟨⟨nextState, piece, true, false, contactWork⟩, contactWork + 48⟩
    else ⟨⟨moved, none, false, false, 0⟩, 16⟩

def stepUpperSweep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) (s : UpperSweepState n) : Counted (UpperSweepTransition n) :=
  let line := bridgeLine (lift s.left) (lift s.right)
  let cursor := advanceBridgeCursor s.y line s.left s.right s.rows
  let step := finishUpperSweepStep lift hX isLeft prepareRows s line cursor.out
  ⟨step.out, cursor.steps + step.steps + 20⟩

private theorem finishUpperSweepStep_work {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) (s : UpperSweepState n) (line : AffineLine)
    (cursor : BridgeCursorStep n) :
    let step := finishUpperSweepStep lift hX isLeft prepareRows s line cursor
    step.out.state.rows = cursor.rows ∧ step.steps ≤ step.out.contactWork + 48 := by
  unfold finishUpperSweepStep
  split
  · simp
  · simp
  · split
    · dsimp only
      split <;> simp
    · simp

theorem stepUpperSweep_work {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) (s : UpperSweepState n) (hSize : s.rows.size = n) :
    let run := stepUpperSweep lift hX isLeft prepareRows s
    run.out.state.rows.size = n ∧ run.steps + 12 * boundaryWork n run.out.state.rows ≤
      12 * boundaryWork n s.rows + run.out.contactWork + 252 := by
  let line := bridgeLine (lift s.left) (lift s.right)
  let cursor := advanceBridgeCursor s.y line s.left s.right s.rows
  let step := finishUpperSweepStep lift hX isLeft prepareRows s line cursor.out
  obtain ⟨hSize', hCursor⟩ := advanceBridgeCursor_work s.y line s.left s.right s.rows hSize
  obtain ⟨hRows, hFinish⟩ := finishUpperSweepStep_work lift hX isLeft prepareRows s line cursor.out
  change step.out.state.rows = cursor.out.rows at hRows
  change step.steps ≤ step.out.contactWork + 48 at hFinish
  change cursor.steps + 12 * boundaryWork n cursor.out.rows ≤ 12 * boundaryWork n s.rows + 184 at hCursor
  change step.out.state.rows.size = n ∧ cursor.steps + step.steps + 20 + 12 * boundaryWork n step.out.state.rows ≤
    12 * boundaryWork n s.rows + step.out.contactWork + 252
  rw [hRows]
  exact ⟨hSize', by omega⟩

structure UpperSweepRun (n : Nat) where
  state : UpperSweepState n
  segments : List (BridgeSegment n)
  complete : Bool
  events : Nat
  contactWork : Nat

def runUpperSweep {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) : Nat → UpperSweepState n → Counted (UpperSweepRun n)
  | 0, s => ⟨⟨s, [], false, 0, 0⟩, 4⟩
  | fuel + 1, s =>
    let here := stepUpperSweep lift hX isLeft prepareRows s
    if here.out.continues then
      let rest := runUpperSweep lift hX isLeft prepareRows fuel here.out.state
      ⟨⟨rest.out.state, here.out.segment.toList ++ rest.out.segments, rest.out.complete,
        rest.out.events + 1, here.out.contactWork + rest.out.contactWork⟩, here.steps + rest.steps + 16⟩
    else ⟨⟨here.out.state, here.out.segment.toList, here.out.complete, 1, here.out.contactWork⟩, here.steps + 16⟩

theorem runUpperSweep_work {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) (fuel : Nat) (s : UpperSweepState n) (hSize : s.rows.size = n) :
    let run := runUpperSweep lift hX isLeft prepareRows fuel s
    run.out.state.rows.size = n ∧ run.out.events ≤ fuel ∧
      run.steps + 12 * boundaryWork n run.out.state.rows ≤
        12 * boundaryWork n s.rows + run.out.contactWork + 268 * run.out.events + 4 := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨hSize, by simp [runUpperSweep], ?_⟩
    change 4 + 12 * boundaryWork n s.rows ≤ 12 * boundaryWork n s.rows + 0 + 268 * 0 + 4
    omega
  | succ fuel ih =>
    let here := stepUpperSweep lift hX isLeft prepareRows s
    obtain ⟨hHereSize, hHere⟩ := stepUpperSweep_work lift hX isLeft prepareRows s hSize
    change here.steps + 12 * boundaryWork n here.out.state.rows ≤
      12 * boundaryWork n s.rows + here.out.contactWork + 252 at hHere
    by_cases hContinue : here.out.continues = true
    · obtain ⟨hRestSize, hEvents, hRest⟩ := ih here.out.state hHereSize
      let rest := runUpperSweep lift hX isLeft prepareRows fuel here.out.state
      change rest.out.events ≤ fuel at hEvents
      change rest.steps + 12 * boundaryWork n rest.out.state.rows ≤
        12 * boundaryWork n here.out.state.rows + rest.out.contactWork + 268 * rest.out.events + 4 at hRest
      have hTrue : (stepUpperSweep lift hX isLeft prepareRows s).out.continues = true := hContinue
      simp only [runUpperSweep, ite_eq_left hTrue]
      refine ⟨hRestSize, ?_, ?_⟩
      · change rest.out.events + 1 ≤ fuel + 1
        omega
      · change here.steps + rest.steps + 16 + 12 * boundaryWork n rest.out.state.rows ≤
          12 * boundaryWork n s.rows + (here.out.contactWork + rest.out.contactWork) + 268 * (rest.out.events + 1) + 4
        omega
    · have hFalse : ¬ (stepUpperSweep lift hX isLeft prepareRows s).out.continues = true := hContinue
      simp only [runUpperSweep, ite_eq_right hFalse]
      refine ⟨hHereSize, Nat.succ_le_succ (Nat.zero_le fuel), ?_⟩
      change here.steps + 16 + 12 * boundaryWork n here.out.state.rows ≤
        12 * boundaryWork n s.rows + here.out.contactWork + 268 * 1 + 4
      omega

private theorem finishUpperSweepStep_shape {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) (s : UpperSweepState n) (line : AffineLine)
    (cursor : BridgeCursorStep n) :
    let result := (finishUpperSweepStep lift hX isLeft prepareRows s line cursor).out
    (∀ p, result.segment = some p → p.bottom = s.y ∧ p.left = s.left ∧ p.right = s.right ∧
      ∀ y, p.top = some y → s.y < y) ∧
    (result.continues = true → ∃ p, result.segment = some p ∧ p.top = some result.state.y) ∧
    (result.complete = true → ∃ p, result.segment = some p ∧ p.top = none) := by
  unfold finishUpperSweepStep
  split
  · simp
  · simp
  · split
    · dsimp only
      split <;> simp_all
    · simp

theorem stepUpperSweep_shape {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) (s : UpperSweepState n) :
    let result := (stepUpperSweep lift hX isLeft prepareRows s).out
    (∀ p, result.segment = some p → p.bottom = s.y ∧ p.left = s.left ∧ p.right = s.right ∧
      ∀ y, p.top = some y → s.y < y) ∧
    (result.continues = true → ∃ p, result.segment = some p ∧ p.top = some result.state.y) ∧
    (result.complete = true → ∃ p, result.segment = some p ∧ p.top = none) := by
  let line := bridgeLine (lift s.left) (lift s.right)
  exact finishUpperSweepStep_shape lift hX isLeft prepareRows s line
    (advanceBridgeCursor s.y line s.left s.right s.rows).out

def BridgeChain {n : Nat} : List (BridgeSegment n) → ℝ → Prop
  | [], _ => True
  | p :: tail, lower => p.bottom = lower ∧
    match p.top with
    | none => tail = []
    | some hi => lower < hi ∧ BridgeChain tail hi

theorem runUpperSweep_chain {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (prepareRows : PrepareEventRows n) (fuel : Nat) (s : UpperSweepState n) :
    let result := (runUpperSweep lift hX isLeft prepareRows fuel s).out
    BridgeChain result.segments s.y ∧
      (result.complete = true → ∃ last, result.segments.getLast? = some last ∧ last.top = none) := by
  induction fuel generalizing s with
  | zero => simp [runUpperSweep, BridgeChain]
  | succ fuel ih =>
    let here := stepUpperSweep lift hX isLeft prepareRows s
    obtain ⟨hPiece, hFurther, hTerminal⟩ := stepUpperSweep_shape lift hX isLeft prepareRows s
    by_cases he : here.out.continues = true
    · obtain ⟨piece, hp, hTop⟩ := hFurther he
      obtain ⟨hBottom, _, _, hProgress⟩ := hPiece piece hp
      let rest := runUpperSweep lift hX isLeft prepareRows fuel here.out.state
      have hTrue : (stepUpperSweep lift hX isLeft prepareRows s).out.continues = true := he
      have hCons : (runUpperSweep lift hX isLeft prepareRows (fuel + 1) s).out.segments = piece :: rest.out.segments := by
        have hSeg : (stepUpperSweep lift hX isLeft prepareRows s).out.segment = some piece := hp
        simp [runUpperSweep, hTrue, hSeg, rest, here]
      have hComplete : (runUpperSweep lift hX isLeft prepareRows (fuel + 1) s).out.complete = rest.out.complete := by
        simp only [runUpperSweep, ite_eq_left hTrue, rest, here]
      obtain ⟨hTail, hLast⟩ := ih here.out.state
      refine ⟨?_, ?_⟩
      · rw [hCons]
        exact ⟨hBottom, by rw [hTop]; exact ⟨hProgress _ hTop, hTail⟩⟩
      · rw [hCons, hComplete]
        intro h
        obtain ⟨last, hLastSome, hEnd⟩ := hLast h
        change rest.out.segments.getLast? = some last at hLastSome
        exact ⟨last, by simp [List.getLast?_cons, hLastSome], hEnd⟩
    · have hFalse : ¬ (stepUpperSweep lift hX isLeft prepareRows s).out.continues = true := he
      simp only [runUpperSweep, ite_eq_right hFalse]
      constructor
      · cases hp : here.out.segment with
        | none => simp [here, hp, BridgeChain]
        | some piece =>
          obtain ⟨hBottom, _, _, hProgress⟩ := hPiece piece hp
          change BridgeChain [piece] s.y
          refine ⟨hBottom, ?_⟩
          cases hTop : piece.top with
          | none => simp [hTop]
          | some next => exact ⟨hProgress next hTop, trivial⟩
      · intro h
        obtain ⟨piece, hp, hTop⟩ := hTerminal h
        exact ⟨piece, by simp [hp], hTop⟩

end ConvexLean.AreaEnvelope
