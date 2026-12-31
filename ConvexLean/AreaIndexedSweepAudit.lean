import ConvexLean.AreaIndexedUpperSweep

/-! The reported segments of the concrete indexed scan form a strictly
ascending chain. A completed scan has an unbounded final segment. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem stepIndexedUpperSweep_shape {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (s : IndexedUpperSweepState n) :
    let result := (stepIndexedUpperSweep lift hX isLeft s).out
    (∀ p, result.segment = some p → p.bottom = s.y ∧ p.left = s.left ∧ p.right = s.right ∧
      ∀ y, p.top = some y → s.y < y) ∧
    (result.continues = true → ∃ p, result.segment = some p ∧ p.top = some result.state.y) ∧
    (result.complete = true → ∃ p, result.segment = some p ∧ p.top = none) := by
  unfold stepIndexedUpperSweep
  dsimp only
  split
  · simp
  · simp
  · split
    · split <;> simp_all
    · simp

theorem runIndexedUpperSweep_chain {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (fuel : Nat) (s : IndexedUpperSweepState n) :
    let result := (runIndexedUpperSweep lift hX isLeft fuel s).out
    BridgeChain result.segments s.y ∧
      (result.complete = true → ∃ last, result.segments.getLast? = some last ∧ last.top = none) := by
  induction fuel generalizing s with
  | zero => simp [runIndexedUpperSweep, BridgeChain]
  | succ fuel ih =>
    let here := stepIndexedUpperSweep lift hX isLeft s
    obtain ⟨hPiece, hFurther, hTerminal⟩ := stepIndexedUpperSweep_shape lift hX isLeft s
    by_cases he : here.out.continues = true
    · obtain ⟨piece, hp, hTop⟩ := hFurther he
      obtain ⟨hBottom, _, _, hProgress⟩ := hPiece piece hp
      let rest := runIndexedUpperSweep lift hX isLeft fuel here.out.state
      have hTrue : (stepIndexedUpperSweep lift hX isLeft s).out.continues = true := he
      have hCons : (runIndexedUpperSweep lift hX isLeft (fuel + 1) s).out.segments = piece :: rest.out.segments := by
        have hSeg : (stepIndexedUpperSweep lift hX isLeft s).out.segment = some piece := hp
        simp [runIndexedUpperSweep, hTrue, hSeg, rest, here]
      have hComplete : (runIndexedUpperSweep lift hX isLeft (fuel + 1) s).out.complete = rest.out.complete := by
        simp only [runIndexedUpperSweep, ite_eq_left hTrue, rest, here]
      obtain ⟨hTail, hLast⟩ := ih here.out.state
      refine ⟨?_, ?_⟩
      · rw [hCons]
        exact ⟨hBottom, by rw [hTop]; exact ⟨hProgress _ hTop, hTail⟩⟩
      · rw [hCons, hComplete]
        intro h
        obtain ⟨last, hLastSome, hEnd⟩ := hLast h
        change rest.out.segments.getLast? = some last at hLastSome
        exact ⟨last, by simp [List.getLast?_cons, hLastSome], hEnd⟩
    · have hFalse : ¬ (stepIndexedUpperSweep lift hX isLeft s).out.continues = true := he
      simp only [runIndexedUpperSweep, ite_eq_right hFalse]
      constructor
      · cases hp : here.out.segment with
        | none => simp [BridgeChain]
        | some piece =>
          obtain ⟨hBottom, _, _, hProgress⟩ := hPiece piece hp
          change BridgeChain [piece] s.y
          refine ⟨hBottom, ?_⟩
          cases hTop : piece.top with
          | none => simp
          | some next => exact ⟨hProgress next hTop, trivial⟩
      · intro h
        obtain ⟨piece, hp, hTop⟩ := hTerminal h
        exact ⟨piece, by simp [hp], hTop⟩

theorem runIndexedUpperSweep_event_bound {n : Nat} (lift : Fin n → Lift)
    (hX : StrictMono fun v => (lift v).1.1) (isLeft : Fin n → Bool) (fuel : Nat) (s : IndexedUpperSweepState n) :
    let run := (runIndexedUpperSweep lift hX isLeft fuel s).out
    run.segments.length ≤ run.events ∧ run.events ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp [runIndexedUpperSweep]
  | succ fuel ih =>
    let here := stepIndexedUpperSweep lift hX isLeft s
    have hLength : here.out.segment.toList.length ≤ 1 := by cases here.out.segment <;> simp
    by_cases h : here.out.continues = true
    · have h' : (stepIndexedUpperSweep lift hX isLeft s).out.continues = true := h
      let tail := (runIndexedUpperSweep lift hX isLeft fuel here.out.state).out
      obtain ⟨hCount, hFuel⟩ := ih here.out.state
      change tail.segments.length ≤ tail.events at hCount
      change tail.events ≤ fuel at hFuel
      simp only [runIndexedUpperSweep, ite_eq_left h', List.length_append]
      change here.out.segment.toList.length + tail.segments.length ≤ tail.events + 1 ∧ tail.events + 1 ≤ fuel + 1
      exact ⟨by omega, by omega⟩
    · have h' : ¬ (stepIndexedUpperSweep lift hX isLeft s).out.continues = true := h
      simp only [runIndexedUpperSweep, ite_eq_right h']
      exact ⟨hLength, Nat.succ_le_succ (Nat.zero_le _)⟩

end ConvexLean.AreaEnvelope
