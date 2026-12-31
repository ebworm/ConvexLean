import ConvexLean.AreaIndexedUpperStep
import ConvexLean.AreaIndexedSweepAudit

/-! The concrete indexed run preserves support for every emitted
interval, and its cost telescopes over the visited child-boundary
pieces and the exact tied-face volumes. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

def indexedChainVolume {n : Nat} (lift : Fin n → Lift) (L R : Finset (Fin n))
    (pieces : List (BridgeSegment n)) : Nat :=
  (pieces.map fun p => indexedEventVolume lift L R p.left p.right p.top).sum

private theorem indexedStep_phase {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (s : IndexedUpperSweepState n) :
    (stepIndexedUpperSweep lift hX isLeft s).out.continues = true →
      (stepIndexedUpperSweep lift hX isLeft s).out.complete ≠ true := by
  obtain ⟨_, hContinues, hComplete⟩ := stepIndexedUpperSweep_shape lift hX isLeft s
  intro hc he
  obtain ⟨p, hp, hTop⟩ := hContinues hc
  obtain ⟨q, hq, hEnd⟩ := hComplete he
  have hEq := Option.some.inj (hp.symm.trans hq)
  rw [hEq, hEnd] at hTop
  cases hTop

set_option maxHeartbeats 800000 in
theorem runIndexedUpperSweep_verified {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (original : Array (BoundaryCursorData (Fin n)))
    (sites : List (Fin n)) (L R : Finset (Fin n)) (fuel : Nat) (s : IndexedUpperSweepState n)
    (data : IndexedUpperStatic lift isLeft sites L R original) (hs : IndexedUpperInvariant lift L R original s) :
    let run := runIndexedUpperSweep lift hX isLeft fuel s
    (∀ piece ∈ run.out.segments, piece.left ∈ L ∧ piece.right ∈ R ∧
      ∀ y, piece.contains y → upperPairAt lift (L ∪ R) piece.left piece.right y) ∧
    (run.out.complete = false → run.out.events = fuel ∧ IndexedUpperInvariant lift L R original run.out.state) ∧
    run.steps + 12 * indexedBoundaryWork n run.out.state.rows ≤ 12 * indexedBoundaryWork n s.rows +
      624 * indexedChainVolume lift L R run.out.segments + 768 * run.out.events + 4 := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨fun _ h => (List.not_mem_nil h).elim, fun _ => ⟨rfl, hs⟩, ?_⟩
    change 4 + 12 * indexedBoundaryWork n s.rows ≤ 12 * indexedBoundaryWork n s.rows + 624 * 0 + 768 * 0 + 4
    omega
  | succ fuel ih =>
    let here := stepIndexedUpperSweep lift hX isLeft s
    obtain ⟨piece, hp, hL, hR, hActive, hPhase, hWork⟩ :=
      stepIndexedUpperSweep_verified lift hX isLeft original s sites L R data hs
    have hSeg : here.out.segment = some piece := hp
    have hSeg' : (stepIndexedUpperSweep lift hX isLeft s).out.segment = some piece := hSeg
    obtain ⟨_, hLeft, hRight, _⟩ := (stepIndexedUpperSweep_shape lift hX isLeft s).1 piece hp
    change here.steps + 12 * indexedBoundaryWork n here.out.state.rows ≤ 12 * indexedBoundaryWork n s.rows +
      624 * indexedEventVolume lift L R s.left s.right piece.top + 752 at hWork
    rw [← hLeft, ← hRight] at hWork
    by_cases hGo : here.out.continues = true
    · have hGo' : (stepIndexedUpperSweep lift hX isLeft s).out.continues = true := hGo
      have hInv : IndexedUpperInvariant lift L R original here.out.state :=
        (hPhase.resolve_left (indexedStep_phase lift hX isLeft s hGo)).2
      let tail := runIndexedUpperSweep lift hX isLeft fuel here.out.state
      obtain ⟨hTail, hExhaust, hTailWork⟩ := ih here.out.state hInv
      change tail.steps + 12 * indexedBoundaryWork n tail.out.state.rows ≤ 12 * indexedBoundaryWork n here.out.state.rows +
        624 * indexedChainVolume lift L R tail.out.segments + 768 * tail.out.events + 4 at hTailWork
      simp only [runIndexedUpperSweep, ite_eq_left hGo', hSeg', Option.toList_some, List.singleton_append]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with he | he
        · subst p
          exact ⟨hL, hR, hActive⟩
        · exact hTail p he
      · intro h
        obtain ⟨hCount, hInv⟩ := hExhaust h
        exact ⟨congrArg Nat.succ hCount, hInv⟩
      · change here.steps + tail.steps + 16 + 12 * indexedBoundaryWork n tail.out.state.rows ≤ 12 * indexedBoundaryWork n s.rows +
          624 * indexedChainVolume lift L R (piece :: tail.out.segments) + 768 * (tail.out.events + 1) + 4
        simp only [indexedChainVolume, List.map_cons, List.sum_cons] at ⊢ hTailWork
        omega
    · have hNoGo : ¬ (stepIndexedUpperSweep lift hX isLeft s).out.continues = true := hGo
      have hComplete : here.out.complete = true := by
        rcases hPhase with h | h
        · exact h
        · exact (hGo h.1).elim
      have hComplete' : (stepIndexedUpperSweep lift hX isLeft s).out.complete = true := hComplete
      simp only [runIndexedUpperSweep, ite_eq_right hNoGo, hSeg', Option.toList_some, hComplete']
      refine ⟨?_, by simp, ?_⟩
      · intro p hp
        cases List.mem_singleton.mp hp
        exact ⟨hL, hR, hActive⟩
      · change here.steps + 16 + 12 * indexedBoundaryWork n here.out.state.rows ≤ 12 * indexedBoundaryWork n s.rows +
          624 * indexedChainVolume lift L R [piece] + 768 * 1 + 4
        simp only [indexedChainVolume, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega

end ConvexLean.AreaEnvelope
