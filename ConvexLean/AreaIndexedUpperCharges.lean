import ConvexLean.AreaIndexedUpperRun
import ConvexLean.AreaIndexedEventCharge

/-! The run retains one actual recorded segment per event, and every
finite segment carries the charge proved for its underlying cursor stop. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem stepIndexedUpperSweep_top {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (s : IndexedUpperSweepState n) (p : BridgeSegment n)
    (hp : (stepIndexedUpperSweep lift hX isLeft s).out.segment = some p) :
    p.top = (advanceIndexedBridge s.rows s.y (bridgeLine (lift s.left) (lift s.right)) s.left s.right).out.top := by
  unfold stepIndexedUpperSweep at hp
  dsimp only at hp
  split at hp
  · contradiction
  · cases Option.some.inj hp
    simp_all
  · split at hp
    · split at hp <;> cases Option.some.inj hp <;> simp_all
    · contradiction

set_option maxHeartbeats 550000 in
theorem runIndexedUpperSweep_charges {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (isLeft : Fin n → Bool) (original : Array (BoundaryCursorData (Fin n)))
    (sites : List (Fin n)) (L R : Finset (Fin n)) (fuel : Nat) (s : IndexedUpperSweepState n)
    (data : IndexedUpperStatic lift isLeft sites L R original) (hs : IndexedUpperInvariant lift L R original s) :
    let run := (runIndexedUpperSweep lift hX isLeft fuel s).out
    run.segments.length = run.events ∧
      ∀ p ∈ run.segments, ∀ y, p.top = some y →
        y ∈ upperBoundaryCaps original ∨ 3 ≤ indexedEventVolume lift L R p.left p.right (some y) := by
  induction fuel generalizing s with
  | zero => simp [runIndexedUpperSweep]
  | succ fuel ih =>
    let here := stepIndexedUpperSweep lift hX isLeft s
    obtain ⟨piece, hp, _, _, _, hPhase, _⟩ := stepIndexedUpperSweep_verified lift hX isLeft original s sites L R data hs
    have hp' : (stepIndexedUpperSweep lift hX isLeft s).out.segment = some piece := hp
    have hTop := stepIndexedUpperSweep_top lift hX isLeft s piece hp
    obtain ⟨_, hLeft, hRight, _⟩ := (stepIndexedUpperSweep_shape lift hX isLeft s).1 piece hp
    have hCharge (y : ℝ) (hy : piece.top = some y) :
        y ∈ upperBoundaryCaps original ∨ 3 ≤ indexedEventVolume lift L R piece.left piece.right (some y) := by
      rw [hLeft, hRight]
      exact indexedFiniteStop_charge lift hX original s L R data.separated data.leftDirectory data.rightDirectory hs y
        (hTop.symm.trans hy)
    by_cases hGo : here.out.continues = true
    · have hGo' : (stepIndexedUpperSweep lift hX isLeft s).out.continues = true := hGo
      have hInv : IndexedUpperInvariant lift L R original here.out.state := by
        rcases hPhase with hComplete | hLive
        · obtain ⟨p, hp, hU⟩ := (stepIndexedUpperSweep_shape lift hX isLeft s).2.2 hComplete
          obtain ⟨q, hq, hT⟩ := (stepIndexedUpperSweep_shape lift hX isLeft s).2.1 hGo
          have he := Option.some.inj (hp.symm.trans hq)
          rw [he, hT] at hU
          cases hU
        · exact hLive.2
      obtain ⟨hLen, hTail⟩ := ih here.out.state hInv
      simp only [runIndexedUpperSweep, ite_eq_left hGo', hp', Option.toList_some, List.singleton_append, List.length_cons]
      refine ⟨congrArg Nat.succ hLen, ?_⟩
      intro p hp y hy
      rcases List.mem_cons.mp hp with he | hi
      · subst p
        exact hCharge y hy
      · exact hTail p hi y hy
    · have hNoGo : ¬ (stepIndexedUpperSweep lift hX isLeft s).out.continues = true := hGo
      simp only [runIndexedUpperSweep, ite_eq_right hNoGo, hp', Option.toList_some, List.length_cons, List.length_nil]
      refine ⟨True.intro, ?_⟩
      intro p hp y hy
      cases List.mem_singleton.mp hp
      exact hCharge y hy

end ConvexLean.AreaEnvelope
