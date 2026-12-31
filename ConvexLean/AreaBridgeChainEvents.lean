import ConvexLean.AreaBridgeSegments

/-! A strictly advancing bridge chain visits each finite ordinate at
most once and contains at most one unbounded segment. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

def finiteBridgeEvents {n : Nat} (pieces : List (BridgeSegment n)) : List (ℝ × BridgeSegment n) :=
  pieces.filterMap fun p => p.top.map fun y => (y, p)

theorem finiteBridgeEvents_mem {n : Nat} (pieces : List (BridgeSegment n)) (event : ℝ × BridgeSegment n) :
    event ∈ finiteBridgeEvents pieces ↔ event.2 ∈ pieces ∧ event.2.top = some event.1 := by
  obtain ⟨y, p⟩ := event
  rw [finiteBridgeEvents, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases ht : a.top with
    | none => simp [ht] at he
    | some t =>
      have hEq : (t, a) = (y, p) := by simpa [ht] using he
      cases hEq
      exact ⟨ha, ht⟩
  · rintro ⟨hp, ht⟩
    change p.top = some y at ht
    exact ⟨p, hp, by simp [ht]⟩

theorem bridgeChain_events_above {n : Nat} (pieces : List (BridgeSegment n)) (lower : ℝ)
    (hc : BridgeChain pieces lower) (event : ℝ × BridgeSegment n) (he : event ∈ finiteBridgeEvents pieces) :
    lower < event.1 := by
  induction pieces generalizing lower with
  | nil => simp [finiteBridgeEvents] at he
  | cons p tail ih =>
    have hNext := hc.2
    cases ht : p.top with
    | none =>
      rw [ht] at hNext
      subst tail
      simp [finiteBridgeEvents, ht] at he
    | some y =>
      rw [ht] at hNext
      have hCons : event ∈ (y, p) :: finiteBridgeEvents tail := by simpa [finiteBridgeEvents, ht] using he
      rcases List.mem_cons.mp hCons with heq | hm
      · simpa [heq] using hNext.1
      · exact hNext.1.trans (ih y hNext.2 hm)

theorem bridgeChain_events_order {n : Nat} (pieces : List (BridgeSegment n)) (lower : ℝ)
    (hc : BridgeChain pieces lower) :
    (finiteBridgeEvents pieces).Pairwise (fun a b => a.1 < b.1) ∧ pieces.length ≤ (finiteBridgeEvents pieces).length + 1 := by
  induction pieces generalizing lower with
  | nil => simp [finiteBridgeEvents]
  | cons p tail ih =>
    have hNext := hc.2
    cases ht : p.top with
    | none =>
      rw [ht] at hNext
      subst tail
      simp [finiteBridgeEvents, ht]
    | some y =>
      rw [ht] at hNext
      obtain ⟨hOrd, hLen⟩ := ih y hNext.2
      have hCons : finiteBridgeEvents (p :: tail) = (y, p) :: finiteBridgeEvents tail := by
        simp [finiteBridgeEvents, ht]
      rw [hCons]
      exact ⟨List.pairwise_cons.mpr ⟨fun event he => bridgeChain_events_above tail y hNext.2 event he, hOrd⟩,
        by simp only [List.length_cons]; omega⟩

theorem bridgeChain_piece_width {n : Nat} (pieces : List (BridgeSegment n)) (lower : ℝ)
    (hc : BridgeChain pieces lower) (p : BridgeSegment n) (hp : p ∈ pieces) (y : ℝ) (hy : p.top = some y) :
    p.bottom < y := by
  induction pieces generalizing lower with
  | nil => simp at hp
  | cons a rest ih =>
    have hNext := hc.2
    rcases List.mem_cons.mp hp with he | he
    · subst a
      rw [hy] at hNext
      rw [hc.1]
      exact hNext.1
    · cases he' : a.top with
      | none => rw [he'] at hNext; subst rest; simp at he
      | some top => rw [he'] at hNext; exact ih top hNext.2 he

end ConvexLean.AreaEnvelope
