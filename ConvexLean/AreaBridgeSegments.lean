import ConvexLean.AreaUpperMergeSweep

/-! Adjacent intervals with identical bridge contacts are joined before
assembling the upper boundary rows. Cursor-only stops then disappear from
the seam representation. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical

def BridgeSegment.contains {n : Nat} (piece : BridgeSegment n) (y : ℝ) : Prop :=
  piece.bottom ≤ y ∧ WithinEnd piece.top y

def BridgeSegment.joins {n : Nat} (a b : BridgeSegment n) : Prop :=
  a.left = b.left ∧ a.right = b.right ∧ a.top = some b.bottom

def BridgeSegment.join {n : Nat} (a b : BridgeSegment n) : BridgeSegment n :=
  ⟨a.left, a.right, a.bottom, b.top⟩

private theorem withinEnd_downward (endY : Option ℝ) {a b : ℝ} (h : a ≤ b) (hb : WithinEnd endY b) :
    WithinEnd endY a := by
  cases endY
  · trivial
  · exact h.trans hb

theorem BridgeSegment.join_contains {n : Nat} (a b : BridgeSegment n) (hJoin : a.joins b)
    (ha : a.contains a.bottom) (hb : b.contains b.bottom) (y : ℝ) :
    (a.join b).contains y ↔ a.contains y ∨ b.contains y := by
  have hTop : a.top = some b.bottom := hJoin.2.2
  have hBottom : a.bottom ≤ b.bottom := by
    have h := ha.2
    rw [hTop] at h
    exact h
  constructor
  · rintro ⟨hLo, hHi⟩
    rcases le_total y b.bottom with h | h
    · exact Or.inl ⟨hLo, by rw [hTop]; exact h⟩
    · exact Or.inr ⟨h, hHi⟩
  · rintro (h | h)
    · have hUpper := h.2
      rw [hTop] at hUpper
      exact ⟨h.1, withinEnd_downward b.top hUpper hb.2⟩
    · exact ⟨hBottom.trans h.1, h.2⟩

def coalesceBridgeSegments {n : Nat} : List (BridgeSegment n) → Counted (List (BridgeSegment n))
  | [] => ⟨[], 4⟩
  | first :: tail =>
    let rest := coalesceBridgeSegments tail
    let joined := match rest.out with
      | [] => [first]
      | second :: suffix => if first.joins second then first.join second :: suffix else first :: second :: suffix
    ⟨joined, rest.steps + 24⟩

theorem coalesceBridgeSegments_work {n : Nat} (pieces : List (BridgeSegment n)) :
    let result := coalesceBridgeSegments pieces
    result.out.length ≤ pieces.length ∧ result.steps = 24 * pieces.length + 4 := by
  induction pieces with
  | nil => simp [coalesceBridgeSegments]
  | cons first tail ih =>
    obtain ⟨hLen, hSteps⟩ := ih
    constructor
    · cases h : (coalesceBridgeSegments tail).out with
      | nil => simp [coalesceBridgeSegments, h]
      | cons second suffix =>
        rw [h] at hLen
        by_cases he : first.joins second <;> simp only [coalesceBridgeSegments, h, he, if_true, if_false, List.length_cons] at ⊢ <;>
          simp only [List.length_cons] at hLen <;> omega
    · simp only [coalesceBridgeSegments, hSteps, List.length_cons, Nat.mul_succ]

end ConvexLean.AreaEnvelope
